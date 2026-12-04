import Gp8

/-!
`gp8lean`: run a GP-8 image on the Lean model, printing the same `--trace`
lines and final state as the C simulator `sim/gp8`, so the two can be
compared line by line. The display's text grid is not modeled, so the
display box is not printed.

    gp8lean IMAGE [--trace] [--max N] [--input HEX] [--text TEXT]
                  [--type TEXT] [--type-delay N]
                  [--continue-halt] [--write-off] [--show-output]
-/

open Machine

def hex (width : Nat) (n : Nat) : String :=
  let s := String.ofList ((Nat.toDigits 16 n).map Char.toUpper)
  "".pushn '0' (width - s.length) ++ s

def padRight (s : String) (width : Nat) : String := s.pushn ' ' (width - s.length)

def disassemble (m : Machine Devices) : String :=
  let op := m.code.read m.pc
  match decode op with
  | none => s!".db ${hex 2 op.toNat}  ; invalid"
  | some o =>
    if o.length = 2 then s!"{o.mnemonic} ${hex 2 (m.code.read (m.pc + 1)).toNat}"
    else o.mnemonic

def traceLine (m : Machine Devices) : String :=
  s!"{hex 4 m.pc.toNat}  {padRight (disassemble m) 12} A={hex 2 m.a.toNat} B={hex 2 m.b.toNat} " ++
  s!"SEL={if m.sel then "B" else "A"} D={hex 2 m.sp.toNat}"

/-- Run up to `max` cycles, stopping early on HLT, a fault, or an INP
waiting on an empty queue (as `run` in sim/main.c). Returns the cycles run. -/
def run (m : Machine Devices) (max : Nat) : Machine Devices × Nat := Id.run do
  let mut m := m
  let mut n := 0
  while n < max && !m.stopped do
    n := n + 1
    m := m.cycle Devices.bus
    if m.state = .execute && m.waitingForInput then break
  return (m, n)

/-- Backslash escapes as the C simulator decodes them (common ones). -/
partial def unescape (s : List Char) : List Nat :=
  match s with
  | [] => []
  | '\\' :: 'n' :: r => 10 :: unescape r
  | '\\' :: 'r' :: r => 13 :: unescape r
  | '\\' :: 't' :: r => 9 :: unescape r
  | '\\' :: '\\' :: r => 92 :: unescape r
  | '\\' :: 'x' :: a :: b :: r =>
    (String.ofList [a, b]).foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48
      else c.toLower.toNat - 87)) 0 :: unescape r
  | c :: r => c.toNat :: unescape r

def feed (m : Machine Devices) (bytes : List Nat) : Machine Devices :=
  bytes.foldl (fun m b =>
    if m.dev.inQ.size < Devices.queueSize then
      { m with dev := { m.dev with inQ := m.dev.inQ.push (BitVec.ofNat 8 b) } }
    else m) m

def parseHexBytes (s : String) : List Nat :=
  ((s.splitOn " ").flatMap (·.splitOn ",")).filterMap fun t =>
    if t.isEmpty then none
    else some (t.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48
      else c.toLower.toNat - 87)) 0)

def faultText : Fault → String
  | .none => "no fault"
  | .popEmpty => "POP on empty stack"
  | .pshFull => "PSH on full stack"
  | .writeProt => "SPM/SER refused: WRITE switch off, or address in 0x0000-0x0FFF of page 0; SCM below 0x1000"
  | .badOpcode => "invalid opcode"
  | .badState => "illegal controller state"
  | .userWrite => "user mode: write outside the user-mode map"
  | .userRead => "user mode: read outside the user-mode map"
  | .userFetch => "user mode: fetch outside the application area"
  | .userPriv => "user mode: kernel-only instruction"

def stateName : State → String
  | .fetch => "FETCH" | .execute => "EXECUTE" | .halted => "HALTED" | .faulted => "FAULTED"

structure Options where
  program : String := ""
  trace : Bool := false
  max : Nat := 10000000
  input : List Nat := []
  continueHalt : Bool := false
  writeOff : Bool := false
  showOutput : Bool := false
  typed : List Nat := []
  typeDelay : Nat := 300000

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--trace" :: r, o => parseArgs r { o with trace := true }
  | "--continue-halt" :: r, o => parseArgs r { o with continueHalt := true }
  | "--write-off" :: r, o => parseArgs r { o with writeOff := true }
  | "--show-output" :: r, o => parseArgs r { o with showOutput := true }
  | "--max" :: n :: r, o => match n.toNat? with
    | some v => parseArgs r { o with max := v }
    | none => .error s!"not a count: {n}"
  | "--input" :: s :: r, o => parseArgs r { o with input := o.input ++ parseHexBytes s }
  | "--text" :: s :: r, o => parseArgs r { o with input := o.input ++ unescape s.toList }
  | "--type" :: s :: r, o => parseArgs r { o with typed := o.typed ++ unescape s.toList }
  | "--type-delay" :: n :: r, o => match n.toNat? with
    | some v => parseArgs r { o with typeDelay := v }
    | none => .error s!"not a count: {n}"
  | a :: r, o =>
    if a.startsWith "-" then .error s!"unknown option {a}"
    else parseArgs r { o with program := a }

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"gp8lean: {e}"; return 64
  if o.program.isEmpty then
    IO.eprintln "usage: gp8lean IMAGE [--trace] [--max N] [--input HEX] [--text TEXT] [--type TEXT] [--type-delay N] [--continue-halt] [--write-off] [--show-output]"
    return 64
  let image ← IO.FS.readBinFile o.program
  let mut m := feed { Machine.load image with write := !o.writeOff } o.input
  let mut executed := 0
  -- typed keys, as sim/main.c types them: one whenever INP waits on an
  -- empty queue, or after typeDelay idle cycles; meanwhile it runs in
  -- chunks of 2000 cycles and prints no trace
  let typed := o.typed.toArray
  let mut nextTyped := 0
  let mut idle := 0
  while executed < o.max do
    if nextTyped < typed.size && m.dev.inQ.size == 0 &&
        (m.waitingForInput || idle ≥ o.typeDelay) then
      m := feed m [typed[nextTyped]!]
      nextTyped := nextTyped + 1
      idle := 0
    if nextTyped < typed.size then
      let (m', n) := run m (min (o.max - executed) 2000)
      m := m'
      executed := executed + n
      idle := idle + n
      if m.stopped then
        if m.state = .halted && o.continueHalt then
          m := m.resume
          continue
        break
      continue
    let n ← if o.trace then do
        IO.println (traceLine m)
        let (m', n) := run m 1
        m := m'
        pure n
      else do
        let (m', n) := run m (min 100000 (o.max - executed))
        m := m'
        pure n
    executed := executed + n
    if m.waitingForInput then break
    if m.stopped then
      if m.state = .halted && o.continueHalt then
        m := m.resume
        continue
      break
    if n = 0 then break
  m := { m with dev := m.dev.drain }
  if o.showOutput then
    IO.println ("output bytes: " ++ String.ofList (m.dev.log.toList.map fun b => Char.ofNat b.toNat))
  IO.println (s!"state={stateName m.state}{if m.wait then "/WAIT" else ""} PC={hex 4 m.pc.toNat} " ++
    s!"A={hex 2 m.a.toNat} B={hex 2 m.b.toNat} SEL={if m.sel then "B" else "A"} " ++
    s!"DEPTH={m.sp.toNat} instructions={m.instructions}{if m.mode then " MODE=U" else ""}")
  if m.state = .faulted then
    IO.println s!"FAULT F{hex 2 m.fault.code}: {faultText m.fault} (PC points at the faulting instruction)"
    return 1
  if m.state = .halted then return 0
  if m.waitingForInput then
    IO.println "waiting for input (INP) and no more input queued"
    return 3
  IO.println s!"stopped after --max {o.max} cycles"
  return 2
