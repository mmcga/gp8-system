import Gp8.Machine

/-!
# The CPU

spec/isa.md §5 (the cycle), §6 (instructions), §7 (faults) and §8 (the tick
interrupt), for any bus.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- §7: the faulting instruction changes nothing else, and PC steps back
onto it (every instruction that can fault is one byte long). -/
def raise (m : Machine σ) (f : Fault) : Machine σ :=
  { m with fault := f, state := .faulted, pc := m.pc - 1 }

/-- The instruction cannot finish: run it again next cycle. -/
def stall (m : Machine σ) : Machine σ :=
  { m with wait := true, state := .execute }

/-- `CODE[PC++]`. -/
def operand (m : Machine σ) : Byte × Machine σ :=
  (m.code.read m.pc, { m with pc := m.pc + 1 })

def jumpBy (m : Machine σ) (offset : Byte) : Machine σ :=
  { m with pc := m.pc + offset.signExtend 16 }

/-- Scratch RAM through BANK (§3.3). -/
def ramRead (m : Machine σ) (addr : Byte) : Byte × Machine σ :=
  let (v, dev) := bus.ramRead m.dev m.bank addr
  (v, { m with dev })

/-- Write a code RAM sector (4KiB, aligned) to `0xFF`. -/
def eraseCodeSector (code : Mem 16) (addr : Word) : Mem 16 :=
  let base := addr &&& 0xF000
  (List.range 4096).foldl (fun c i => c.write (base + BitVec.ofNat 16 i) 0xFF) code

/-- `SPM` and `SER` (§6.6): checks and the write in the first cycle, then
wait for the flash. Page 0 writes through to the code RAM. -/
def flashWrite (m : Machine σ) (program : Bool) : Machine σ :=
  if m.spw then
    if bus.flashBusy m.dev then { m with state := .execute }
    else { m with spw := false, wait := false }
  else if program && m.sp = 0 then m.raise .popEmpty
  else if !m.write || (m.page = 0 && m.x < 0x10) then m.raise .writeProt
  else
    let addr : BitVec 19 := m.page ++ m.x ++ m.y
    let m :=
      if program then
        let d := m.stack.read (m.sp - 1)
        let (v, dev) := bus.flashProgram m.dev addr d
        let code := if m.page = 0 then m.code.write (m.x ++ m.y) v else m.code
        { m with sp := m.sp - 1, dev, code }
      else
        let code := if m.page = 0 then eraseCodeSector m.code (m.x ++ m.y) else m.code
        { m with dev := bus.flashErase m.dev addr, code }
    { m.stall with spw := true }

/-- Execute the instruction in IR (§6). PC already points past the opcode. -/
def execute (m : Machine σ) : Machine σ :=
  let x := m.x
  let y := m.y
  match decode m.ir with
  | none => m.raise .badOpcode
  | some op =>
    match op with
    -- Data movement (§6.1)
    | .ldx => let (v, m) := m.operand; m.setX v
    | .ldy => let (v, m) := m.operand; m.setY v
    | .clr => m.setX 0
    | .cpy => m.setX y
    | .lda => m.setX m.a
    | .xch => { m with a := m.b, b := m.a }
    | .sel => { m with sel := !m.sel }
    -- Arithmetic and logic (§6.2)
    | .add => m.setX (x + y)
    | .sub => m.setX (x - y)
    | .inc => m.setX (x + 1)
    | .dec => m.setX (x - 1)
    | .dbl => m.setX (x <<< 1)
    | .shr => m.setX (x >>> 1)
    | .rol => m.setX (x.rotateLeft 1)
    | .ror => m.setX (x.rotateRight 1)
    | .swn => m.setX (x.rotateLeft 4)
    | .and => m.setX (x &&& y)
    | .bor => m.setX (x ||| y)
    | .xor => m.setX (x ^^^ y)
    | .not => m.setX (~~~x)
    | .bts => m.setX (x &&& 1)
    | .equ => m.setX (Byte.ofBool (x == y))
    | .ltu => m.setX (Byte.ofBool (x < y))
    -- Control flow (§6.3)
    | .jmp => m.jumpBy x
    | .jz => if x = 0 then m.jumpBy y else m
    | .jnz => if x ≠ 0 then m.jumpBy y else m
    | .gto => { m with pc := x ++ y }
    | .skz => if x = 0 then { m with pc := m.pc + 1 } else m
    | .skn => if x ≠ 0 then { m with pc := m.pc + 1 } else m
    | .pcl => m.setX (m.pc.setWidth 8)
    | .pch => m.setX ((m.pc >>> 8).setWidth 8)
    | .pll => if m.sp = 0 then m.raise .popEmpty
              else { m with sp := m.sp - 1, lat := m.stack.read (m.sp - 1) }
    | .ppc => if m.sp = 0 then m.raise .popEmpty
              else { m with sp := m.sp - 1, pc := m.stack.read (m.sp - 1) ++ m.lat }
    | .rti =>
      if m.sp < 2 then m.raise .popEmpty
      else
        let lat := m.stack.read (m.sp - 1)
        { m with sp := m.sp - 2, lat, pc := m.stack.read (m.sp - 2) ++ lat,
                 sel := m.ssel, page := m.spage, dev := bus.irqReturn m.dev }
    | .hlt => { m with state := .halted }
    | .nop => m
    -- Stack (§6.4)
    | .psh => if m.sp = 8191 then m.raise .pshFull
              else { m with stack := m.stack.write m.sp x, sp := m.sp + 1 }
    | .pop => if m.sp = 0 then m.raise .popEmpty
              else { m.setX (m.stack.read (m.sp - 1)) with sp := m.sp - 1 }
    | .pek => if m.sp = 0 then m else m.setX (m.stack.read (m.sp - 1))
    | .emp => { m with sp := 0 }
    | .sem => m.setX (Byte.ofBool (m.sp == 0))
    | .ful => m.setX (Byte.ofBool (m.sp == 8191))
    | .spl => m.setX (m.sp.setWidth 8)
    | .sph => m.setX ((m.sp >>> 8).setWidth 8)
    -- Scratch RAM (§6.5)
    | .ldr => let (a, m) := m.operand; let (v, m) := m.ramRead bus a; m.setX v
    | .rdx => let (v, m) := m.ramRead bus x; m.setX v
    | .rea => let (v, m) := m.ramRead bus y; m.setX v
    | .wri => { m with dev := bus.ramWrite m.dev m.bank y x }
    | .sbk => { m with bank := x }
    | .gbk => m.setX m.bank
    -- Code RAM and flash (§6.6)
    | .spg => { m with page := x.setWidth 3 }
    | .lpm => m.setX (if m.page = 0 then m.code.read (x ++ y)
                      else bus.flashRead m.dev (m.page ++ x ++ y))
    | .spm => m.flashWrite bus true
    | .ser => m.flashWrite bus false
    | .scm => if m.sp = 0 then m.raise .popEmpty
              else if x < 0x10 then m.raise .writeProt
              else { m with sp := m.sp - 1, code := m.code.write (x ++ y) (m.stack.read (m.sp - 1)) }
    -- Console I/O (§6.7)
    | .inp => match bus.input m.dev with
              | some (v, dev) => { m.setX v with dev, wait := false }
              | none => m.stall
    | .out => match bus.output m.dev x with
              | some dev => { m with dev, wait := false }
              | none => m.stall
    | .iem => m.setX (Byte.ofBool (bus.inputEmpty m.dev))
    | .ofu => m.setX (Byte.ofBool (bus.outputFull m.dev))
    | .cli => { m with dev := bus.clearInput m.dev }
    | .clo => { m with dev := bus.clearOutput m.dev }

/-- §8: is an interrupt taken in this cycle? -/
def interruptDue (m : Machine σ) : Bool :=
  if !bus.irqRequested m.dev || m.ir = Op.pll.byte || m.ir = Op.rti.byte then false
  else
    match m.state with
    | .fetch => true
    | .execute =>
      if !m.wait || m.spw then false
      else if m.ir = Op.inp.byte then bus.inputEmpty m.dev
      else m.ir = Op.out.byte && bus.outputFull m.dev
    | _ => false

/-- §8: interrupt entry. A waiting INP or OUT is abandoned and runs again
after the handler. -/
def enterInterrupt (m : Machine σ) : Machine σ :=
  let m := if m.state = .execute then { m with pc := m.pc - 1, wait := false, state := .fetch }
           else m
  if m.sp > 8189 then { m with fault := .pshFull, state := .faulted }
  else
    let stack := (m.stack.write m.sp ((m.pc >>> 8).setWidth 8)).write (m.sp + 1) (m.pc.setWidth 8)
    { m with stack, sp := m.sp + 2, ssel := m.sel, spage := m.page, sel := false, page := 0,
             dev := bus.irqAcknowledge m.dev, pc := 8 }

/-- The end of every cycle: the devices advance one cycle, and an
instruction is counted unless one is still waiting. -/
def finish (m : Machine σ) : Machine σ :=
  let m := { m with dev := bus.cycle m.dev }
  if m.state = .execute then m else { m with instructions := m.instructions + 1 }

/-- One cycle (§5). A halted or faulted machine takes no cycle. -/
def cycle (m : Machine σ) : Machine σ :=
  if m.stopped then m
  else
    finish bus <|
      if m.interruptDue bus then m.enterInterrupt bus
      else if m.state = .fetch then
        execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }
      else execute bus { m with state := .fetch }

/-- RUN or STEP after HLT. -/
def resume (m : Machine σ) : Machine σ :=
  if m.state = .halted then { m with state := .fetch } else m

def waitingForInput (m : Machine σ) : Bool := m.wait && m.ir = Op.inp.byte

end Machine
