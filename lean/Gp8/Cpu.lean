import Gp8.Machine

/-!
# The CPU

spec/isa.md §5 (the cycle), §6 (instructions), §7 (faults), §8 (the tick
interrupt) and §12 (user mode), for any bus.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- The start of the application area: user mode fetches only from here
up (§12.2). -/
def userBase : Word := 0x6000

/-- §12.3: a fault in user mode enters the kernel at `0x0080` and changes
nothing else. -/
def userFault (m : Machine σ) (f : Fault) (epc faddr : Word) : Machine σ :=
  { m.switchMode false with epc, faddr, cause := BitVec.ofNat 8 f.code, smode := true,
                            pc := 0x0080, state := .fetch, wait := false }

/-- §7: the faulting instruction changes nothing else. In kernel mode the
machine stops with PC stepped back onto the instruction; in user mode the
kernel is entered with EPC on it. Every check is made while PC is one past
the opcode, so `PC − 1` is the instruction. `faddr` is what the check
concerned. -/
def raiseAt (m : Machine σ) (f : Fault) (faddr : Word) : Machine σ :=
  if m.mode then m.userFault f (m.pc - 1) faddr
  else { m with fault := f, state := .faulted, pc := m.pc - 1 }

def raise (m : Machine σ) (f : Fault) : Machine σ := m.raiseAt f 0

/-- The instruction cannot finish: run it again next cycle. -/
def stall (m : Machine σ) : Machine σ :=
  { m with wait := true, state := .execute }

/-- `CODE[PC++]`. -/
def operand (m : Machine σ) : Byte × Machine σ :=
  (m.code.read m.pc, { m with pc := m.pc + 1 })

/-- An instruction's operand byte, which user mode may fetch only from the
application area (§12.2). -/
def withOperand (m : Machine σ) (k : Byte → Machine σ → Machine σ) : Machine σ :=
  if m.mode && m.pc < userBase then m.raiseAt .userFetch m.pc
  else k (m.code.read m.pc) { m with pc := m.pc + 1 }

/-- §12.2: the RAM cells user mode may read, or write. With `BANK = 1` the
window is the common area. -/
def userRam (bank a : Byte) (write : Bool) : Bool :=
  if a < 0x80 then !(write && 0x76 ≤ a)
  else if bank = 1 then !(write && 0xF6 ≤ a)
  else if (56 ≤ bank && bank ≤ 63) || bank = 255 then false
  else !(write && bank = 127 && (a = 0xAA || a = 0xAB))

/-- May this mode access `RAM[a]` through BANK? -/
def ramOk (m : Machine σ) (a : Byte) (write : Bool) : Bool :=
  !m.mode || userRam m.bank a write

def jumpBy (m : Machine σ) (offset : Byte) : Machine σ :=
  { m with pc := m.pc + offset.signExtend 16 }

/-- Scratch RAM through BANK (§3.3). -/
def ramRead (m : Machine σ) (addr : Byte) : Byte × Machine σ :=
  let (v, dev) := bus.ramRead m.dev m.bank addr
  (v, { m with dev })

/-- Read `RAM[a]` into X, after the check. -/
def ramLoad (m : Machine σ) (a : Byte) : Machine σ :=
  if m.ramOk a false then let (v, m) := m.ramRead bus a; m.setX v
  else m.raiseAt .userRead (m.bank ++ a)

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

/-- `GSR` (§6.8), in kernel mode: the user stack is the other stack. -/
def getSys (m : Machine σ) (r : Byte) : Machine σ :=
  match r.toNat with
  | 0 => m.setX m.cause
  | 1 => m.setX (m.epc.setWidth 8)
  | 2 => m.setX ((m.epc >>> 8).setWidth 8)
  | 3 => m.setX (m.faddr.setWidth 8)
  | 4 => m.setX ((m.faddr >>> 8).setWidth 8)
  | 5 => m.setX (Byte.ofBool m.smode)
  | 6 => m.setX (m.osp.setWidth 8)
  | 7 => m.setX ((m.osp >>> 8).setWidth 8)
  | 8 => if m.osp = 0 then m.raise .popEmpty
         else { m.setX (m.ostack.read (m.osp - 1)) with osp := m.osp - 1 }
  | _ => m.setX 0

/-- `SSR` (§6.8), in kernel mode. -/
def setSys (m : Machine σ) (r v : Byte) : Machine σ :=
  match r.toNat with
  | 0 => { m with cause := v }
  | 1 => { m with epc := (m.epc >>> 8).setWidth 8 ++ v }
  | 2 => { m with epc := v ++ m.epc.setWidth 8 }
  | 3 => { m with faddr := (m.faddr >>> 8).setWidth 8 ++ v }
  | 4 => { m with faddr := v ++ m.faddr.setWidth 8 }
  | 5 => { m with smode := v.getLsbD 0 }
  | 6 => { m with osp := (m.osp >>> 8).setWidth 5 ++ v }
  | 7 => { m with osp := v.setWidth 5 ++ m.osp.setWidth 8 }
  | 8 => if m.osp = 8191 then m.raise .pshFull
         else { m with ostack := m.ostack.write m.osp v, osp := m.osp + 1 }
  | _ => m

/-- Execute the instruction in IR (§6). PC already points past the opcode. -/
def execute (m : Machine σ) : Machine σ :=
  let x := m.x
  let y := m.y
  match decode m.ir with
  | none => m.raise .badOpcode
  | some op =>
    match op with
    -- Data movement (§6.1)
    | .ldx => m.withOperand fun v m => m.setX v
    | .ldy => m.withOperand fun v m => m.setY v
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
    | .cal => if m.sp > 8189 then m.raise .pshFull
              else
                let stack := (m.stack.write m.sp ((m.pc >>> 8).setWidth 8)).write (m.sp + 1)
                  (m.pc.setWidth 8)
                { m with stack, sp := m.sp + 2, pc := x ++ y }
    | .skz => if x = 0 then { m with pc := m.pc + 1 } else m
    | .skn => if x ≠ 0 then { m with pc := m.pc + 1 } else m
    | .pcl => m.setX (m.pc.setWidth 8)
    | .pch => m.setX ((m.pc >>> 8).setWidth 8)
    | .pll => if m.sp = 0 then m.raise .popEmpty
              else { m with sp := m.sp - 1, lat := m.stack.read (m.sp - 1) }
    | .ppc => if m.sp = 0 then m.raise .popEmpty
              else { m with sp := m.sp - 1, pc := m.stack.read (m.sp - 1) ++ m.lat }
    | .rti =>
      if m.mode then m.raise .userPriv
      else if m.sp < 2 then m.raise .popEmpty
      else
        let lat := m.stack.read (m.sp - 1)
        { m with sp := m.sp - 2, lat, pc := m.stack.read (m.sp - 2) ++ lat,
                 sel := m.ssel, page := m.spage, dev := bus.irqReturn m.dev }.switchMode m.imode
    | .hlt => if m.mode then m.raise .userPriv else { m with state := .halted }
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
    | .ldr =>
      -- checked before PC moves past the operand, so a fault's EPC is PC − 1
      if m.mode && m.pc < userBase then m.raiseAt .userFetch m.pc
      else
        let a := m.code.read m.pc
        if m.ramOk a false then
          let (v, m) := { m with pc := m.pc + 1 }.ramRead bus a; m.setX v
        else m.raiseAt .userRead (m.bank ++ a)
    | .rdx => m.ramLoad bus x
    | .rea => m.ramLoad bus y
    | .wri => if m.ramOk y true then { m with dev := bus.ramWrite m.dev m.bank y x }
              else m.raiseAt .userWrite (m.bank ++ y)
    | .sbk => { m with bank := x }
    | .gbk => m.setX m.bank
    -- Code RAM and flash (§6.6)
    | .spg => { m with page := x.setWidth 3 }
    | .lpm => if m.mode && (if m.page = 0 then x ++ y < userBase else m.page ≠ 7)
              then m.raiseAt .userRead (x ++ y)
              else m.setX (if m.page = 0 then m.code.read (x ++ y)
                           else bus.flashRead m.dev (m.page ++ x ++ y))
    | .spm => if m.mode then m.raise .userPriv else m.flashWrite bus true
    | .ser => if m.mode then m.raise .userPriv else m.flashWrite bus false
    | .scm => if m.mode && x ++ y < userBase then m.raiseAt .userWrite (x ++ y)
              else if m.sp = 0 then m.raise .popEmpty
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
    -- Modes (§6.8, §12.3)
    | .sys => m.withOperand fun n m =>
      { m.switchMode false with epc := m.pc, smode := m.mode,
                                cause := 0x80 ||| (n &&& 0x7F), pc := 0x0080 }
    | .rte => if m.mode then m.raise .userPriv
               else { m with pc := m.epc }.switchMode m.smode
    | .gsr => if m.mode then m.raise .userPriv else m.getSys y
    | .ssr => if m.mode then m.raise .userPriv else m.setSys y x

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

/-- §8: interrupt entry, onto the kernel stack. A waiting INP or OUT is
abandoned and runs again after the handler. -/
def enterInterrupt (m : Machine σ) : Machine σ :=
  let m := if m.state = .execute then { m with pc := m.pc - 1, wait := false, state := .fetch }
           else m
  if (if m.mode then m.osp else m.sp) > 8189 then { m with fault := .pshFull, state := .faulted }
  else
    let m := { m.switchMode false with imode := m.mode }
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
        if m.mode && m.pc < userBase then m.userFault .userFetch m.pc m.pc
        else execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }
      else execute bus { m with state := .fetch }

/-- RUN or STEP after HLT. -/
def resume (m : Machine σ) : Machine σ :=
  if m.state = .halted then { m with state := .fetch } else m

def waitingForInput (m : Machine σ) : Bool := m.wait && m.ir = Op.inp.byte

end Machine
