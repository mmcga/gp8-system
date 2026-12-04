import Gp8.Opcode

/-!
# Machine state and the bus

spec/isa.md §2 and §3. The CPU owns its registers, the code RAM and the
stack. Everything else (scratch RAM, the console queues, the flash, the
interrupt source) it reaches through a `Bus`, the same boundary as
`sim/bus.h`. The CPU semantics in `Cpu.lean` are defined for any bus, so
theorems about them hold whatever the devices are.
-/

/-- The controller state S. -/
inductive State where
  | fetch | execute | halted | faulted
  deriving DecidableEq, Repr

/-- The fault code F (spec §7). -/
inductive Fault where
  | none | popEmpty | pshFull | writeProt | badOpcode | badState
  deriving DecidableEq, Repr

def Fault.code : Fault → Nat
  | none => 0 | popEmpty => 1 | pshFull => 2 | writeProt => 3 | badOpcode => 4
  | badState => 5

/-- What the CPU sees of the rest of the machine; `σ` is the devices'
state. Flash addresses are `PAGE ‖ X ‖ Y`. -/
structure Bus (σ : Type) where
  /-- `RAM[addr]` through `bank` (§3.3); a read can change device state. -/
  ramRead : σ → (bank addr : Byte) → Byte × σ
  ramWrite : σ → (bank addr value : Byte) → σ
  /-- Take the oldest input byte, if any. -/
  input : σ → Option (Byte × σ)
  /-- Append an output byte; `none` when the output queue is full. -/
  output : σ → Byte → Option σ
  inputEmpty : σ → Bool
  outputFull : σ → Bool
  clearInput : σ → σ
  clearOutput : σ → σ
  flashRead : σ → BitVec 19 → Byte
  /-- Program one byte; returns the flash byte that results. -/
  flashProgram : σ → BitVec 19 → Byte → Byte × σ
  flashErase : σ → BitVec 19 → σ
  flashBusy : σ → Bool
  irqRequested : σ → Bool
  /-- Interrupt entry: enable and pending off. -/
  irqAcknowledge : σ → σ
  /-- `RTI`: enable on. -/
  irqReturn : σ → σ
  /-- Advance every device by one cycle (§10). -/
  cycle : σ → σ
  /-- What CPU reset does to the devices (§11). -/
  reset : σ → σ

/-- The whole machine: architectural state (§2), the CPU's memories, the
devices, and a count of completed instructions. -/
structure Machine (σ : Type) where
  a : Byte
  b : Byte
  sel : Bool
  pc : Word
  ir : Byte
  /-- Stack depth, 0..8191 (8191 = full). -/
  sp : BitVec 13
  lat : Byte
  bank : Byte
  page : BitVec 3
  ssel : Bool
  spage : BitVec 3
  state : State
  fault : Fault
  wait : Bool
  spw : Bool
  /-- The front-panel WRITE switch. -/
  write : Bool
  /-- The 64KiB code RAM. -/
  code : Mem 16
  /-- The stack: `2^13` cells, of which 0..8190 can hold bytes. -/
  stack : Mem 13
  dev : σ
  instructions : Nat

namespace Machine

variable {σ : Type}

/-- The active accumulator X. -/
def x (m : Machine σ) : Byte := if m.sel then m.b else m.a
/-- The inactive accumulator Y. -/
def y (m : Machine σ) : Byte := if m.sel then m.a else m.b

def setX (m : Machine σ) (v : Byte) : Machine σ :=
  if m.sel then { m with b := v } else { m with a := v }

def setY (m : Machine σ) (v : Byte) : Machine σ :=
  if m.sel then { m with a := v } else { m with b := v }

def stopped (m : Machine σ) : Bool := m.state = .halted || m.state = .faulted

/-- CPU reset (§11): registers to their reset values; WRITE, memories and
device contents are kept. -/
def reset (bus : Bus σ) (m : Machine σ) : Machine σ :=
  { m with a := 0, b := 0, sel := false, pc := 0, ir := 0, sp := 0, lat := 0,
           bank := 0, page := 0, ssel := false, spage := 0, state := .fetch,
           fault := .none, wait := false, spw := false, dev := bus.reset m.dev }

end Machine
