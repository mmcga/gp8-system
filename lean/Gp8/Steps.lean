import Gp8.Theorems

/-!
# Running code symbolically

Tools for proofs about stretches of machine code: `run` is `n` cycles,
`CodeAt` says the code RAM holds a list of bytes, and the lemmas below let
`simp` execute one instruction at a time when the instruction register holds
a known opcode. They assume a bus that raises no interrupt, and kernel
mode.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- `n` cycles. -/
def run : Nat → Machine σ → Machine σ
  | 0, m => m
  | n + 1, m => run n (m.cycle bus)

/-- `code` holds `bytes` from address `base`. -/
def CodeAt (code : Mem 16) (base : Word) : List Byte → Prop
  | [] => True
  | b :: bs => code.read base = b ∧ CodeAt code (base + 1) bs

/-- On a bus that raises no interrupt, a cycle in FETCH in kernel mode
executes the instruction at PC. -/
theorem cycle_noirq (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) :
    m.cycle bus = finish bus (execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }) :=
  cycle_fetch bus m hk hs (by simp [interruptDue, hirq])

/-! ## Every field through `finish` -/

section fin
variable (m : Machine σ)
@[simp] theorem finish_bank : (finish bus m).bank = m.bank := by simp only [finish]; split <;> rfl
@[simp] theorem finish_dev : (finish bus m).dev = bus.cycle m.dev := by simp only [finish]; split <;> rfl
@[simp] theorem finish_y : (finish bus m).y = m.y := by simp only [finish, y]; split <;> rfl
@[simp] theorem finish_page : (finish bus m).page = m.page := by simp only [finish]; split <;> rfl
@[simp] theorem finish_ssel : (finish bus m).ssel = m.ssel := by simp only [finish]; split <;> rfl
@[simp] theorem finish_spage : (finish bus m).spage = m.spage := by simp only [finish]; split <;> rfl
@[simp] theorem finish_fault : (finish bus m).fault = m.fault := by simp only [finish]; split <;> rfl
@[simp] theorem finish_wait : (finish bus m).wait = m.wait := by simp only [finish]; split <;> rfl
@[simp] theorem finish_spw : (finish bus m).spw = m.spw := by simp only [finish]; split <;> rfl
@[simp] theorem finish_write : (finish bus m).write = m.write := by simp only [finish]; split <;> rfl
@[simp] theorem finish_instructions (h : m.state = .fetch) :
    (finish bus m).instructions = m.instructions + 1 := by simp [finish, h]
end fin

/-! ## One opcode at a time

Each lemma is `execute` for a known IR; `simp` uses them instead of the
whole instruction table. -/

section exec
variable (m : Machine σ)
theorem exec_sel (h : m.ir = Op.sel.byte) : execute bus m = { m with sel := !m.sel } := by
  simp [execute, h]
theorem exec_add (h : m.ir = Op.add.byte) : execute bus m = m.setX (m.x + m.y) := by
  simp [execute, h]
theorem exec_dec (h : m.ir = Op.dec.byte) : execute bus m = m.setX (m.x - 1) := by
  simp [execute, h]
theorem exec_ldr (hk : m.mode = false) (h : m.ir = Op.ldr.byte) :
    execute bus m = ({ m with pc := m.pc + 1 }.ramRead bus (m.code.read m.pc)).2.setX
      ({ m with pc := m.pc + 1 }.ramRead bus (m.code.read m.pc)).1 := by
  simp [execute, h, ramOk, hk]
theorem exec_ldx (hk : m.mode = false) (h : m.ir = Op.ldx.byte) :
    execute bus m = { m with pc := m.pc + 1 }.setX (m.code.read m.pc) := by
  simp [execute, h, withOperand, hk]
theorem exec_ldy (hk : m.mode = false) (h : m.ir = Op.ldy.byte) :
    execute bus m = { m with pc := m.pc + 1 }.setY (m.code.read m.pc) := by
  simp [execute, h, withOperand, hk]
theorem exec_psh (h : m.ir = Op.psh.byte) :
    execute bus m = if m.sp = 8191 then m.raise .pshFull
      else { m with stack := m.stack.write m.sp m.x, sp := m.sp + 1 } := by
  simp [execute, h]
theorem exec_pop (h : m.ir = Op.pop.byte) :
    execute bus m = if m.sp = 0 then m.raise .popEmpty
      else { m.setX (m.stack.read (m.sp - 1)) with sp := m.sp - 1 } := by
  simp [execute, h]
theorem exec_xch (h : m.ir = Op.xch.byte) : execute bus m = { m with a := m.b, b := m.a } := by
  simp [execute, h]
theorem exec_ltu (h : m.ir = Op.ltu.byte) :
    execute bus m = m.setX (Byte.ofBool (decide (m.x < m.y))) := by
  simp [execute, h]
theorem exec_equ (h : m.ir = Op.equ.byte) :
    execute bus m = m.setX (Byte.ofBool (m.x == m.y)) := by
  simp [execute, h]
theorem exec_xor (h : m.ir = Op.xor.byte) : execute bus m = m.setX (m.x ^^^ m.y) := by
  simp [execute, h]
theorem exec_bor (h : m.ir = Op.bor.byte) : execute bus m = m.setX (m.x ||| m.y) := by
  simp [execute, h]
theorem exec_clr (h : m.ir = Op.clr.byte) : execute bus m = m.setX 0 := by
  simp [execute, h]
theorem exec_jz (h : m.ir = Op.jz.byte) :
    execute bus m = if m.x = 0 then m.jumpBy m.y else m := by
  simp [execute, h]
theorem exec_pll (h : m.ir = Op.pll.byte) :
    execute bus m = if m.sp = 0 then m.raise .popEmpty
      else { m with sp := m.sp - 1, lat := m.stack.read (m.sp - 1) } := by
  simp [execute, h]
theorem exec_ppc (h : m.ir = Op.ppc.byte) :
    execute bus m = if m.sp = 0 then m.raise .popEmpty
      else { m with sp := m.sp - 1, pc := m.stack.read (m.sp - 1) ++ m.lat } := by
  simp [execute, h]
end exec

end Machine
