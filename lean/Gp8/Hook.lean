import Gp8.TickUser
import Gp8.Isolation

/-!
# A program's tick hook returning

`k_sethook` lets a program have a routine (its hook) run at every tick.
`TickUser.lean` proves how the tick handler enters the hook: in user mode,
with the gate `0x0008` on the program's stack and the program's PC on the
kernel stack. This file proves the way back.

The hook's `RET` returns to `0x0008`; fetching there in user mode is a
fault (F08), which enters the kernel at `0x0080` (`Entry.lean`), and the
entry takes a fault to `u_fault`. `u_fault` recognizes the hook's gate
(EPC = `0x0008` and `tk_busy` set) and goes to `irq_hookret`, which
restores A, B and BANK from bank 255 and returns, with `RTI`, to the
interrupted program.

* `hook_return`: from `u_fault` with the gate's fault, the kernel's code
  returns to the program's PC in user mode with A, B and BANK from
  `tk_a`, `tk_b` and `tk_bank`, SEL and PAGE as interrupt entry saved
  them, and `tk_busy` cleared.

`make test` checks that `ufaultCode` is the kernel's.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- Where `u_fault` starts (`uFault`). -/
def ufaultAddr : Word := 0x00FF

/-- u_fault's bytes, from `ufaultAddr` to its jump to `irq_hookret`. -/
def ufaultCode : List Byte :=
  [Op.ldr.byte, 0x7D, Op.ldy.byte, 0x08, Op.equ.byte, Op.ldy.byte, 0x29, Op.jz.byte,
   Op.ldy.byte, 0x02, Op.gsr.byte, Op.ldy.byte, 0x23, Op.jnz.byte, Op.ldy.byte, 0x01,
   Op.gsr.byte, Op.ldy.byte, 0x09, Op.jnz.byte, Op.pop.byte, Op.ldy.byte, 0x70, Op.wri.byte,
   Op.ldy.byte, 0x70, Op.ldx.byte, 0x05, Op.gto.byte, Op.ldy.byte, 0x08, Op.equ.byte,
   Op.ldy.byte, 0x0E, Op.jz.byte, Op.ldx.byte, 0xFF, Op.sbk.byte, Op.ldr.byte, 0xFF,
   Op.ldy.byte, 0x06, Op.jz.byte, Op.pop.byte, Op.ldy.byte, 0x68, Op.ldx.byte, 0x06,
   Op.gto.byte]

-- 44 instructions (45 when SEL is 1 and NORMSEL's `SEL` runs).
set_option maxHeartbeats 8000000 in
/-- The hook's return. The machine is at `u_fault` in kernel mode, as the
entry leaves it for the fault of the hook's `RET` to the gate: `K_T0` = 8,
EPC = `0x0008`, the program's X pushed on the kernel stack above the
interrupted PC (high byte at `sp - 3`), `tk_busy` set, IMODE = user (as
interrupt entry left it: the hook ran with the tick's interrupt still
acknowledged). Then the kernel's code returns, with `RTI`, to the
interrupted PC in user mode, with A, B and BANK from `tk_a`, `tk_b` and
`tk_bank`, SEL and PAGE from SSEL and SPAGE, the program's stack as the
current one again, the kernel stack popped to below the PC, and
`tk_busy` cleared; no other RAM cell of bank 255 or of any other bank's
window changes. -/
theorem hook_return (m : Machine σ) (cr : CommonRam bus) (tr : TickRam bus)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = ufaultAddr)
    (hcode : CodeAt m.code ufaultAddr ufaultCode) (hirqc : CodeAt m.code irqAddr irqCode)
    (ht0 : cr.val m.dev 0x7D = 8) (hepc : m.epc = 0x0008) (hbusy : tr.val m.dev 0xFF 0xFF ≠ 0)
    (himode : m.imode = true) (hsp : 3 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8189) :
    ∃ n, let m' := run bus n m
      m'.pc = m.stack.read (m.sp - 3) ++ m.stack.read (m.sp - 2) ∧ m'.state = .fetch ∧
      m'.mode = true ∧ m'.a = tr.val m.dev 0xFF 0xC0 ∧ m'.b = tr.val m.dev 0xFF 0xC1 ∧
      m'.bank = tr.val m.dev 0xFF 0xC2 ∧ m'.sel = m.ssel ∧ m'.page = m.spage ∧
      m'.sp = m.osp ∧ m'.stack = m.ostack ∧ m'.osp = m.sp - 3 ∧
      (∀ i, i < m.sp - 3 → m'.ostack.read i = m.stack.read i) ∧
      m'.code = m.code ∧ m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧
      m'.faddr = m.faddr ∧ m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧
      m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xFF = 0 ∧
      (∀ a, a ≠ 0xFF → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) := by
  have r : ∀ d a, 128#8 ≤ a → bus.ramRead d 255#8 a = (tr.val d 255#8 a, d) := tr.read
  have rc : ∀ d bank, bus.ramRead d bank 125#8 = (cr.val d 125#8, d) :=
    fun d bank => cr.read d bank _ (by decide)
  have ws : ∀ d a v, 128#8 ≤ a → tr.val (bus.ramWrite d 255#8 a v) 255#8 a = v := tr.write_same
  have wo : ∀ d a v a', 128#8 ≤ a → a' ≠ a →
      tr.val (bus.ramWrite d 255#8 a v) 255#8 a' = tr.val d 255#8 a' := tr.write_other
  have wb : ∀ d a v bank a', 128#8 ≤ a → bank ≠ 255#8 →
      tr.val (bus.ramWrite d 255#8 a v) bank a' = tr.val d bank a' := tr.write_bank
  have hcy := tr.cycle
  have hrt := tr.irqReturn
  have hcc := cr.cycle
  have ht0' : cr.val m.dev 125#8 = 8#8 := ht0
  have hbusy' : ¬ tr.val m.dev 255#8 255#8 = 0#8 := hbusy
  simp only [CodeAt, ufaultCode, irqCode, ufaultAddr, irqAddr] at hcode hirqc hpc
  simp at hcode hirqc hpc
  have s1 : m.sp - 1 ≠ 8191 := by bv_omega
  have s2 : m.sp ≠ 0 := by bv_omega
  have s3 : m.sp - 1 ≠ 0 := by bv_omega
  have e1 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  have e2 : m.sp - 1 + 1 = m.sp := by bv_omega
  have e3 : m.sp - 1 - 2 = m.sp - 3 := by bv_omega
  have e4 : m.sp - 2 - 1 = m.sp - 3 := by bv_omega
  have i1 : ∀ i, i < m.sp - 3 → m.sp - 1 ≠ i := by intros; bv_omega
  simp only [ne_eq] at s1 s2 s3 i1
  simp at s1 s2 s3 e1 e2 e3 e4 i1
  have l3 : ¬ m.sp - 1#13 < 2#13 := by bv_omega
  clear hsp hroom ht0 hbusy
  cases hsel : m.sel
  · exact ⟨44, by hook_run⟩
  · exact ⟨45, by hook_run⟩

/-! ## What else stays put -/

/-- No instruction changes IMODE, SSEL or SPAGE: only interrupt entry
writes them. -/
theorem execute_saved (m : Machine σ) :
    (execute bus m).imode = m.imode ∧ (execute bus m).ssel = m.ssel ∧
      (execute bus m).spage = m.spage := by
  cases hm : m.mode <;>
  · unfold execute
    split
    · simp [raise, raiseAt, userFault, switchMode, hm]
    · rename_i op _
      cases op <;>
        simp [raise, raiseAt, userFault, switchMode, stall, withOperand, ramLoad, jumpBy, ramRead,
          getSys, setSys, setX, setY, flashWrite, hm] <;>
        (repeat' split) <;> simp_all

/-- Without interrupts, no cycle changes them. -/
theorem cycle_saved (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false) :
    (m.cycle bus).imode = m.imode ∧ (m.cycle bus).ssel = m.ssel ∧
      (m.cycle bus).spage = m.spage := by
  cases hns : m.stopped
  · have hi : m.interruptDue bus = false := by simp [interruptDue, hirq]
    have e : m.cycle bus = finish bus
        (if m.state = .fetch then
          if m.mode && m.pc < userBase then m.userFault .userFetch m.pc m.pc
          else execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }
        else execute bus { m with state := .fetch }) := by
      simp only [cycle, hns, hi, Bool.false_eq_true, ite_false]
    rw [e]
    simp only [finish_imode, finish_ssel, finish_spage]
    split
    · split
      · unfold userFault switchMode; split <;> simp
      · exact execute_saved bus _
    · exact execute_saved bus _
  · simp [cycle, hns]

theorem run_saved (hirq : ∀ d, bus.irqRequested d = false) :
    ∀ (n : Nat) (m : Machine σ), (run bus n m).imode = m.imode ∧ (run bus n m).ssel = m.ssel ∧
      (run bus n m).spage = m.spage
  | 0, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, m => by
    obtain ⟨a1, a2, a3⟩ := run_saved hirq n (m.cycle bus)
    obtain ⟨b1, b2, b3⟩ := cycle_saved bus m hirq
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩

/-- While a program stays in user mode, every cell of the kernel stack below
its pointer stays as it was (`user_kstack`, cycle by cycle). -/
theorem user_ostack_while (m : Machine σ) (hu : m.mode = true) (hns : m.stopped = false)
    (hroom : m.osp ≤ 8189) (k : Nat) (hall : ∀ j ≤ k, (run bus j m).mode = true) :
    ∀ i, i < m.osp → (run bus k m).ostack.read i = m.ostack.read i := by
  induction k generalizing m with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    have hu1 : (m.cycle bus).mode = true := hall 1 (by omega)
    have hosp := Ustart.user_osp bus m hu hu1
    have hks := user_kstack bus m hu i hi
    simp only [kstack, hu1, ite_true] at hks
    have := ih (m.cycle bus) hu1 (user_runs bus m hu hns hroom) (hosp ▸ hroom)
      (fun j hj => hall (j + 1) (by omega)) i (hosp ▸ hi)
    exact this.trans hks

/-! ## The entry, for a fault -/

/-- The steps of the entry's fault path. -/
macro "fault_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq, exec_sel, exec_ldx, exec_ldy,
    exec_psh, exec_ltu, exec_jnz, exec_gsr, exec_wri, getSys, x, y, setX, setY, jumpBy,
    Byte.ofBool, uFault, *] <;>
    (repeat' apply And.intro) <;> intros <;> simp_all <;> bv_omega)

/-- The entry's fault path in full: for a fault (`CAUSE` < `0x80`), the 9
instructions of `u_entry` push X, write `CAUSE` to `K_T0` and go to
`u_fault`, and change nothing else: every cell of the stack below the
push, the other stack, the saved registers and RAM outside `K_T0` (here,
bank 255's window, for a bus where writing `K_T0` leaves it alone). -/
theorem entry_fault (m : Machine σ) (cr : CommonRam bus) (tr : TickRam bus)
    (hw : ∀ d bank v a, 0x80 ≤ a → tr.val (bus.ramWrite d bank 0x7D v) 0xFF a = tr.val d 0xFF a)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = entryAddr)
    (hcode : CodeAt m.code entryAddr entryCode) (hf : m.cause < 0x80)
    (hroom : m.sp.toNat ≤ 8190) :
    let m' := run bus 9 m
    m'.pc = uFault ∧ m'.state = .fetch ∧ m'.mode = false ∧ m'.sp = m.sp + 1 ∧
      (∀ i, i < m.sp → m'.stack.read i = m.stack.read i) ∧
      m'.bank = m.bank ∧ m'.sel = m.sel ∧ m'.epc = m.epc ∧ m'.smode = m.smode ∧
      m'.imode = m.imode ∧ m'.ssel = m.ssel ∧ m'.spage = m.spage ∧ m'.code = m.code ∧
      m'.osp = m.osp ∧ m'.ostack = m.ostack ∧ m'.cause = m.cause ∧
      cr.val m'.dev 0x7D = m.cause ∧
      (∀ a, 0x80 ≤ a → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) := by
  have w7D : ∀ d b v, cr.val (bus.ramWrite d b 125#8 v) 125#8 = v :=
    fun d b v => cr.write_same d b _ v (by decide)
  have hw' : ∀ d bank v a, 128#8 ≤ a →
      tr.val (bus.ramWrite d bank 125#8 v) 255#8 a = tr.val d 255#8 a := hw
  have hcy := cr.cycle
  have hty := tr.cycle
  have hf' : m.cause < 128#8 := hf
  simp only [CodeAt, entryCode, entryAddr] at hcode hpc
  simp at hcode hpc
  have s1 : m.sp ≠ 8191 := by bv_omega
  have i1 : ∀ i, i < m.sp → m.sp ≠ i := by intros; bv_omega
  simp only [ne_eq] at s1 i1
  simp at s1 i1
  clear hroom hf
  cases hsel : m.sel <;> fault_run

end Machine
