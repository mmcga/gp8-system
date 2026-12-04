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
* `hook_cycle`: on the reference devices, all of it together. A tick with a
  hook set interrupts a program; the kernel enters the hook; whatever the
  hook does in user mode, if it returns (reaches the gate), the kernel
  returns to the program at the instruction it interrupted, with A, B,
  BANK, SEL and PAGE as they were and the kernel stack as it was. The
  program's own stack and RAM are as the hook left them.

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
window changes. `Q` and `R` are as in `tick_return_q`. -/
theorem hook_return_q (m : Machine σ) (cr : CommonRam bus) (tr : TickRam bus)
    (Q : σ → Prop) (hirq : ∀ d, Q d → bus.irqRequested d = false) (hQ : Q m.dev)
    (hQc : ∀ d, Q (bus.cycle d) = Q d) (hQw : ∀ d a v, Q (bus.ramWrite d 0xFF a v) = Q d)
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
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ R : σ → Prop, (∀ d, R (bus.cycle d) = R d) →
        (∀ d a v, 0x80 ≤ a → R (bus.ramWrite d 0xFF a v) = R d) →
        (∀ d, R (bus.irqReturn d) = R d) → R m.dev → R m'.dev) := by
  have r : ∀ d a, 128#8 ≤ a → bus.ramRead d 255#8 a = (tr.val d 255#8 a, d) := tr.read
  have rc : ∀ d bank, bus.ramRead d bank 125#8 = (cr.val d 125#8, d) :=
    fun d bank => cr.read d bank _ (by decide)
  have ws : ∀ d a v, 128#8 ≤ a → tr.val (bus.ramWrite d 255#8 a v) 255#8 a = v := tr.write_same
  have wo : ∀ d a v a', 128#8 ≤ a → a' ≠ a →
      tr.val (bus.ramWrite d 255#8 a v) 255#8 a' = tr.val d 255#8 a' := tr.write_other
  have wb : ∀ d a v bank a', 128#8 ≤ a → bank ≠ 255#8 →
      tr.val (bus.ramWrite d 255#8 a v) bank a' = tr.val d bank a' := tr.write_bank
  have hQw' : ∀ d a v, Q (bus.ramWrite d 255#8 a v) = Q d := hQw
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
  · exact ⟨44, by q_run⟩
  · exact ⟨45, by q_run⟩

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
  obtain ⟨n, h⟩ := hook_return_q bus m cr tr (fun _ => True) (fun d _ => hirq d) trivial
    (fun _ => rfl) (fun _ _ _ => rfl) hk hs hpc hcode hirqc ht0 hepc hbusy himode hsp hroom
  refine ⟨n, ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, -⟩ := h
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24⟩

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

/-- When no interrupt is due, no cycle changes them. -/
theorem cycle_saved' (m : Machine σ) (hi : m.interruptDue bus = false) :
    (m.cycle bus).imode = m.imode ∧ (m.cycle bus).ssel = m.ssel ∧
      (m.cycle bus).spage = m.spage := by
  cases hns : m.stopped
  · have e : m.cycle bus = finish bus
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

theorem cycle_saved (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false) :
    (m.cycle bus).imode = m.imode ∧ (m.cycle bus).ssel = m.ssel ∧
      (m.cycle bus).spage = m.spage :=
  cycle_saved' bus m (by simp [interruptDue, hirq])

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

macro "faultq_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq', exec_sel, exec_ldx, exec_ldy,
    exec_psh, exec_ltu, exec_jnz, exec_gsr, exec_wri, getSys, x, y, setX, setY, jumpBy,
    Byte.ofBool, uFault, *] <;>
    (repeat' apply And.intro) <;> intros <;> simp_all <;> bv_omega)

/-- The entry's fault path in full: for a fault (`CAUSE` < `0x80`), the 9
instructions of `u_entry` push X, write `CAUSE` to `K_T0` and go to
`u_fault`, and change nothing else: every cell of the stack below the
push, the other stack, the saved registers and RAM outside `K_T0` (here,
bank 255's window, for a bus where writing `K_T0` leaves it alone). `Q` is
as in `tick_return_q`, kept by writes to `K_T0`; so is `R`. -/
theorem entry_fault_q (m : Machine σ) (cr : CommonRam bus) (tr : TickRam bus)
    (hw : ∀ d bank v a, 0x80 ≤ a → tr.val (bus.ramWrite d bank 0x7D v) 0xFF a = tr.val d 0xFF a)
    (Q : σ → Prop) (hirq : ∀ d, Q d → bus.irqRequested d = false) (hQ : Q m.dev)
    (hQc : ∀ d, Q (bus.cycle d) = Q d) (hQw : ∀ d bank v, Q (bus.ramWrite d bank 0x7D v) = Q d)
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
      (∀ a, 0x80 ≤ a → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) ∧
      (∀ R : σ → Prop, (∀ d, R (bus.cycle d) = R d) →
        (∀ d bank v, R (bus.ramWrite d bank 0x7D v) = R d) → R m.dev → R m'.dev) := by
  have w7D : ∀ d b v, cr.val (bus.ramWrite d b 125#8 v) 125#8 = v :=
    fun d b v => cr.write_same d b _ v (by decide)
  have hw' : ∀ d bank v a, 128#8 ≤ a →
      tr.val (bus.ramWrite d bank 125#8 v) 255#8 a = tr.val d 255#8 a := hw
  have hQw' : ∀ d bank v, Q (bus.ramWrite d bank 125#8 v) = Q d := hQw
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
  cases hsel : m.sel <;> faultq_run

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
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, -⟩ :=
    entry_fault_q bus m cr tr hw (fun _ => True) (fun d _ => hirq d) trivial (fun _ => rfl)
      (fun _ _ _ => rfl) hk hs hpc hcode hf hroom
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩

theorem run_add : ∀ (a b : Nat) (m : Machine σ), run bus (a + b) m = run bus b (run bus a m)
  | 0, b, m => by simp [run]
  | a + 1, b, m => by
    rw [Nat.add_right_comm]; exact run_add a b (m.cycle bus)

end Machine

/-! ## The whole cycle, on the reference devices -/

namespace Devices

open Machine

/-- `tickRam` for the quiet bus: its RAM is the reference devices' RAM. -/
def quietTick : TickRam quiet where
  val := tickRam.val
  read := tickRam.read
  write_same := tickRam.write_same
  write_other := tickRam.write_other
  write_bank := tickRam.write_bank
  cycle := tickRam.cycle
  irqReturn := tickRam.irqReturn
  irqAcknowledge := tickRam.irqAcknowledge

/-- Writing `K_T0` leaves bank 255's window alone. -/
theorem kt0_window (d : Devices) (bank v a : Byte) (ha : 0x80 ≤ a) :
    cell (ramWrite d bank 0x7D v) 0xFF a = cell d 0xFF a := by
  have h' : ¬ a < 128#8 := by bv_omega
  simp [ramWrite, cell, h']

/-- What a program cannot change includes bank 255's window. -/
theorem kept_window {d₀ d : Devices} (hk : Kept d₀ d) (a : Byte) (ha : 0x80 ≤ a) :
    cell d 0xFF a = cell d₀ 0xFF a := by
  have h : ¬ a < 0x80 := by bv_omega
  have e : ((255 : Byte) ^^^ 1).setWidth 7 = 0x7E#7 := by decide
  have h64 : ¬ (255 : Byte) < 64 := by decide
  have h128 : (128 : Byte) ≤ 255 := by decide
  simp only [cell, h, h64, h128, ite_false, ite_true, e]
  exact hk.2.1 _

theorem kept_run (p : Machine Devices) (k : Nat) (hall : ∀ j < k, (run quiet j p).mode = true) :
    Kept p.dev (run quiet k p).dev := by
  cases k with
  | zero => exact kept_refl _
  | succ k => exact user_kept p k (fun j hj => hall j (by omega))

-- The composition only; the symbolic runs are in the theorems it uses.
set_option maxHeartbeats 4000000 in
/-- **A program's tick hook, there and back.** On the reference devices, a
tick interrupts a program `m` (in user mode, in state FETCH, at an address
in the application area) that has set a hook, with room on both stacks and
the kernel's code in place. Interrupt entry and the handler (`tick_hook`)
bring the machine to the hook in user mode, with the gate on the program's
stack. Then, whatever the hook does, if it stays in user mode until it
returns (reaches the gate `0x0008` in state FETCH, as its `RET` does), the
kernel (`entry_fault`, `hook_return`) returns to the program at the
instruction the tick interrupted, with A, B, BANK, SEL and PAGE as they
were and the kernel stack (pointer and every cell below it) as it was.
The program's stack and RAM are as the hook left them. The tick's
interrupt is held off throughout, as the reference devices do from its
acknowledgement to the `RTI` (`quiet`). -/
theorem hook_cycle (m : Machine Devices) (hu : m.mode = true) (hs : m.state = .fetch)
    (hpc : userBase ≤ m.pc)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hirqc : CodeAt m.code irqAddr irqCode)
    (hentry : CodeAt m.code entryAddr entryCode) (hfault : CodeAt m.code ufaultAddr ufaultCode)
    (hroomK : m.osp.toNat ≤ 8185) (hroomU : m.sp.toNat < 0x1F00)
    (hhook : cell m.dev 0xFF 0xFE ≠ 0) :
    ∃ n, let h := run quiet n (finish quiet (m.enterInterrupt quiet))
      h.mode = true ∧ h.state = .fetch ∧ h.pc = cell m.dev 0xFF 0xFE ++ cell m.dev 0xFF 0xFD ∧
      h.sp = m.sp + 2 ∧ h.stack.read m.sp = 0x00 ∧ h.stack.read (m.sp + 1) = 0x08 ∧
      (∀ i, i < m.sp → h.stack.read i = m.stack.read i) ∧
      ∀ k, (∀ j ≤ k, (run quiet j h).mode = true) → (run quiet k h).pc = 0x0008 →
        (run quiet k h).state = .fetch →
        ∃ n', let r := run quiet n' (run quiet k h)
          r.pc = m.pc ∧ r.state = .fetch ∧ r.mode = true ∧
          r.a = m.a ∧ r.b = m.b ∧ r.bank = m.bank ∧ r.sel = m.sel ∧ r.page = m.page ∧
          r.sp = (run quiet k h).sp ∧ r.stack = (run quiet k h).stack ∧
          r.osp = m.osp ∧ (∀ i, i < m.osp → r.ostack.read i = m.ostack.read i) := by
  have hcyc : ∀ d a, cell (cycle d) 0xFF a = cell d 0xFF a := fun d a => tickRam.cycle d _ a
  have hack : ∀ d a, cell (quiet.irqAcknowledge d) 0xFF a = cell d 0xFF a :=
    fun d a => tickRam.irqAcknowledge d _ a
  -- interrupt entry
  obtain ⟨k1, s1, pc1, sel1, im1, ssel1, spage1, sp1, st1, osp1, ostack1, a1, b1, bank1, code1,
    epc1, smode1, cause1, faddr1, fault1, wait1, spw1, write1, dev1⟩ :=
    enter_user quiet m hu hs (by omega)
  generalize hm1 : finish quiet (m.enterInterrupt quiet) = m1 at *
  have hdev1 : ∀ a, cell m1.dev 0xFF a = cell m.dev 0xFF a := by
    intro a; rw [dev1]; exact (hcyc _ a).trans (hack _ a)
  -- the handler, to the hook
  have hret : 0x60 ≤ m1.stack.read (m1.sp - 2) := by
    have e : m.osp + 2 - 2 = m.osp := by bv_omega
    have d0 : m.osp + 1 ≠ m.osp := by bv_omega
    rw [st1, sp1, e, Mem.read_write_ne _ _ d0, Mem.read_write_self]
    simp only [userBase] at hpc
    bv_omega
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, -, -, -, -⟩ :=
    tick_hook quiet m1 quietTick quiet_irq k1 s1 pc1 sel1 im1 (code1 ▸ hvec) (code1 ▸ hirqc)
      (by rw [sp1]; bv_omega) (by rw [sp1]; bv_omega) (by rw [osp1]; exact hroomU)
      (by show cell m1.dev 0xFF 0xFE ≠ 0; rw [hdev1]; exact hhook) hret
  refine ⟨n, ?_⟩
  generalize hh : run quiet n m1 = h at *
  have hpch : h.pc = cell m.dev 0xFF 0xFE ++ cell m.dev 0xFF 0xFD := by
    rw [h1]
    show (cell m1.dev 0xFF 0xFE ++ cell m1.dev 0xFF 0xFD : BitVec 16) =
      cell m.dev 0xFF 0xFE ++ cell m.dev 0xFF 0xFD
    rw [hdev1, hdev1]
  refine ⟨h3, h2, hpch, by rw [h12, osp1], by rw [← osp1]; exact h13,
    by rw [← osp1]; exact h14, fun i hi => by rw [h15 i (osp1 ▸ hi), ostack1], ?_⟩
  intro k hall hpck hsk
  -- the hook's run, in user mode
  have hns : h.stopped = false := by simp [stopped, h2]
  have hroomh : h.osp ≤ 8189 := by rw [h16, sp1]; bv_omega
  obtain ⟨w1, w2, w3⟩ := user_runs_while quiet h h3 hns hroomh k hall
  have w4 := user_ostack_while quiet h h3 hns hroomh k hall
  obtain ⟨w5, w6, w7⟩ := run_saved quiet quiet_irq k h
  have w8 := kept_run h k (fun j hj => hall j (by omega))
  generalize hw : run quiet k h = w at *
  have wu : w.mode = true := hw ▸ hall k (Nat.le_refl k)
  -- the hook's return: its fetch at the gate faults into the kernel
  have hlt : w.pc < userBase := by rw [hpck]; decide
  have hcf := Ustart.cycle_user_fault quiet w quiet_irq wu hsk hlt
  generalize hwc : w.cycle quiet = v at hcf
  have v1 : v.mode = false ∧ v.state = .fetch ∧ v.pc = entryAddr ∧ v.cause = 8 ∧
      v.epc = 0x0008 ∧ v.sp = w.osp ∧ v.stack = w.ostack ∧ v.osp = w.sp ∧ v.ostack = w.stack ∧
      v.imode = w.imode ∧ v.ssel = w.ssel ∧ v.spage = w.spage ∧ v.code = w.code ∧
      v.dev = cycle w.dev := by
    rw [hcf]; simp [userFault, switchMode, wu, hpck, Fault.code, entryAddr, quiet, bus]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩ := v1
  have below : ∀ (bs : List Byte) (a : Word), CodeAt m.code a bs →
      a.toNat + bs.length ≤ userBase.toNat →
      CodeAt v.code a bs := by
    intro bs a hc hl
    rw [v13]
    exact CodeAt.below (fun x hx => (w3 x hx).trans (by rw [h20, code1])) hl hc
  have hroomv : v.sp.toNat ≤ 8190 := by rw [v6, w2, h16, sp1]; bv_omega
  -- the entry, for the fault
  have e := entry_fault quiet v quietCommon quietTick
    (fun d bank v a ha => kt0_window d bank v a ha) quiet_irq v1 v2 v3
    (below _ _ hentry (by decide)) (by rw [v4]; decide) hroomv
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, -, e17, e18⟩ := e
  generalize hu2 : run quiet 9 v = u at *
  -- u_fault and irq_hookret
  have tk : ∀ a, 0x80 ≤ a → cell u.dev 0xFF a = cell h.dev 0xFF a := by
    intro a ha
    have := e18 a ha
    simp only [quietTick, tickRam] at this
    rw [this, v14, hcyc]
    exact kept_window w8 a ha
  have hk0 : quietCommon.val u.dev 0x7D = 8 := by rw [e17, v4]
  obtain ⟨n2, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, -, -, -, -, -, -, -, -, -, -, -,
    -⟩ := hook_return quiet u quietCommon quietTick quiet_irq e3 e2 e1
    (by rw [e13]; exact below _ _ hfault (by decide))
    (by rw [e13]; exact below _ _ hirqc (by decide +kernel)) hk0 (by rw [e8, v5])
    (by show cell u.dev 0xFF 0xFF ≠ 0; rw [tk 0xFF (by decide)];
        show quietTick.val h.dev 0xFF 0xFF ≠ 0; rw [h29]; decide)
    (by rw [e10, v10, w5, h9]) (by rw [e4, v6, w2, h16, sp1]; bv_omega)
    (by rw [e4, v6, w2, h16, sp1]; bv_omega)
  refine ⟨1 + (9 + n2), ?_⟩
  simp only [run_add]
  rw [show run quiet 1 w = v by rw [← hwc]; rfl, hu2]
  -- the program's PC, from the kernel stack
  have usp : u.sp = m.osp + 3 := by rw [e4, v6, w2, h16, sp1]; bv_omega
  have kst : ∀ i, i < m.osp + 2 → u.stack.read i = m1.stack.read i := by
    intro i hi
    have hv : i < v.sp := by rw [v6, w2, h16, sp1]; exact hi
    rw [e5 i hv, v7, w4 i (by rw [h16, sp1]; exact hi), h17 i (by rw [sp1]; exact hi)]
  have pchi : u.stack.read (u.sp - 3) = (m.pc >>> 8).setWidth 8 := by
    have e3' : u.sp - 3 = m.osp := by rw [usp]; bv_omega
    have d0 : m.osp + 1 ≠ m.osp := by bv_omega
    rw [e3', kst _ (by bv_omega), st1, Mem.read_write_ne _ _ d0, Mem.read_write_self]
  have pclo : u.stack.read (u.sp - 2) = m.pc.setWidth 8 := by
    have e2' : u.sp - 2 = m.osp + 1 := by rw [usp]; bv_omega
    rw [e2', kst _ (by bv_omega), st1, Mem.read_write_self]
  refine ⟨by rw [r1, pchi, pclo, word_halves], r2, r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r4]; show cell u.dev 0xFF 0xC0 = _; rw [tk _ (by decide)]
    show quietTick.val h.dev 0xFF 0xC0 = _; rw [h25, a1]
  · rw [r5]; show cell u.dev 0xFF 0xC1 = _; rw [tk _ (by decide)]
    show quietTick.val h.dev 0xFF 0xC1 = _; rw [h26, b1]
  · rw [r6]; show cell u.dev 0xFF 0xC2 = _; rw [tk _ (by decide)]
    show quietTick.val h.dev 0xFF 0xC2 = _; rw [h27, bank1]
  · rw [r7, e11, v11, w6, h10, ssel1]
  · rw [r8, e12, v12, w7, h11, spage1]
  · rw [r9, e14, v8]
  · rw [r10, e15, v9]
  · rw [r11, usp]; bv_omega
  · intro i hi
    have hi' : i < u.sp - 3 := by rw [usp]; bv_omega
    rw [r12 i hi', kst i (by bv_omega), st1]
    have n0 : m.osp ≠ i := by bv_omega
    have n1 : m.osp + 1 ≠ i := by bv_omega
    rw [Mem.read_write_ne _ _ n1, Mem.read_write_ne _ _ n0]

end Devices
