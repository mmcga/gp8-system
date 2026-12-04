import Gp8.Ustart
import Gp8.Tick

/-!
# Isolation: from a program's start to its first entry into the kernel

The other files each prove one piece: `Ustart.lean` that the kernel's
`u_start` enters user mode at the program's start, `Protection.lean` that
a cycle in user mode cannot change the kernel's code, stack or RAM and
leaves user mode only at `0x0080` or `0x0008`, and `Entry.lean` that the
kernel's code at `0x0080` dispatches only to where it should. This file
puts them together into one statement about the whole machine.

`isolation`: on the reference devices with the interrupt line held low
(`Devices.quiet`), start the machine in kernel mode at `u_start` with the
kernel's code for `u_start` and `u_entry` in place and a program's start
address in `K_T1:K_T0`. Then the kernel's own code runs into user mode at
that address, and from there, whatever the program is (whatever the
application area and the RAM hold), for every cycle up to and including
the first one that leaves user mode:

* the machine has not stopped;
* the code below `0x6000`, the kernel's, is what it was at the start;
* every RAM cell the kernel owns (`Devices.Kept`: banks 56-63, the private
  common cells, bank 255's block, the flash, the tick period) is what it
  was when the program started;
* while in user mode, the kernel stack is empty;
* the first state in kernel mode is at `0x0080` in FETCH, with the kernel
  stack empty and SMODE = user, and the kernel's code from there arrives
  at `entryTarget CAUSE K_CON` (the fault path, `k_sethook`, the bad-call
  path or the slot of a call that exists), changing only `K_T0` among the
  common cells, with BANK, SEL, EPC and SMODE as they were.

What is not covered: the interrupt line is held low, so a tick that
arrives while the program runs is outside the statement (`Tick.lean`
proves the handler when the tick interrupts the kernel; the hook path,
when it interrupts a program, is not proved), and what each call does
after its slot is not proved, apart from `u_chkbuf` (`Chkbuf.lean`).
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-! ## Leaving user mode -/

/-- An instruction in user mode that ends in kernel mode does so at
`0x0080`, in FETCH, with SMODE = user. -/
theorem execute_leave' (m : Machine σ) (hu : m.mode = true) (hs : m.state = .fetch) :
    (execute bus m).mode = true ∨
    ((execute bus m).pc = 0x0080 ∧ (execute bus m).state = .fetch ∧ (execute bus m).smode = true) := by
  user_cases

theorem execute_leave (m : Machine σ) (hu : m.mode = true) (hs : m.state = .fetch)
    (hk : (execute bus m).mode = false) :
    (execute bus m).pc = 0x0080 ∧ (execute bus m).state = .fetch ∧ (execute bus m).smode = true := by
  rcases execute_leave' bus m hu hs with h | h
  · rw [h] at hk; cases hk
  · exact h

/-- When no interrupt is due, a cycle from user mode that ends in
kernel mode enters at `0x0080` in FETCH, with SMODE = user, on the kernel
stack as the program left it. -/
theorem user_leave' (m : Machine σ) (hi : m.interruptDue bus = false)
    (hu : m.mode = true) (hns : m.stopped = false) (hk : (m.cycle bus).mode = false) :
    (m.cycle bus).pc = entryAddr ∧ (m.cycle bus).state = .fetch ∧
    (m.cycle bus).sp = m.osp ∧ (m.cycle bus).smode = true := by
  have key : ∀ m₀ : Machine σ, m₀.mode = true → m₀.state = .fetch → m₀.osp = m.osp →
      (execute bus m₀).mode = false →
      (execute bus m₀).pc = entryAddr ∧ (execute bus m₀).state = .fetch ∧
      (execute bus m₀).sp = m.osp ∧ (execute bus m₀).smode = true := by
    intro m₀ hu₀ hs₀ ho hk₀
    obtain ⟨h1, h2, h3⟩ := execute_leave bus m₀ hu₀ hs₀ hk₀
    have h4 := (execute_kstack bus m₀ hu₀).2
    simp only [ksp, hk₀, Bool.false_eq_true, ite_false] at h4
    exact ⟨h1, h2, h4.trans ho, h3⟩
  have e : m.cycle bus = finish bus
      (if m.state = .fetch then
        if m.mode && m.pc < userBase then m.userFault .userFetch m.pc m.pc
        else execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }
      else execute bus { m with state := .fetch }) := by
    simp only [cycle, hns, hi, Bool.false_eq_true, ite_false]
  rw [e] at hk ⊢
  simp only [finish_pc, finish_state, finish_sp, finish_mode, finish_smode] at hk ⊢
  by_cases hs : m.state = .fetch
  · by_cases hf : (m.mode && decide (m.pc < userBase)) = true
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hs),
        ite_eq_left_of_eq_true _ _ (eq_true hf)] at hk ⊢
      simp [userFault, switchMode, hu, entryAddr]
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hs),
        ite_eq_right_of_eq_false _ _ (eq_false hf)] at hk ⊢
      exact key _ hu hs rfl hk
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hk ⊢
    exact key _ hu rfl rfl hk

theorem user_leave (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hu : m.mode = true) (hns : m.stopped = false) (hk : (m.cycle bus).mode = false) :
    (m.cycle bus).pc = entryAddr ∧ (m.cycle bus).state = .fetch ∧
    (m.cycle bus).sp = m.osp ∧ (m.cycle bus).smode = true :=
  user_leave' bus m (by simp [interruptDue, hirq]) hu hns hk

/-- `run` one more cycle, taken at the end. -/
theorem run_succ' : ∀ (n : Nat) (m : Machine σ), run bus (n + 1) m = (run bus n m).cycle bus
  | 0, _ => rfl
  | n + 1, m => run_succ' n (m.cycle bus)

/-! ## The kernel's code stays in place -/

/-- Bytes held below `0x6000` are still held by code that agrees with the
old code below `0x6000`. -/
theorem CodeAt.below {c c' : Mem 16} (hc : ∀ a, a < userBase → c'.read a = c.read a) :
    ∀ {base : Word} {bs : List Byte}, base.toNat + bs.length ≤ userBase.toNat →
      CodeAt c base bs → CodeAt c' base bs
  | _, [], _, _ => trivial
  | base, b :: bs, hlen, ⟨h0, hrest⟩ => by
    have hlt : base < userBase := by
      simp only [List.length_cons] at hlen; bv_omega
    refine ⟨(hc base hlt).trans h0, CodeAt.below hc ?_ hrest⟩
    simp only [List.length_cons] at hlen
    have : (base + 1).toNat = base.toNat + 1 := by
      simp only [userBase] at hlen; bv_omega
    omega

end Machine

/-! ## The reference devices with the interrupt line held low -/

namespace Devices

open Machine

/-- The reference devices with no interrupt requested: the bus every
statement here is about. -/
def quiet : Bus Devices := { bus with irqRequested := fun _ => false }

theorem quiet_irq : ∀ d, quiet.irqRequested d = false := fun _ => rfl

/-- `commonRam` and `kfaultRam` for the quiet bus: its RAM is the reference
devices' RAM. -/
def quietCommon : CommonRam quiet where
  val := commonRam.val
  read := commonRam.read
  write_same := commonRam.write_same
  write_other := commonRam.write_other
  cycle := commonRam.cycle

def quietKfault : KfaultRam quiet where
  cell := kfaultRam.cell
  read := kfaultRam.read
  common := kfaultRam.common
  write_fault := kfaultRam.write_fault
  write_fault_other := kfaultRam.write_fault_other
  cycle := kfaultRam.cycle

/-- A program that stays in user mode keeps everything the kernel owns
(`user_kernel_ram`, cycle by cycle). -/
theorem user_kept (m : Machine Devices) (k : Nat)
    (hall : ∀ j ≤ k, (run quiet j m).mode = true) :
    Kept m.dev (run quiet (k + 1) m).dev := by
  induction k generalizing m with
  | zero => exact user_kernel_ram_irq (fun _ => false) m (hall 0 (Nat.le_refl 0))
  | succ k ih =>
    have h1 := user_kernel_ram_irq (fun _ => false) m (hall 0 (Nat.zero_le _))
    exact h1.trans (ih (m.cycle quiet) (fun j hj => hall (j + 1) (by omega)))

/-- Nothing has changed yet. -/
theorem kept_refl (d : Devices) : Kept d d := ⟨fun _ _ _ => rfl, fun _ => rfl, rfl, rfl⟩

/-! ## The whole machine -/

/-- Isolation, from a program's start to its first entry into the kernel:
see the module comment. `p` is the program's first state; `u` is any state
of the program's run up to and including the first one in kernel mode;
`e` is where the kernel's entry code takes `u`. -/
theorem isolation (m : Machine Devices) (lo hi : Byte)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = ustartAddr)
    (hustart : CodeAt m.code ustartAddr ustartCode) (hentry : CodeAt m.code entryAddr entryCode)
    (hlo : common m.dev 0x7D = lo) (hhi : common m.dev 0x7E = hi) :
    ∃ n, let p := run quiet n m
      p.mode = true ∧ p.pc = hi ++ lo ∧
      ∀ k, (∀ j < k, (run quiet j p).mode = true) →
        let u := run quiet k p
        u.stopped = false ∧
        (∀ a, a < userBase → u.code.read a = m.code.read a) ∧
        Kept p.dev u.dev ∧
        (u.mode = true → u.osp = 0) ∧
        (u.mode = false →
          u.pc = entryAddr ∧ u.state = .fetch ∧ u.sp = 0 ∧ u.smode = true ∧
          ∃ n', let e := run quiet n' u
            e.pc = entryTarget u.cause (common u.dev 0x77) ∧ e.state = .fetch ∧
            e.mode = false ∧ e.code = u.code ∧ e.sp = entrySp u.cause (common u.dev 0x77) 0 ∧
            e.bank = u.bank ∧ e.sel = u.sel ∧ e.epc = u.epc ∧ e.smode = true ∧
            (∀ a : Byte, a < 0x80 → a ≠ 0x7D → common e.dev a = common u.dev a)) := by
  have hlo' : quietKfault.cell m.dev 0 0x7D = lo := by
    rw [← hlo]; exact cell_common m.dev 0 0x7D (by decide)
  have hhi' : quietKfault.cell m.dev 0 0x7E = hi := by
    rw [← hhi]; exact cell_common m.dev 0 0x7E (by decide)
  obtain ⟨n, hu, hpc', hns, -, hrun⟩ :=
    u_start_user quiet m quietKfault lo hi quiet_irq hk hs hpc hustart hlo' hhi'
  refine ⟨n, hu, hpc', fun k hall => ?_⟩
  generalize hp : run quiet n m = p at *
  -- the state before `u`, if there is one, is in user mode
  cases k with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := hrun 0 (fun j hj => by
      rw [Nat.le_zero.mp hj]; exact hu)
    refine ⟨h1, h3, kept_refl _, fun _ => h2, fun h => ?_⟩
    simp [run, hu] at h
  | succ k =>
    have hallk : ∀ j ≤ k, (run quiet j p).mode = true := fun j hj => hall j (by omega)
    obtain ⟨hns', hosp', hcode'⟩ := hrun k hallk
    generalize hw : run quiet k p = w at *
    have hwu : w.mode = true := hw ▸ hallk k (Nat.le_refl k)
    have hstep : run quiet (k + 1) p = w.cycle quiet := by rw [← hw, run_succ']
    rw [hstep]
    have hkept : Kept p.dev (w.cycle quiet).dev := by
      rw [← hstep]; exact user_kept p k hallk
    have hcodeu : ∀ a, a < userBase → (w.cycle quiet).code.read a = m.code.read a :=
      fun a ha => (user_code quiet w hwu a ha).trans (hcode' a ha)
    have hroom : w.osp ≤ 8189 := by rw [hosp']; decide
    refine ⟨user_runs quiet w hwu hns' hroom, hcodeu, hkept,
      fun h => (Machine.Ustart.user_osp quiet w hwu h).trans hosp', fun hk' => ?_⟩
    obtain ⟨hpcu, hsu, hspu, hsmu⟩ := user_leave quiet w quiet_irq hwu hns' hk'
    rw [hosp'] at hspu
    have hcodeat : CodeAt (w.cycle quiet).code entryAddr entryCode :=
      CodeAt.below hcodeu (by decide) hentry
    obtain ⟨n', e1, e2, e3, e4, e5, e6, e7, e8, e9, -, e11, -⟩ :=
      entry quiet (w.cycle quiet) quietCommon (w.cycle quiet).cause
        (common (w.cycle quiet).dev 0x77) quiet_irq hk' hsu hpcu hcodeat rfl rfl
        (by rw [hspu]; decide)
    rw [hspu] at e4
    exact ⟨hpcu, hsu, hspu, hsmu, n', e1, e2, e3, e9, e4, e5, e6, e7, e8.trans hsmu, e11⟩

end Devices
