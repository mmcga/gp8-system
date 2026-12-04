import Gp8.KernelRuns

/-!
# `u_start` with ticks at any moment

`u_start` (`Ustart.lean`) is proved with the tick held off. Here the tick may
arrive between any two of its instructions, on the reference devices as
they are: every state of its run without ticks is `Ready`
(`ustart_ready`), so `kernel_ticks` applies.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

open Ustart

/-- The steps every path needs (as in `Ustart.lean`). -/
macro "ustart_run'" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq, exec_sel, exec_clr, exec_emp,
    exec_sbk, exec_spg, exec_lda, exec_skz, exec_ssr, exec_ldr, exec_ldx, exec_ldy, exec_wri,
    exec_rte, setSys, ramRead, x, y, setX, setY, switchMode, setWidth_append13,
    setWidth_append16, *])

set_option maxHeartbeats 4000000 in
/-- `u_start` with its number of steps: 35, or 36 when SEL is 1. -/
theorem u_start_n (m : Machine σ) (ram : KfaultRam bus) (lo hi : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = ustartAddr)
    (hcode : CodeAt m.code ustartAddr ustartCode)
    (hlo : ram.cell m.dev 0 0x7D = lo) (hhi : ram.cell m.dev 0 0x7E = hi) :
    let m' := run bus (if m.sel then 36 else 35) m
    m'.mode = true ∧ m'.pc = hi ++ lo ∧ m'.state = .fetch ∧
    m'.osp = 0 ∧ m'.sp = 2 ∧ m'.stack.read 1 = 0x00 ∧ m'.stack.read 0 = 0x00 ∧
    m'.bank = 0 ∧ m'.page = 0 ∧ m'.sel = false ∧ m'.a = hi ∧ m'.b = lo ∧
    m'.code = m.code ∧ ram.cell m'.dev 63 0xE2 = 0 ∧
    (∀ bank a, IsRamCell bank a → ¬ (bank = 63 ∧ a = 0xE2) →
      ram.cell m'.dev bank a = ram.cell m.dev bank a) := by
  -- (in the form simp leaves the code's bytes in: 125#8 is K_T0, 126#8 K_T1,
  -- 63#8 K_BANK and 226#8 k_fault)
  have r7D : ∀ d b, bus.ramRead d b 125#8 = (ram.cell d 0#8 125#8, d) := fun d b => by
    rw [ram.read d b _ (Or.inl (by decide)), ram.common d b _ (by decide)]; rfl
  have r7E : ∀ d b, bus.ramRead d b 126#8 = (ram.cell d 0#8 126#8, d) := fun d b => by
    rw [ram.read d b _ (Or.inl (by decide)), ram.common d b _ (by decide)]; rfl
  have c7D : ∀ d, ram.cell (bus.cycle d) 0#8 125#8 = ram.cell d 0#8 125#8 :=
    fun d => ram.cycle d _ _ (Or.inl (by decide))
  have c7E : ∀ d, ram.cell (bus.cycle d) 0#8 126#8 = ram.cell d 0#8 126#8 :=
    fun d => ram.cycle d _ _ (Or.inl (by decide))
  have w7D : ∀ d v, ram.cell (bus.ramWrite d 63#8 226#8 v) 0#8 125#8 = ram.cell d 0#8 125#8 :=
    fun d v => ram.write_fault_other d v _ _ (Or.inl (by decide)) (by decide)
  have w7E : ∀ d v, ram.cell (bus.ramWrite d 63#8 226#8 v) 0#8 126#8 = ram.cell d 0#8 126#8 :=
    fun d v => ram.write_fault_other d v _ _ (Or.inl (by decide)) (by decide)
  have cE2 : ∀ d, ram.cell (bus.cycle d) 63#8 226#8 = ram.cell d 63#8 226#8 :=
    fun d => ram.cycle d _ _ (Or.inr (Or.inl (by decide)))
  have wE2 : ∀ d v, ram.cell (bus.ramWrite d 63#8 226#8 v) 63#8 226#8 = v := ram.write_fault
  have hlo' : ram.cell m.dev 0#8 125#8 = lo := hlo
  have hhi' : ram.cell m.dev 0#8 126#8 = hi := hhi
  clear hlo hhi
  simp only [CodeAt, ustartCode, ustartAddr] at hcode hpc
  simp at hcode hpc
  -- every other cell, through the device cycles and the write
  have frame : ∀ bank a, IsRamCell bank a → (bank = 63#8 → ¬ a = 226#8) →
      (∀ d, ram.cell (bus.cycle d) bank a = ram.cell d bank a) ∧
      (∀ d v, ram.cell (bus.ramWrite d 63#8 226#8 v) bank a = ram.cell d bank a) :=
    fun bank a h hne => ⟨fun d => ram.cycle d bank a h,
      fun d v => ram.write_fault_other d v bank a h (fun ⟨e1, e2⟩ => hne e1 e2)⟩
  cases hsel : m.sel
  · simp only [Bool.false_eq_true, ite_false]
    ustart_run'
    intro bank a h hne
    simp only [(frame bank a h hne).1, (frame bank a h hne).2]
  · simp only [ite_true]
    ustart_run'
    intro bank a h hne
    simp only [(frame bank a h hne).1, (frame bank a h hne).2]

end Machine

namespace Devices

open Machine
open Machine.Ustart

theorem ready_iff (t : Machine Devices) :
    Ready t ↔ t.stopped = false ∧ t.mode = false ∧ t.state = .fetch ∧ t.pc < 0x6000 ∧
      t.sp.toNat ≤ 8186 ∧ CodeAt t.code vectorAddr vectorCode ∧ CodeAt t.code irqAddr irqCode ∧
      Pure t :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

set_option maxHeartbeats 16000000 in
/-- Every state of u_start's run without ticks, up to its `RTE`, is `Ready`:
in kernel mode, about to fetch one of u_start's instructions, with room on
the stack (the stack is empty after its first instruction) and a pure next
instruction. -/
theorem ustart_ready (m : Machine Devices) (hk : m.mode = false) (hs : m.state = .fetch)
    (hpc : m.pc = ustartAddr) (hcode : CodeAt m.code ustartAddr ustartCode)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hirq : CodeAt m.code irqAddr irqCode)
    (hroom : m.sp.toNat ≤ 8186) :
    ∀ i < (if m.sel then 36 else 35), Ready (run quiet i m) := by
  simp only [CodeAt, ustartCode, ustartAddr] at hcode hpc
  simp at hcode hpc
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  cases hsel : m.sel
  · intro i hi
    simp only [Bool.false_eq_true, ite_false] at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq,
        exec_sel, exec_clr, Ustart.exec_emp, Ustart.exec_sbk, Ustart.exec_spg, Ustart.exec_lda,
        Ustart.exec_skz, Ustart.exec_ssr, exec_ldr,
        exec_ldx, exec_ldy, exec_wri, setSys, Machine.ramRead, x, y, setX, setY, switchMode, stopped,
        Pure, PureOp, OkAddr, Ustart.setWidth_append13, Ustart.setWidth_append16, *]
  · intro i hi
    simp only [ite_true] at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq,
        exec_sel, exec_clr, Ustart.exec_emp, Ustart.exec_sbk, Ustart.exec_spg, Ustart.exec_lda,
        Ustart.exec_skz, Ustart.exec_ssr, exec_ldr,
        exec_ldx, exec_ldy, exec_wri, setSys, Machine.ramRead, x, y, setX, setY, switchMode, stopped,
        Pure, PureOp, OkAddr, Ustart.setWidth_append13, Ustart.setWidth_append16, *]

/-- **u_start, with ticks at any moment**, on the reference devices as they
are. From `ustartAddr` in kernel mode, with the kernel's code in place and
room on the stack, at every step `k` there is an anchor `j ≤ k`, a state
related (`Sim`) to a state of u_start's run without ticks, which is related
to its end, or from which the run reaches another such state after `k`:
until it reaches a state related to the end, the machine is in u_start or
handling a tick that interrupted it. -/
theorem ustart_ticks (m : Machine Devices) (hk : m.mode = false) (hs : m.state = .fetch)
    (hpc : m.pc = ustartAddr) (hcode : CodeAt m.code ustartAddr ustartCode)
    (hkc : KernelCode m.code) (hroom : m.sp.toNat ≤ 8186) :
    ∀ k, ∃ j ≤ k, (∃ i ≤ (if m.sel then 36 else 35), Sim (run quiet i m) (run bus j m)) ∧
      (Sim (run quiet (if m.sel then 36 else 35) m) (run bus j m) ∨
        ∃ l, k < j + l ∧ ∃ i ≤ (if m.sel then 36 else 35), Sim (run quiet i m) (run bus (j + l) m)) :=
  kernel_ticks (fun i => run quiet i m) _ (fun i _ => run_succ' quiet i m)
    (ustart_ready m hk hs hpc hcode hkc.vec hkc.irq hroom) m (sim_refl m)

/-- **The program's start, reached through ticks.** A state `p` related to
the end of u_start's run without ticks is the program's first state: in
user mode at the start `hi ‖ lo`, with A = `hi`, B = `lo`, BANK, PAGE and SEL
0, the kernel stack empty, the exit gate on the program's stack and the
kernel's code in place, its devices related (`DevSim`: the same RAM apart
from the tick's cells) to those of the end of the run without ticks, whose
RAM is `m`'s apart from `k_fault`, which reads 0. And `isolation_ticks`
holds from `p`. -/
theorem ustart_program (m : Machine Devices) (lo hi : Byte) (hk : m.mode = false)
    (hs : m.state = .fetch) (hpc : m.pc = ustartAddr) (hcode : CodeAt m.code ustartAddr ustartCode)
    (hkc : KernelCode m.code)
    (hlo : quietKfault.cell m.dev 0 0x7D = lo) (hhi : quietKfault.cell m.dev 0 0x7E = hi)
    (p : Machine Devices) (hp : Sim (run quiet (if m.sel then 36 else 35) m) p) :
    p.mode = true ∧ p.pc = hi ++ lo ∧ p.state = .fetch ∧ p.osp = 0 ∧ p.sp = 2 ∧
      p.stack.read 1 = 0x00 ∧ p.stack.read 0 = 0x00 ∧
      p.bank = 0 ∧ p.page = 0 ∧ p.sel = false ∧ p.a = hi ∧ p.b = lo ∧ p.code = m.code ∧
      DevSim (run quiet (if m.sel then 36 else 35) m).dev p.dev ∧
      quietKfault.cell (run quiet (if m.sel then 36 else 35) m).dev 63 0xE2 = 0 ∧
      (∀ bank a, IsRamCell bank a → ¬ (bank = 63 ∧ a = 0xE2) →
        quietKfault.cell (run quiet (if m.sel then 36 else 35) m).dev bank a =
          quietKfault.cell m.dev bank a) ∧
      (∀ k, ∃ j ≤ k, Anchor p.code p.dev (run bus j p) ∧
        (Exit p.code p.dev (run bus j p) ∨
          ∃ l, k < j + l ∧ Anchor p.code p.dev (run bus (j + l) p))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
    u_start_n quiet m quietKfault lo hi quiet_irq hk hs hpc hcode hlo hhi
  generalize run quiet (if m.sel then 36 else 35) m = t at *
  have u := hp.ustack
  simp only [e1, ite_true] at u
  have pm : p.mode = true := hp.mode.trans e1
  have pc : p.code = m.code := hp.code.trans e13
  have pst : p.stack = t.stack := u
  refine ⟨pm, hp.pc.trans e2, hp.state.trans e3, hp.osp.trans e4, hp.sp.trans e5,
    by rw [pst]; exact e6, by rw [pst]; exact e7, hp.bank.trans e8, hp.page.trans e9,
    hp.sel.trans e10, hp.a.trans e11, hp.b.trans e12, pc, hp.dev, e14, e15, ?_⟩
  exact isolation_ticks p (pc ▸ hkc) pm (by simp only [stopped, hp.state, e3]; rfl)
    (hp.osp.trans e4)

end Devices
