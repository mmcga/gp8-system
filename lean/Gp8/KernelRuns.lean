import Gp8.KernelTicks
import Gp8.Transparent

/-!
# The kernel's own code, with ticks at any moment

`tick_kernel_dev`: on the reference devices, a tick that interrupts the
kernel returns to it in a state `Sim` to the one it interrupted. With
`sim_execute`, a run of the kernel's code from that state goes on as the
run without the tick would.
-/

namespace Devices

open Machine

/-- What a tick leaves of the devices: everything but bank 255's block of
extended RAM, as in `D`. -/
def DevR (D d : Devices) : Prop :=
  d.sram = D.sram ∧ d.fb = D.fb ∧ d.flash = D.flash ∧ d.tickPeriod = D.tickPeriod ∧
  ∀ (blk off : BitVec 7), blk ≠ 0x7E → d.xram.read (blk ++ off) = D.xram.read (blk ++ off)

theorem devR_cycle (D d : Devices) : DevR D (bus.cycle d) = DevR D d := by
  obtain ⟨e1, e2, e3, e4⟩ := cycle_parts d
  simp only [bus, DevR, e1, e2, e3, e4, Ustart.cycle_fb]

theorem win_block : ((255 : Byte) ^^^ 1).setWidth 7 = 0x7E#7 := by decide

theorem devR_window (D d : Devices) (a v : Byte) (ha : 0x80 ≤ a) :
    DevR D (bus.ramWrite d 0xFF a v) = DevR D d := by
  have h : ¬ a < 0x80 := by bv_omega
  have h64 : ¬ (255 : Byte) < 64 := by decide
  have h128 : (128 : Byte) ≤ 255 := by decide
  simp only [bus, DevR, ramWrite, h, h64, h128, ite_false, ite_true, win_block]
  have hne : ∀ blk off : BitVec 7, blk ≠ 0x7E →
      (0x7E#7 ++ a.setWidth 7 : BitVec 14) ≠ blk ++ off :=
    fun blk off hb => append_ne_high (fun e => hb (by rw [← e]; rfl))
  apply propext
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun blk off hb => ?_⟩
    have := h5 blk off hb
    rwa [Mem.read_write_ne _ _ (hne blk off hb)] at this
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun blk off hb => ?_⟩
    rw [Mem.read_write_ne _ _ (hne blk off hb)]
    exact h5 blk off hb

theorem off_block : ∀ off : BitVec 7, ((off.setWidth 8 ||| 0x80 : Byte)).setWidth 7 = off := by
  decide

theorem off_high : ∀ off : BitVec 7, (0x80 : Byte) ≤ (off.setWidth 8 ||| 0x80 : Byte) := by
  decide

theorem cell_block (d : Devices) (off : BitVec 7) :
    cell d 0xFF (off.setWidth 8 ||| 0x80) = d.xram.read (0x7E#7 ++ off) := by
  have h : ¬ (off.setWidth 8 ||| 0x80 : Byte) < 0x80 := by have := off_high off; bv_omega
  have h64 : ¬ (255 : Byte) < 64 := by decide
  have h128 : (128 : Byte) ≤ 255 := by decide
  simp only [cell, h, h64, h128, ite_false, ite_true, win_block, off_block]

/-- **A tick is invisible to the kernel**, on the reference devices as they
are. A tick due when the kernel is about to fetch (below `0x6000`, with room
on its stack for the entry and the handler) is handled, and the kernel is
back in a state `Sim` to the one the tick interrupted: the same registers,
stacks, code and RAM, apart from the tick's cells. -/
theorem tick_kernel_dev (s : Machine Devices) (hns : s.stopped = false) (hk : s.mode = false)
    (hs : s.state = .fetch) (hpc : s.pc < 0x6000)
    (hvec : CodeAt s.code vectorAddr vectorCode) (hcode : CodeAt s.code irqAddr irqCode)
    (hroom : s.sp.toNat ≤ 8186) (hi : s.interruptDue bus = true) :
    ∃ l, 1 ≤ l ∧ Sim s (run bus l s) := by
  have hcyc : s.cycle bus = finish bus (s.enterInterrupt bus) := cycle_interrupt bus s hns hi
  obtain ⟨n, hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', hstk', hepc', hsmode',
    hcause', hfaddr', hcode', hosp', hostack', hfault', hwait', hspw', hwrite', -, -, hbk', hcl',
    hR⟩ :=
    tick_kernel_q bus s tickRam (fun d => d.irqEnable = false) off_irq
      (by show (bus.cycle (bus.irqAcknowledge s.dev)).irqEnable = false
          rw [off_cycle]; rfl)
      off_cycle (fun d a v => off_window d a v) hk hs hpc hvec hcode hroom
  refine ⟨1 + n, by omega, ?_⟩
  rw [run_add' bus 1 n s]
  show Sim s (run bus n (s.cycle bus))
  rw [hcyc]
  generalize run bus n (finish bus (s.enterInterrupt bus)) = m' at *
  have hr : DevR s.dev m'.dev :=
    hR (DevR s.dev) (devR_cycle s.dev) (fun d a v ha => devR_window s.dev d a v ha)
      (fun d => rfl) (fun d => rfl)
      ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr
  exact {
    a := ha', b := hb', sel := hsel', pc := hpc', sp := hsp', bank := hbank', page := hpage'
    state := by rw [hst', hs], fault := hfault', wait := hwait', spw := hspw'
    write := hwrite', code := hcode', mode := by rw [hmode', hk], osp := hosp'
    smode := hsmode', epc := hepc', faddr := hfaddr', cause := hcause'
    kstack := fun i hi => by
      simp only [kstack, ksp, hk, hmode', Bool.false_eq_true, ite_false] at hi ⊢
      exact hstk' i hi
    ustack := by simp only [hk, Bool.false_eq_true, ite_false]; exact hostack'
    dev := ⟨r1, r2, r3, r4, fun blk off hn => by
      by_cases hb : blk = 0x7E
      · subst hb
        have ht : ¬ TickOff off := fun h => hn ⟨rfl, h⟩
        have := hcl' (off.setWidth 8 ||| 0x80) ht
        simp only [tickRam] at this
        rwa [cell_block, cell_block] at this
      · exact r5 blk off hb⟩ }

/-! ## Related states run alike -/

theorem devSim_trans {d1 d2 d3 : Devices} (h1 : DevSim d1 d2) (h2 : DevSim d2 d3) :
    DevSim d1 d3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    fun blk off hn => (h2.2.2.2.2 blk off hn).trans (h1.2.2.2.2 blk off hn)⟩

theorem devSim_refl (d : Devices) : DevSim d d := ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem sim_refl (m : Machine Devices) : Sim m m where
  a := rfl
  b := rfl
  sel := rfl
  pc := rfl
  sp := rfl
  bank := rfl
  page := rfl
  state := rfl
  fault := rfl
  wait := rfl
  spw := rfl
  write := rfl
  code := rfl
  mode := rfl
  osp := rfl
  smode := rfl
  epc := rfl
  faddr := rfl
  cause := rfl
  kstack := fun _ _ => rfl
  ustack := rfl
  dev := devSim_refl _

theorem sim_trans {m1 m2 m3 : Machine Devices} (h1 : Sim m1 m2) (h2 : Sim m2 m3) : Sim m1 m3 where
  a := h2.a.trans h1.a
  b := h2.b.trans h1.b
  sel := h2.sel.trans h1.sel
  pc := h2.pc.trans h1.pc
  sp := h2.sp.trans h1.sp
  bank := h2.bank.trans h1.bank
  page := h2.page.trans h1.page
  state := h2.state.trans h1.state
  fault := h2.fault.trans h1.fault
  wait := h2.wait.trans h1.wait
  spw := h2.spw.trans h1.spw
  write := h2.write.trans h1.write
  code := h2.code.trans h1.code
  mode := h2.mode.trans h1.mode
  osp := h2.osp.trans h1.osp
  smode := h2.smode.trans h1.smode
  epc := h2.epc.trans h1.epc
  faddr := h2.faddr.trans h1.faddr
  cause := h2.cause.trans h1.cause
  kstack := fun i hi => by
    have e : ksp m2 = ksp m1 := by simp only [ksp, h1.mode, h1.osp, h1.sp]
    exact (h2.kstack i (e ▸ hi)).trans (h1.kstack i hi)
  ustack := by rw [← h1.mode]; exact h2.ustack.trans (h1.mode ▸ h1.ustack)
  dev := devSim_trans h1.dev h2.dev

theorem sim_finish {m m' : Machine Devices} (h : Sim m m') : Sim (finish bus m) (finish bus m') := by
  have hd : DevSim (bus.cycle m.dev) (bus.cycle m'.dev) := cycle_sim h.dev
  unfold finish
  dsimp only
  by_cases hs : m.state = .execute
  · have hs' : m'.state = .execute := h.state.trans hs
    simp only [hs, hs', ite_true]
    exact ⟨h.a, h.b, h.sel, h.pc, h.sp, h.bank, h.page, rfl, h.fault, h.wait, h.spw, h.write,
      h.code, h.mode, h.osp, h.smode, h.epc, h.faddr, h.cause, h.kstack, h.ustack, hd⟩
  · have hs' : ¬ m'.state = .execute := fun e => hs (h.state ▸ e)
    simp only [hs, hs', ite_false]
    exact ⟨h.a, h.b, h.sel, h.pc, h.sp, h.bank, h.page, h.state, h.fault, h.wait, h.spw, h.write,
      h.code, h.mode, h.osp, h.smode, h.epc, h.faddr, h.cause, h.kstack, h.ustack, hd⟩

/-- The quiet bus runs instructions as the reference devices do. -/
theorem execute_quiet (m : Machine Devices) : execute quiet m = execute bus m := rfl

theorem finish_quiet (m : Machine Devices) : finish quiet m = finish bus m := rfl

/-- What a kernel state needs for a tick to be handled there and for its
next instruction to run alike from a related state: not stopped, in kernel
mode, about to fetch below `0x6000`, room on the stack for the tick, the
vector and the handler in place, and a pure next instruction. -/
structure Ready (t : Machine Devices) : Prop where
  runs : t.stopped = false
  kernel : t.mode = false
  fetch : t.state = .fetch
  pc : t.pc < 0x6000
  room : t.sp.toNat ≤ 8186
  vec : CodeAt t.code vectorAddr vectorCode
  irq : CodeAt t.code irqAddr irqCode
  pure : Pure t

/-- One instruction from related states, no tick due. -/
theorem sim_cycle (t s : Machine Devices) (hsim : Sim t s) (hr : Ready t)
    (hi : s.interruptDue bus = false) : Sim (t.cycle quiet) (s.cycle bus) := by
  have hns : s.stopped = false := by simp only [stopped, hsim.state, hr.fetch]; rfl
  have ct : t.cycle quiet = finish bus (execute bus { t with ir := t.code.read t.pc, pc := t.pc + 1 }) := by
    simp only [Machine.cycle, hr.runs, interruptDue, quiet_irq, hr.fetch, hr.kernel,
      Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.true_or, cond_true,
      Bool.and_false, Bool.false_and, decide_true]
    rfl
  have cs : s.cycle bus = finish bus (execute bus { s with ir := s.code.read s.pc, pc := s.pc + 1 }) := by
    have hk : s.mode = false := hsim.mode.trans hr.kernel
    have hf : s.state = .fetch := hsim.state.trans hr.fetch
    simp [Machine.cycle, hns, hi, hf, hk]
  rw [ct, cs]
  apply sim_finish
  have he : { s with ir := s.code.read s.pc, pc := s.pc + 1 } =
      ticked { t with ir := t.code.read t.pc, pc := t.pc + 1 } s.dev s.imode s.ssel s.spage s.lat
        s.instructions s.stack := by
    have u := hsim.ustack
    simp only [hr.kernel, Bool.false_eq_true, ite_false] at u
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      -, -, -⟩ := hsim
    cases s; cases t
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 u
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 u
    rfl
  rw [he]
  obtain ⟨p1, p2, p3, p4⟩ := hr.pure
  exact sim_execute _ _ _ _ _ _ _ _ hr.kernel
    (fun i hi => by
      have := hsim.kstack i (by simp only [ksp, hr.kernel, Bool.false_eq_true, ite_false]; exact hi)
      simpa [kstack, hr.kernel, hsim.mode] using this)
    hsim.dev ⟨p1, p2, p3, p4⟩

/-! ## A run of the kernel's code -/

/-- **The kernel's code, with ticks at any moment.** `T` is a run of the
kernel's code with no tick (`T (i+1)` is `T i`'s next cycle on the quiet
bus), each of its states before the `N`th `Ready`. Then on the reference
devices as they are, from a state related to `T 0`, at every step `k` of
the run there is an anchor `j ≤ k`, a state related to some `T i`, that is
related to `T N`, or from which the run reaches another such anchor after
`k`: until it is related to `T N`, the run is at the kernel's code where
`T` is, or handling a tick and coming back to it. -/
theorem kernel_ticks (T : Nat → Machine Devices) (N : Nat)
    (hT : ∀ i < N, T (i + 1) = (T i).cycle quiet) (hr : ∀ i < N, Ready (T i))
    (s0 : Machine Devices) (h0 : Sim (T 0) s0) :
    ∀ k, ∃ j ≤ k, (∃ i ≤ N, Sim (T i) (run bus j s0)) ∧
      (Sim (T N) (run bus j s0) ∨
        ∃ l, k < j + l ∧ ∃ i ≤ N, Sim (T i) (run bus (j + l) s0)) := by
  apply run_anchors bus (fun s => ∃ i ≤ N, Sim (T i) s) (fun s => Sim (T N) s)
  · rintro s ⟨i, hiN, hs⟩
    by_cases e : i = N
    · subst e; exact Or.inl hs
    · have hiN' : i < N := by omega
      have r := hr i hiN'
      right
      cases hd : s.interruptDue bus
      · refine ⟨1, Nat.le_refl 1, i + 1, hiN', ?_⟩
        rw [hT i hiN']
        exact sim_cycle (T i) s hs r hd
      · obtain ⟨l, hl, h⟩ := tick_kernel_dev s
          (by simp only [stopped, hs.state, r.fetch]; rfl) (hs.mode.trans r.kernel)
          (hs.state.trans r.fetch) (hs.pc ▸ r.pc) (hs.code ▸ r.vec) (hs.code ▸ r.irq)
          (hs.sp ▸ r.room) hd
        exact ⟨l, hl, i, Nat.le_of_lt hiN', sim_trans hs h⟩
  · exact ⟨0, Nat.zero_le _, h0⟩

end Devices
