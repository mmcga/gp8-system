import Gp8.Hook
import Gp8.Anchors

/-!
# Isolation with ticks at any moment

`Isolation.lean` proves isolation with the tick's interrupt held low. This
file lets the tick arrive between any two instructions, on the reference
devices as they are (`Devices.bus`).

From interrupt entry to its `RTI` the devices hold the tick off: entry
acknowledges it (the enable goes off), and only `RTI`, or a kernel write to
the interrupt control register, turns it on again (`cycle_irqEnable`,
`ramWrite_irqEnable`). So the kernel's code proofs, stated for any bus that
requests no interrupt in states where a property `Q` holds and that keeps
`Q` (`tick_return_q`, `tick_hook_q`, `entry_fault_q`, `hook_return_q`),
apply on the reference devices with `Q d := d.irqEnable = false`.

The states of a program's run are anchors (`Prog`, `Hook`): the program,
or its hook, running in user mode with the kernel intact (`KernelOK`).
From each anchor the run either enters the kernel for some other reason
(`Exit`: a system call, a fault, the exit gate), or reaches another anchor
(`anchor_step`): one user cycle; a tick, handled and returned from or
taken into the hook; or the hook's return. `run_anchors` turns that into
`isolation_ticks`: for every step of the run there is an anchor at or
before it that is an exit, or after which the run reaches another anchor
beyond the step. So up to the first exit every step lies between two
anchors; after it nothing is stated.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- When no interrupt is due, a fetch below `0x6000` in user mode is a user
fault. -/
theorem cycle_user_fault' (m : Machine σ) (hi : m.interruptDue bus = false)
    (hu : m.mode = true) (hs : m.state = .fetch) (hpc : m.pc < userBase) :
    m.cycle bus = finish bus (m.userFault .userFetch m.pc m.pc) := by
  simp [cycle, stopped, hi, hs, hu, hpc]

/-- A waiting `INP` or `OUT` that an interrupt abandons runs again: interrupt
entry from it is interrupt entry from the instruction's fetch. -/
def restart (m : Machine σ) : Machine σ :=
  if m.state = .execute then { m with pc := m.pc - 1, wait := false, state := .fetch } else m

theorem enter_restart (m : Machine σ) : m.enterInterrupt bus = (restart m).enterInterrupt bus := by
  unfold restart
  by_cases h : m.state = .execute
  · simp only [h, ite_true]; unfold enterInterrupt; simp [h]
  · simp only [h, ite_false]

theorem restart_fetch (m : Machine σ) (h : m.state = .fetch ∨ m.state = .execute) :
    (restart m).state = .fetch := by
  unfold restart; rcases h with h | h <;> simp [h]

end Machine

namespace Devices

open Machine

/-! ## The interrupt enable -/

theorem take_irqEnable (d : Devices) : (take d).irqEnable = d.irqEnable := by
  unfold take; split <;> rfl

theorem displayCycle_irqEnable (d : Devices) : (displayCycle d).irqEnable = d.irqEnable := by
  unfold displayCycle
  dsimp only
  split <;> split <;> (try split) <;> simp [take_irqEnable]

theorem cycle_irqEnable (d : Devices) : (cycle d).irqEnable = d.irqEnable := by
  unfold cycle; dsimp only; split <;> simp [displayCycle_irqEnable]

theorem registerWrite_irqEnable (d : Devices) (reg : BitVec 7) (v : Byte) (h : reg ≠ 0x2B) :
    (registerWrite d reg v).irqEnable = d.irqEnable := by
  have h' : reg.toNat ≠ 0x2B := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  unfold registerWrite
  split
  · dsimp only; split <;> rfl
  · split <;> simp_all

/-- A write to RAM other than device register `0x2B` (bank 127, `0xAB`)
leaves the enable alone. -/
theorem ramWrite_irqEnable (d : Devices) (bank a v : Byte)
    (h : bank ≠ 127 ∨ a < 0x80 ∨ a.setWidth 7 ≠ 0x2B) :
    (ramWrite d bank a v).irqEnable = d.irqEnable := by
  unfold ramWrite
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i hb
            rcases h with h | h | h
            · exact absurd hb h
            · exfalso; bv_omega
            · exact registerWrite_irqEnable _ _ _ h
          · rfl

theorem ack_irqEnable (d : Devices) : (bus.irqAcknowledge d).irqEnable = false := rfl

theorem registerRead_irqEnable (d : Devices) (reg : BitVec 7) :
    (registerRead d reg).2.irqEnable = d.irqEnable := by
  unfold registerRead
  split
  · rfl
  · split <;> rfl

theorem ramRead_irqEnable (d : Devices) (bank a : Byte) :
    (ramRead d bank a).2.irqEnable = d.irqEnable := by
  unfold ramRead
  repeat' split
  all_goals first | rfl | exact registerRead_irqEnable _ _

/-- With the enable off, no interrupt is due. -/
theorem due_off (m : Machine Devices) (h : m.dev.irqEnable = false) :
    m.interruptDue bus = false := by
  simp [interruptDue, bus, h]

/-- What holds the tick off in the code proofs: `Q d := d.irqEnable = false`. -/
theorem off_irq : ∀ d : Devices, d.irqEnable = false → bus.irqRequested d = false := by
  intro d h; simp [bus, h]

theorem off_cycle (d : Devices) : ((bus.cycle d).irqEnable = false) = (d.irqEnable = false) := by
  simp only [bus]; rw [cycle_irqEnable]

theorem off_window (d : Devices) (a v : Byte) :
    ((bus.ramWrite d 0xFF a v).irqEnable = false) = (d.irqEnable = false) := by
  simp only [bus]; rw [ramWrite_irqEnable d 0xFF a v (Or.inl (by decide))]

theorem off_kt0 (d : Devices) (bank v : Byte) :
    ((bus.ramWrite d bank 0x7D v).irqEnable = false) = (d.irqEnable = false) := by
  simp only [bus]; rw [ramWrite_irqEnable d bank 0x7D v (Or.inr (Or.inl (by decide)))]

/-- A program's cycles keep the enable off: user mode cannot write the
interrupt control register. -/
theorem user_off (m : Machine Devices) (hu : m.mode = true) (h : m.dev.irqEnable = false) :
    (m.cycle bus).dev.irqEnable = false := by
  apply Machine.user_dev bus (fun d => d.irqEnable = false)
  · intro d bank a _ hd; simp only [bus]; rw [ramRead_irqEnable]; exact hd
  · intro d bank a v hw hd
    simp only [bus]
    rw [ramWrite_irqEnable]
    · exact hd
    · by_cases hb : bank = 127
      · subst hb
        by_cases ha : a < 0x80
        · exact Or.inr (Or.inl ha)
        · right; right
          intro e
          have : a = 0xAB := by bv_omega
          subst this
          simp [userRam] at hw
      · exact Or.inl hb
  · intro d v d' hin hd
    simp only [bus] at hin
    cases hq : d.inQ[0]? <;> simp [hq] at hin
    obtain ⟨-, rfl⟩ := hin; exact hd
  · intro d v d' hout hd
    simp only [bus] at hout
    split at hout <;> simp at hout
    subst hout; exact hd
  · intro d hd; exact hd
  · intro d hd; exact hd
  · exact hu
  · exact h
  · intro d _; rfl
  · intro d hd; simp only [bus]; rw [cycle_irqEnable]; exact hd

/-! ## The kernel intact -/

/-- The kernel's static RAM, flash and tick period as in `D0`, apart from
its scratch cell `K_T0` (the entry's) and bank 255 (`KernelWin`). -/
def KernelSram (D0 d : Devices) : Prop :=
  (∀ blk off, KernelCell blk off → ¬ (blk = 0 ∧ off = 0x7D) →
    d.sram.read (blk ++ off) = D0.sram.read (blk ++ off)) ∧
  d.flash = D0.flash ∧ d.tickPeriod = D0.tickPeriod

/-- Bank 255's window as in `D0`, apart from the tick's cells. -/
def KernelWin (D0 d : Devices) : Prop :=
  ∀ a, 0x80 ≤ a → a ∉ tickCells → cell d 0xFF a = cell D0 0xFF a

/-- Everything the kernel owns as in `D0`, apart from its scratch cells:
`K_T0` and the tick's cells (`tickCells`: the counters and the hook's saved
registers). -/
def KernelRam (D0 d : Devices) : Prop := KernelSram D0 d ∧ KernelWin D0 d

theorem kernelRam_kept {D0 d d' : Devices} (h : KernelRam D0 d) (hk : Kept d d') :
    KernelRam D0 d' := by
  obtain ⟨⟨s1, s2, s3⟩, w⟩ := h
  refine ⟨⟨fun blk off hc hn => (hk.1 blk off hc).trans (s1 blk off hc hn),
    hk.2.2.1.trans s2, hk.2.2.2.trans s3⟩, fun a ha hn => ?_⟩
  rw [kept_window hk a ha]; exact w a ha hn

theorem sram_cycle (D0 d : Devices) : KernelSram D0 (bus.cycle d) = KernelSram D0 d := by
  obtain ⟨e1, -, e3, e4⟩ := cycle_parts d
  simp only [bus, KernelSram, e1, e3, e4]

theorem sram_window (D0 d : Devices) (a v : Byte) (ha : 0x80 ≤ a) :
    KernelSram D0 (bus.ramWrite d 0xFF a v) = KernelSram D0 d := by
  have h : ¬ a < 0x80 := by bv_omega
  have h64 : ¬ (255 : Byte) < 64 := by decide
  have h128 : (128 : Byte) ≤ 255 := by decide
  simp only [bus, KernelSram, ramWrite, h, h64, h128, ite_false, ite_true]

theorem kt0_ne {blk : BitVec 6} {off : BitVec 7} (hn : ¬ (blk = 0 ∧ off = 0x7D)) :
    (0#6 ++ (0x7D : Byte).setWidth 7 : BitVec 13) ≠ blk ++ off := by
  have e : (0x7D : Byte).setWidth 7 = 0x7D#7 := by decide
  rw [e]
  by_cases hb : blk = 0
  · exact append_ne_low (fun h => hn ⟨hb, h.symm⟩)
  · exact append_ne_high (fun h => hb h.symm)

theorem sram_kt0 (D0 d : Devices) (bank v : Byte) :
    KernelSram D0 (bus.ramWrite d bank 0x7D v) = KernelSram D0 d := by
  have h : (0x7D : Byte) < 0x80 := by decide
  simp only [bus, KernelSram, ramWrite, h, ite_true]
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun blk off hc hn => ?_, h2, h3⟩
    have := h1 blk off hc hn
    rwa [Mem.read_write_ne _ _ (kt0_ne hn)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun blk off hc hn => ?_, h2, h3⟩
    rw [Mem.read_write_ne _ _ (kt0_ne hn)]
    exact h1 blk off hc hn

theorem sram_return (D0 d : Devices) : KernelSram D0 (bus.irqReturn d) = KernelSram D0 d := rfl

theorem sram_ack (D0 d : Devices) : KernelSram D0 (bus.irqAcknowledge d) = KernelSram D0 d := rfl

/-! ## Anchors: the program, and its hook -/

/-- The kernel's code the proofs use is in `C0`. -/
structure KernelCode (C0 : Mem 16) : Prop where
  vec : CodeAt C0 vectorAddr vectorCode
  irq : CodeAt C0 irqAddr irqCode
  entry : CodeAt C0 entryAddr entryCode
  fault : CodeAt C0 ufaultAddr ufaultCode

/-- The code below `0x6000` is `C0`'s. -/
def CodeBelow (C0 : Mem 16) (s : Machine Devices) : Prop :=
  ∀ a, a < userBase → s.code.read a = C0.read a

theorem KernelCode.at {C0 : Mem 16} (hk : KernelCode C0) {s : Machine Devices}
    (hc : CodeBelow C0 s) :
    CodeAt s.code vectorAddr vectorCode ∧ CodeAt s.code irqAddr irqCode ∧
      CodeAt s.code entryAddr entryCode ∧ CodeAt s.code ufaultAddr ufaultCode :=
  ⟨CodeAt.below hc (by decide) hk.vec, CodeAt.below hc (by decide +kernel) hk.irq,
   CodeAt.below hc (by decide) hk.entry, CodeAt.below hc (by decide) hk.fault⟩

/-- The program running, the kernel intact, its stack empty. -/
structure Prog (C0 : Mem 16) (D0 : Devices) (s : Machine Devices) : Prop where
  user : s.mode = true
  runs : s.stopped = false
  osp : s.osp = 0
  code : CodeBelow C0 s
  ram : KernelRam D0 s.dev

/-- The program's tick hook running: the kernel intact, the interrupted
program's PC on the kernel stack, the tick held off, `tk_busy` set. -/
structure InHook (C0 : Mem 16) (D0 : Devices) (s : Machine Devices) : Prop where
  user : s.mode = true
  runs : s.stopped = false
  osp : s.osp = 2
  imode : s.imode = true
  code : CodeBelow C0 s
  ram : KernelRam D0 s.dev
  off : s.dev.irqEnable = false
  busy : cell s.dev 0xFF 0xFF ≠ 0

def Anchor (C0 : Mem 16) (D0 : Devices) (s : Machine Devices) : Prop :=
  Prog C0 D0 s ∨ InHook C0 D0 s

/-- The next cycle enters the kernel at `0x0080`, in FETCH, from user mode,
on the kernel stack as it was, with the kernel intact. -/
def Exit (C0 : Mem 16) (D0 : Devices) (s : Machine Devices) : Prop :=
  (s.cycle bus).mode = false ∧ (s.cycle bus).pc = entryAddr ∧ (s.cycle bus).state = .fetch ∧
    (s.cycle bus).smode = true ∧ (s.cycle bus).sp = s.osp ∧
    CodeBelow C0 (s.cycle bus) ∧ KernelRam D0 (s.cycle bus).dev

/-! ## One step between anchors -/

/-- A user cycle with no interrupt: the kernel stays intact, and either the
machine stays in user mode or this is an exit. -/
theorem user_step {C0 : Mem 16} {D0 : Devices} (s : Machine Devices) (hu : s.mode = true)
    (hns : s.stopped = false) (hroom : s.osp ≤ 8189) (hi : s.interruptDue bus = false)
    (hc : CodeBelow C0 s) (hr : KernelRam D0 s.dev) :
    ((s.cycle bus).mode = true ∧ (s.cycle bus).stopped = false ∧ (s.cycle bus).osp = s.osp ∧
      (s.cycle bus).imode = s.imode ∧ CodeBelow C0 (s.cycle bus) ∧
      KernelRam D0 (s.cycle bus).dev ∧ Kept s.dev (s.cycle bus).dev) ∨ Exit C0 D0 s := by
  have hk := user_kernel_ram s hu
  have hcode : CodeBelow C0 (s.cycle bus) := fun a ha => (user_code bus s hu a ha).trans (hc a ha)
  have hram := kernelRam_kept hr hk
  cases hm : (s.cycle bus).mode
  · right
    obtain ⟨e1, e2, e3, e4⟩ := user_leave' bus s hi hu hns hm
    exact ⟨hm, e1, e2, e4, e3, hcode, hram⟩
  · left
    exact ⟨rfl, user_runs bus s hu hns hroom, Ustart.user_osp bus s hu hm,
      (cycle_saved' bus s hi).1, hcode, hram, hk⟩

theorem cell_ack_cycle (d : Devices) (a : Byte) :
    cell (bus.cycle (bus.irqAcknowledge d)) 0xFF a = cell d 0xFF a :=
  (tickRam.cycle _ _ a).trans (tickRam.irqAcknowledge _ _ a)

-- The composition only; the symbolic runs are in the theorems it uses.
set_option maxHeartbeats 4000000 in
/-- A tick interrupting the program: the handler returns to it, or enters its
hook. -/
theorem tick_step {C0 : Mem 16} {D0 : Devices} (hk : KernelCode C0) (s : Machine Devices)
    (hp : Prog C0 D0 s) (hi : s.interruptDue bus = true) :
    ∃ l, 1 ≤ l ∧ Anchor C0 D0 (run bus l s) := by
  have hst : s.state = .fetch ∨ s.state = .execute := by
    have := hp.runs; cases e : s.state <;> simp_all [stopped]
  have hcyc : s.cycle bus = finish bus ((restart s).enterInterrupt bus) := by
    rw [cycle_interrupt bus s hp.runs hi, enter_restart]
  have r1 : (restart s).mode = true := by unfold restart; split <;> simp [hp.user]
  have r2 : (restart s).osp = 0 := by unfold restart; split <;> simp [hp.osp]
  have r3 : (restart s).code = s.code := by unfold restart; split <;> rfl
  have r4 : (restart s).dev = s.dev := by unfold restart; split <;> rfl
  obtain ⟨k1, s1, pc1, sel1, im1, ssel1, spage1, sp1, st1, osp1, ostack1, a1, b1, bank1, code1,
    epc1, smode1, cause1, faddr1, fault1, wait1, spw1, write1, dev1⟩ :=
    enter_user bus (restart s) r1 (restart_fetch s hst) (by rw [r2]; decide)
  generalize finish bus ((restart s).enterInterrupt bus) = m1 at *
  rw [r2] at sp1; rw [r3] at code1; rw [r4] at dev1
  have hc1 : CodeBelow C0 m1 := fun a ha => by rw [code1]; exact hp.code a ha
  obtain ⟨cv, ci, -, -⟩ := hk.at hc1
  have hoff : m1.dev.irqEnable = false := by rw [dev1, off_cycle]; rfl
  have hwin : ∀ a, cell m1.dev 0xFF a = cell s.dev 0xFF a := fun a => by rw [dev1, cell_ack_cycle]
  have hsram : KernelSram D0 m1.dev := by rw [dev1, sram_cycle, sram_ack]; exact hp.ram.1
  have hsp2 : m1.sp = 2 := by rw [sp1]; rfl
  -- the step is entry, then the handler
  have hrun : ∀ n, run bus (1 + n) s = run bus n m1 := by
    intro n; rw [run_add' bus 1 n s]; show run bus n (s.cycle bus) = _; rw [hcyc]
  by_cases hgo : cell s.dev 0xFF 0xFE ≠ 0 ∧ 0x60 ≤ m1.stack.read (m1.sp - 2) ∧
      m1.osp.toNat < 0x1F00
  · -- into the hook
    obtain ⟨hh0, hpcg, hroomU⟩ := hgo
    obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, hR⟩ :=
      tick_hook_q bus m1 tickRam (fun d => d.irqEnable = false) off_irq hoff off_cycle
        (fun d a v => off_window d a v) k1 s1 pc1 sel1 im1 cv ci (by rw [hsp2]; decide)
        (by rw [hsp2]; decide) hroomU (by show cell m1.dev 0xFF 0xFE ≠ 0; rw [hwin]; exact hh0)
        hpcg
    refine ⟨1 + n, by omega, ?_⟩
    rw [hrun]
    generalize run bus n m1 = h at *
    right
    exact {
      user := h3
      runs := by simp [stopped, h2]
      osp := by rw [h16, hsp2]
      imode := h9
      code := fun a ha => by rw [h20]; exact hc1 a ha
      ram := ⟨hR (KernelSram D0) (sram_cycle D0) (fun d a v ha => sram_window D0 d a v ha)
          hsram, fun a ha hn => by
          have := h33 a hn
          show cell h.dev 0xFF a = _
          rw [show cell h.dev 0xFF a = tickRam.val h.dev 0xFF a from rfl, this]
          show cell m1.dev 0xFF a = _
          rw [hwin]; exact hp.ram.2 a ha hn⟩
      off := hR (fun d => d.irqEnable = false) off_cycle (fun d a v _ => off_window d a v) hoff
      busy := by show tickRam.val h.dev 0xFF 0xFF ≠ 0; rw [h29]; decide }
  · -- back to the program
    have hn : tickRam.val m1.dev 0xFF 0xFE = 0 ∨ m1.stack.read (m1.sp - 2) < 0x60 ∨
        0x1F00 ≤ m1.osp.toNat := by
      by_cases a : cell s.dev 0xFF 0xFE = 0
      · left; show cell m1.dev 0xFF 0xFE = 0; rw [hwin]; exact a
      · right
        by_cases b : m1.stack.read (m1.sp - 2) < 0x60
        · exact Or.inl b
        · right
          have b' : 0x60 ≤ m1.stack.read (m1.sp - 2) := by bv_omega
          have : ¬ m1.osp.toNat < 0x1F00 := fun c => hgo ⟨a, b', c⟩
          omega
    obtain ⟨n, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18,
      r19, r20, r21, r22, r23, r24, r25, hR⟩ :=
      tick_return_q bus m1 tickRam (fun d => d.irqEnable = false) off_irq hoff off_cycle
        (fun d a v => off_window d a v) k1 s1 pc1 sel1 im1 cv ci (by rw [hsp2]; decide)
        (by rw [hsp2]; decide) hn
    refine ⟨1 + n, by omega, ?_⟩
    rw [hrun]
    generalize run bus n m1 = r at *
    left
    exact {
      user := r3
      runs := by simp [stopped, r2]
      osp := by rw [r11, hsp2]; rfl
      code := fun a ha => by rw [r17]; exact hc1 a ha
      ram := ⟨hR (KernelSram D0) (sram_cycle D0) (fun d a v ha => sram_window D0 d a v ha)
          (sram_return D0) hsram, fun a ha hn => by
          have := r25 a hn
          rw [show cell r.dev 0xFF a = tickRam.val r.dev 0xFF a from rfl, this]
          show cell m1.dev 0xFF a = _
          rw [hwin]; exact hp.ram.2 a ha hn⟩ }

-- The composition only; the symbolic runs are in the theorems it uses.
set_option maxHeartbeats 4000000 in
/-- The hook returning through its gate: the kernel returns to the program. -/
theorem hook_return_step {C0 : Mem 16} {D0 : Devices} (hk : KernelCode C0) (s : Machine Devices)
    (hh : InHook C0 D0 s) (hpc : s.pc = 0x0008) (hs : s.state = .fetch) :
    ∃ l, 1 ≤ l ∧ Anchor C0 D0 (run bus l s) := by
  have hi := due_off s hh.off
  have hlt : s.pc < userBase := by rw [hpc]; decide
  have hcf := cycle_user_fault' bus s hi hh.user hs hlt
  generalize hv : s.cycle bus = v at hcf
  have vf : v.mode = false ∧ v.state = .fetch ∧ v.pc = entryAddr ∧ v.cause = 8 ∧
      v.epc = 0x0008 ∧ v.sp = s.osp ∧ v.imode = s.imode ∧ v.code = s.code ∧
      v.dev = Devices.cycle s.dev := by
    rw [hcf]; simp [userFault, switchMode, hh.user, hpc, Fault.code, entryAddr, bus]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := vf
  have hcv : CodeBelow C0 v := fun a ha => by rw [v8]; exact hh.code a ha
  obtain ⟨-, ci, ce, cf⟩ := hk.at hcv
  have voff : v.dev.irqEnable = false := by rw [v9, cycle_irqEnable]; exact hh.off
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    eR⟩ := entry_fault_q bus v commonRam tickRam (fun d bank v a ha => kt0_window d bank v a ha)
      (fun d => d.irqEnable = false) off_irq voff off_cycle (fun d bank v => off_kt0 d bank v)
      v1 v2 v3 ce (by rw [v4]; decide) (by rw [v6, hh.osp]; decide)
  generalize hu2 : run bus 9 v = u at *
  have uoff : u.dev.irqEnable = false :=
    eR (fun d => d.irqEnable = false) off_cycle (fun d bank v => off_kt0 d bank v) voff
  have hwin : ∀ a, 0x80 ≤ a → cell u.dev 0xFF a = cell s.dev 0xFF a := by
    intro a ha
    rw [show cell u.dev 0xFF a = tickRam.val u.dev 0xFF a from rfl, e18 a ha]
    show cell v.dev 0xFF a = _
    rw [v9]; exact tickRam.cycle _ _ a
  have usp : u.sp = 3 := by rw [e4, v6, hh.osp]; rfl
  obtain ⟨n2, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18,
    r19, r20, r21, r22, r23, r24, rR⟩ :=
    hook_return_q bus u commonRam tickRam (fun d => d.irqEnable = false) off_irq uoff off_cycle
      (fun d a v => off_window d a v) e3 e2 e1 (by rw [e13]; exact cf) (by rw [e13]; exact ci)
      (by rw [e17, v4]) (by rw [e8, v5])
      (by show cell u.dev 0xFF 0xFF ≠ 0; rw [hwin _ (by decide)]; exact hh.busy)
      (by rw [e10, v7, hh.imode]) (by rw [usp]; decide) (by rw [usp]; decide)
  refine ⟨1 + (9 + n2), by omega, ?_⟩
  rw [run_add', run_add', show run bus 1 s = v from hv, hu2]
  generalize run bus n2 u = r at *
  left
  have sv : KernelSram D0 v.dev := by rw [v9]; exact (sram_cycle D0 s.dev) ▸ hh.ram.1
  have su : KernelSram D0 u.dev :=
    eR (KernelSram D0) (sram_cycle D0) (fun d bank v => sram_kt0 D0 d bank v) sv
  exact {
    user := r3
    runs := by simp [stopped, r2]
    osp := by rw [r11, usp]; rfl
    code := fun a ha => by rw [r13, e13]; exact hcv a ha
    ram := ⟨rR (KernelSram D0) (sram_cycle D0) (fun d a v ha => sram_window D0 d a v ha)
        (sram_return D0) su, fun a ha hn => by
        have hne : a ≠ 0xFF := fun e => hn (by subst e; decide)
        rw [show cell r.dev 0xFF a = tickRam.val r.dev 0xFF a from rfl, r23 a hne]
        show cell u.dev 0xFF a = _
        rw [hwin a ha]; exact hh.ram.2 a ha hn⟩ }

/-- **One step between anchors.** From the program or its hook, the run
enters the kernel for a reason of its own (`Exit`), or reaches the program
or its hook again: after one user cycle, after a tick (handled and returned
from, or taken into the hook), or after the hook's return. -/
theorem anchor_step {C0 : Mem 16} {D0 : Devices} (hk : KernelCode C0) (s : Machine Devices)
    (hA : Anchor C0 D0 s) : Exit C0 D0 s ∨ ∃ l, 1 ≤ l ∧ Anchor C0 D0 (run bus l s) := by
  rcases hA with hp | hh
  · cases hi : s.interruptDue bus
    · rcases user_step s hp.user hp.runs (by rw [hp.osp]; decide) hi hp.code hp.ram with
        ⟨c1, c2, c3, -, c5, c6, -⟩ | he
      · exact Or.inr ⟨1, Nat.le_refl 1, Or.inl
          { user := c1, runs := c2, osp := c3.trans hp.osp, code := c5, ram := c6 }⟩
      · exact Or.inl he
    · exact Or.inr (tick_step hk s hp hi)
  · by_cases hg : s.pc = 0x0008 ∧ s.state = .fetch
    · exact Or.inr (hook_return_step hk s hh hg.1 hg.2)
    · rcases user_step s hh.user hh.runs (by rw [hh.osp]; decide) (due_off s hh.off) hh.code
        hh.ram with ⟨c1, c2, c3, c4, c5, c6, c7⟩ | he
      · exact Or.inr ⟨1, Nat.le_refl 1, Or.inr
          { user := c1, runs := c2, osp := c3.trans hh.osp, imode := c4.trans hh.imode,
            code := c5, ram := c6, off := user_off s hh.user hh.off
            busy := by
              show cell (s.cycle bus).dev 0xFF 0xFF ≠ 0
              rw [kept_window c7 _ (by decide)]; exact hh.busy }⟩
      · exact Or.inl he

/-! ## The whole run -/

/-- **Isolation, with ticks at any moment.** On the reference devices as
they are, take a program in user mode with the kernel stack empty and the
kernel's code in place (as `u_start` leaves it; the two are not composed
here). For every step `k` of its run there is an anchor `j ≤ k` (the
program, or its tick hook, running with
the kernel's code below `0x6000`, its RAM, flash and tick period as they
were, apart from `K_T0` and the tick's own cells) is either an exit (its
next cycle enters the kernel at `0x0080`, from user mode, with all of that
still true) or the run reaches another anchor after `k`: step `k` is the
program or its hook running, or the kernel handling a tick or the hook's
return, which it finishes. -/
theorem isolation_ticks (p : Machine Devices) (hk : KernelCode p.code) (hu : p.mode = true)
    (hns : p.stopped = false) (hosp : p.osp = 0) :
    ∀ k, ∃ j ≤ k, Anchor p.code p.dev (run bus j p) ∧
      (Exit p.code p.dev (run bus j p) ∨
        ∃ l, k < j + l ∧ Anchor p.code p.dev (run bus (j + l) p)) :=
  run_anchors bus (Anchor p.code p.dev) (Exit p.code p.dev) (anchor_step hk) p
    (Or.inl { user := hu, runs := hns, osp := hosp, code := fun _ _ => rfl,
              ram := ⟨⟨fun _ _ _ _ => rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩ })

end Devices
