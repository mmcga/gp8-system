import Gp8.Tick
import Gp8.Ustart

/-!
# The tick when it interrupts a program

`Tick.lean` proves the handler when the tick interrupts the kernel. This
file is about the other case: the tick interrupting a program in user mode.
Interrupt entry switches to the kernel stack, so the program's state is
saved where it cannot reach it; the handler counts the hundredth, and then:

* `tick_user`, `tick_from_user`: with no hook set, the handler returns to
  the program with its registers (A, B, SEL, PAGE, BANK, the stack
  pointers, EPC, SMODE, CAUSE, FADDR), its stack and the kernel stack
  below its pointer as they were: the tick is invisible to the program,
  apart from the counters. LAT, IR, IMODE, SSEL and SPAGE are not stated.
* `tick_hook`: with a hook set and room on the program's stack, the
  handler saves A, B and BANK in bank 255, leaves the program's PC on the
  kernel stack, pushes the gate `0x0008` on the program's stack and enters
  the hook in user mode.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

theorem cycle_noirq' (m : Machine σ) (hq : bus.irqRequested m.dev = false)
    (hk : m.mode = false) (hs : m.state = .fetch) :
    m.cycle bus = finish bus (execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }) := by
  simp [cycle, stopped, interruptDue, hq, hs, hk]

macro "q_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq', exec_sel, exec_ldx, exec_ldy,
    exec_psh, exec_pop, exec_gto, exec_gbk, exec_sbk, exec_inc, exec_lda, exec_skz, exec_rea,
    exec_wri, exec_ldr, exec_pek, exec_rti, exec_equ, exec_ltu, exec_jz, exec_jnz, exec_clr,
    exec_gsr, Ustart.exec_ssr, exec_rte, getSys, setSys, Ustart.setWidth_append16,
    ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, *] <;>
    (repeat' apply And.intro) <;> intros <;> simp_all <;> bv_omega)

macro "tickq_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq', exec_sel, exec_ldx, exec_ldy,
    exec_psh, exec_pop, exec_gto, exec_gbk, exec_sbk, exec_inc, exec_lda, exec_skz, exec_rea,
    exec_wri, exec_ldr, exec_pek, exec_rti, exec_equ, exec_ltu, exec_jz, exec_jnz, exec_clr,
    exec_gsr, getSys, Ustart.setWidth_append16,
    ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, *] <;>
    (repeat' apply And.intro) <;> intros <;> simp_all <;> bv_omega)

-- The longest path (a carry into K_SECS+3) runs 52 instructions.
set_option maxHeartbeats 16000000 in
/-- The tick handler, when it interrupted a program and returns to it:
no hook is set (`K_HOOK+1` = 0), or the program was interrupted outside the
application area, or its stack has no room for the hook's gate. The machine is at `0x0008` just after interrupt entry
from user mode: kernel mode on the kernel stack, SEL = 0, IMODE = user,
the program's PC on the kernel stack and its stack as the other stack.
Then the handler's `RTI` returns to the program in user mode: PC, A, B,
SEL, PAGE and BANK as they were, its stack and stack pointer back, the
kernel stack popped, and the rest as `tick` says.

No interrupt is requested in states where `Q` holds, and `Q` holds at the
start and is kept by device cycles and by writes to bank 255 (on the
reference devices: the enable is off, as entry leaves it). Any property `R`
of the devices that their cycles, those writes and the interrupt return
keep, the handler keeps. -/
theorem tick_return_q (m : Machine σ) (tr : TickRam bus)
    (Q : σ → Prop) (hirq : ∀ d, Q d → bus.irqRequested d = false) (hQ : Q m.dev)
    (hQc : ∀ d, Q (bus.cycle d) = Q d) (hQw : ∀ d a v, Q (bus.ramWrite d 0xFF a v) = Q d)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = vectorAddr)
    (hsel : m.sel = false) (himode : m.imode = true)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8188)
    (hnohook : tr.val m.dev 0xFF 0xFE = 0 ∨ m.stack.read (m.sp - 2) < 0x60 ∨
      0x1F00 ≤ m.osp.toNat) :
    ∃ n, let m' := run bus n m
      m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧ m'.state = .fetch ∧
      m'.mode = true ∧ m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.ssel ∧ m'.page = m.spage ∧
      m'.bank = m.bank ∧ m'.sp = m.osp ∧ m'.stack = m.ostack ∧ m'.osp = m.sp - 2 ∧
      (∀ i, i < m.sp - 2 → m'.ostack.read i = m.stack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧
      m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) ∧
      (∀ R : σ → Prop, (∀ d, R (bus.cycle d) = R d) →
        (∀ d a v, 0x80 ≤ a → R (bus.ramWrite d 0xFF a v) = R d) →
        (∀ d, R (bus.irqReturn d) = R d) → R m.dev → R m'.dev) := by
  have r : ∀ d a, 128#8 ≤ a → bus.ramRead d 255#8 a = (tr.val d 255#8 a, d) := tr.read
  have ws : ∀ d a v, 128#8 ≤ a → tr.val (bus.ramWrite d 255#8 a v) 255#8 a = v := tr.write_same
  have wo : ∀ d a v a', 128#8 ≤ a → a' ≠ a →
      tr.val (bus.ramWrite d 255#8 a v) 255#8 a' = tr.val d 255#8 a' := tr.write_other
  have wb : ∀ d a v bank a', 128#8 ≤ a → bank ≠ 255#8 →
      tr.val (bus.ramWrite d 255#8 a v) bank a' = tr.val d bank a' := tr.write_bank
  have hQw' : ∀ d a v, Q (bus.ramWrite d 255#8 a v) = Q d := hQw
  have hcy := tr.cycle
  have hrt := tr.irqReturn
  simp only [CodeAt, vectorCode, irqCode, vectorAddr, irqAddr] at hvec hcode hpc
  simp at hvec hcode hpc
  have s1 : m.sp ≠ 8191 := by bv_omega
  have s2 : m.sp + 1 ≠ 8191 := by bv_omega
  have s3 : m.sp + 2 ≠ 8191 := by bv_omega
  have s4 : m.sp + 3 ≠ 0 := by bv_omega
  have s5 : m.sp + 2 ≠ 0 := by bv_omega
  have s6 : m.sp + 1 ≠ 0 := by bv_omega
  have s7 : m.sp ≠ 0 := by bv_omega
  have s8 : m.sp - 1 ≠ 0 := by bv_omega
  have s9 : m.sp - 1 ≠ 8191 := by bv_omega
  have e1 : m.sp + 3 - 1 = m.sp + 2 := by bv_omega
  have e2 : m.sp + 2 - 1 = m.sp + 1 := by bv_omega
  have e3 : m.sp + 1 - 1 = m.sp := by bv_omega
  have e4 : m.sp - 1 + 1 = m.sp := by bv_omega
  have e5 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  have d1 : m.sp ≠ m.sp - 1 := by bv_omega
  have d2 : m.sp ≠ m.sp - 2 := by bv_omega
  have d3 : m.sp + 1 ≠ m.sp - 1 := by bv_omega
  have d4 : m.sp + 1 ≠ m.sp - 2 := by bv_omega
  have d5 : m.sp + 2 ≠ m.sp - 1 := by bv_omega
  have d6 : m.sp + 2 ≠ m.sp - 2 := by bv_omega
  have d7 : m.sp - 1 ≠ m.sp - 2 := by bv_omega
  have l2 : ¬ m.sp < 2 := by bv_omega
  have f2 : m.sp + 1 + 1 = m.sp + 2 := by bv_omega
  have f3 : m.sp + 2 + 1 = m.sp + 3 := by bv_omega
  have i0 : ∀ i, i < m.sp - 2 → m.sp ≠ i := by intros; bv_omega
  have i1 : ∀ i, i < m.sp - 2 → m.sp + 1 ≠ i := by intros; bv_omega
  have i2 : ∀ i, i < m.sp - 2 → m.sp + 2 ≠ i := by intros; bv_omega
  have i3 : ∀ i, i < m.sp - 2 → m.sp - 1 ≠ i := by intros; bv_omega
  simp only [ne_eq] at s1 s2 s3 s4 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 d7 i0 i1 i2 i3
  simp at s1 s2 s3 s4 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 d7 e1 e2 e3 e4 e5 l2 f2 f3 i0 i1 i2 i3
  have l2' : ¬ m.sp < 2#13 := by bv_omega
  have kst : ∀ (v1 v2 v3 : Byte) (i : BitVec 13), i < m.sp →
      ((((m.stack.write m.sp v1).write (m.sp + 1) v2).write (m.sp + 2) v3).write (m.sp - 1)
        (m.stack.read (m.sp - 1))).read i = m.stack.read i := by
    intro v1 v2 v3 i hi
    by_cases e : m.sp - 1 = i
    · subst e; simp
    · rw [Mem.read_write_ne _ _ e, Mem.read_write_ne _ _ (by bv_omega),
        Mem.read_write_ne _ _ (by bv_omega), Mem.read_write_ne _ _ (by bv_omega)]
  clear hsp hroom
  simp only [TickRam.secs, tickCells]
  generalize ht : tr.val m.dev 255#8 248#8 = t
  generalize hs0 : tr.val m.dev 255#8 249#8 = u0
  generalize hs1 : tr.val m.dev 255#8 250#8 = u1
  generalize hs2 : tr.val m.dev 255#8 251#8 = u2
  generalize hs3 : tr.val m.dev 255#8 252#8 = u3
  generalize hh : tr.val m.dev 255#8 254#8 = hook at hnohook
  -- which way the hook check goes
  have paths : hook = 0#8 ∨ (¬ hook = 0#8 ∧ m.stack.read (m.sp - 2#13) < 96#8) ∨
      (¬ hook = 0#8 ∧ ¬ m.stack.read (m.sp - 2#13) < 96#8 ∧
        ¬ BitVec.setWidth 8 (m.osp >>> 8) < 31#8) := by
    rcases hnohook with h | h | h
    · exact Or.inl h
    · by_cases h0 : hook = 0#8
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h0, h⟩)
    · by_cases h0 : hook = 0#8
      · exact Or.inl h0
      · by_cases hp : m.stack.read (m.sp - 2#13) < 96#8
        · exact Or.inr (Or.inl ⟨h0, hp⟩)
        · exact Or.inr (Or.inr ⟨h0, hp, by bv_omega⟩)
  clear hnohook
  by_cases c0 : t + 1#8 = 100#8
  · have c0' : t = 99#8 := by bv_omega
    by_cases c1 : u0 + 1#8 = 0#8
    · by_cases c2 : u1 + 1#8 = 0#8
      · by_cases c3 : u2 + 1#8 = 0#8
        · rcases paths with h0 | ⟨h0, hp⟩ | ⟨h0, hp, hr⟩
          · exact ⟨52, by tickq_run⟩
          · exact ⟨87, by tickq_run⟩
          · exact ⟨93, by tickq_run⟩
        · rcases paths with h0 | ⟨h0, hp⟩ | ⟨h0, hp, hr⟩
          · exact ⟨48, by tickq_run⟩
          · exact ⟨83, by tickq_run⟩
          · exact ⟨89, by tickq_run⟩
      · rcases paths with h0 | ⟨h0, hp⟩ | ⟨h0, hp, hr⟩
        · exact ⟨42, by tickq_run⟩
        · exact ⟨77, by tickq_run⟩
        · exact ⟨83, by tickq_run⟩
    · rcases paths with h0 | ⟨h0, hp⟩ | ⟨h0, hp, hr⟩
      · exact ⟨36, by tickq_run⟩
      · exact ⟨71, by tickq_run⟩
      · exact ⟨77, by tickq_run⟩
  · have c0' : ¬ t = 99#8 := by bv_omega
    rcases paths with h0 | ⟨h0, hp⟩ | ⟨h0, hp, hr⟩
    · exact ⟨27, by tickq_run⟩
    · exact ⟨62, by tickq_run⟩
    · exact ⟨68, by tickq_run⟩

/-- The tick handler, when it interrupted a program with no hook set
(`K_HOOK+1` = 0). The machine is at `0x0008` just after interrupt entry
from user mode: kernel mode on the kernel stack, SEL = 0, IMODE = user,
the program's PC on the kernel stack and its stack as the other stack.
Then the handler's `RTI` returns to the program in user mode: PC, A, B,
SEL, PAGE and BANK as they were, its stack and stack pointer back, the
kernel stack popped, and the rest as `tick` says. -/
theorem tick_user (m : Machine σ) (tr : TickRam bus)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = vectorAddr)
    (hsel : m.sel = false) (himode : m.imode = true)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8188)
    (hhook : tr.val m.dev 0xFF 0xFE = 0) :
    ∃ n, let m' := run bus n m
      m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧ m'.state = .fetch ∧
      m'.mode = true ∧ m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.ssel ∧ m'.page = m.spage ∧
      m'.bank = m.bank ∧ m'.sp = m.osp ∧ m'.stack = m.ostack ∧ m'.osp = m.sp - 2 ∧
      (∀ i, i < m.sp - 2 → m'.ostack.read i = m.stack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧
      m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) := by
  obtain ⟨n, h⟩ := tick_return_q bus m tr (fun _ => True) (fun d _ => hirq d) trivial
    (fun _ => rfl) (fun _ _ _ => rfl) hk hs hpc hsel himode hvec hcode hsp hroom (Or.inl hhook)
  refine ⟨n, ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, -⟩ := h
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25⟩

/-- Interrupt entry from user mode, in state FETCH with room on the kernel
stack, is what `tick_user` assumes: at `0x0008` in kernel mode on the
kernel stack, with the program's PC pushed there, SEL = 0, IMODE = user,
SEL and PAGE in SSEL and SPAGE, and the program's stack as the other
stack. -/
theorem enter_user (m : Machine σ) (hu : m.mode = true) (hs : m.state = .fetch)
    (hroom : m.osp.toNat ≤ 8189) :
    let m1 := finish bus (m.enterInterrupt bus)
    m1.mode = false ∧ m1.state = .fetch ∧ m1.pc = vectorAddr ∧ m1.sel = false ∧
      m1.imode = true ∧ m1.ssel = m.sel ∧ m1.spage = m.page ∧ m1.sp = m.osp + 2 ∧
      m1.stack = (m.ostack.write m.osp ((m.pc >>> 8).setWidth 8)).write (m.osp + 1)
        (m.pc.setWidth 8) ∧
      m1.osp = m.sp ∧ m1.ostack = m.stack ∧
      m1.a = m.a ∧ m1.b = m.b ∧ m1.bank = m.bank ∧ m1.code = m.code ∧
      m1.epc = m.epc ∧ m1.smode = m.smode ∧ m1.cause = m.cause ∧ m1.faddr = m.faddr ∧
      m1.fault = m.fault ∧ m1.wait = m.wait ∧
      m1.spw = m.spw ∧ m1.write = m.write ∧ m1.dev = bus.cycle (bus.irqAcknowledge m.dev) := by
  have h1 : ¬ 8189#13 < m.osp := by bv_omega
  simp [enterInterrupt, hu, hs, h1, switchMode, vectorAddr]

-- `tick_user` again, with its states given by `enter_user`.
set_option maxHeartbeats 1000000 in
/-- **The tick is invisible to a program without a hook.** `m` is a
program in user mode, in state FETCH, with room on the kernel stack.
Interrupt entry (`cycle_interrupt`) gives `finish bus (m.enterInterrupt
bus)`; with no further interrupt requested (`hirq`) and no hook set, the
handler returns to `m.pc` in user mode with these as they were in `m`
(not LAT, IR, IMODE, SSEL or SPAGE): A, B, SEL, PAGE, BANK, the program's stack and its pointer, the kernel
stack pointer and every cell below it, EPC, SMODE, CAUSE, FADDR, the code,
the fault state, WAIT, SPW and WRITE. RAM is as it was in `m` apart from
the tick's cells: the counters advance by one hundredth. -/
theorem tick_from_user (m : Machine σ) (tr : TickRam bus)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hu : m.mode = true) (hs : m.state = .fetch)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hroom : m.osp.toNat ≤ 8186) (hhook : tr.val m.dev 0xFF 0xFE = 0) :
    ∃ n, let m' := run bus n (finish bus (m.enterInterrupt bus))
      m'.pc = m.pc ∧ m'.state = .fetch ∧ m'.mode = true ∧
      m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.sel ∧ m'.page = m.page ∧ m'.bank = m.bank ∧
      m'.sp = m.sp ∧ m'.stack = m.stack ∧ m'.osp = m.osp ∧
      (∀ i, i < m.osp → m'.ostack.read i = m.ostack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧
      m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) := by
  obtain ⟨k1, s1, pc1, sel1, im1, ssel1, spage1, sp1, st1, osp1, ostack1, a1, b1, bank1, code1,
    epc1, smode1, cause1, faddr1, fault1, wait1, spw1, write1, dev1⟩ :=
    enter_user bus m hu hs (by omega)
  generalize finish bus (m.enterInterrupt bus) = m1 at *
  have d0 : m.osp + 1 ≠ m.osp := by bv_omega
  have e2 : m.osp + 2 - 2 = m.osp := by bv_omega
  have e1 : m.osp + 2 - 1 = m.osp + 1 := by bv_omega
  have hv : ∀ d bank a, tr.val (bus.cycle (bus.irqAcknowledge d)) bank a = tr.val d bank a := by
    intro d bank a; rw [tr.cycle, tr.irqAcknowledge]
  obtain ⟨n, h⟩ := tick_user bus m1 tr hirq k1 s1 pc1 sel1 im1 (code1 ▸ hvec) (code1 ▸ hcode)
    (by rw [sp1]; bv_omega) (by rw [sp1]; bv_omega) (by rw [dev1, hv]; exact hhook)
  refine ⟨n, ?_⟩
  simp only [st1, sp1, e1, e2, Mem.read_write_self, Mem.read_write_ne _ _ d0, word_halves,
    a1, b1, ssel1, spage1, bank1, epc1, smode1, cause1, faddr1, code1, osp1, ostack1, fault1,
    wait1, spw1, write1, dev1, hv, TickRam.secs] at h ⊢
  obtain ⟨hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', hstack', hosp', hostk',
    hepc', hsmode', hcause', hfaddr', hcode', hfault', hwait', hspw', hwrite', ht', hsecs',
    hbk', hcl'⟩ := h
  refine ⟨hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', hstack', hosp', ?_, hepc',
    hsmode', hcause', hfaddr', hcode', hfault', hwait', hspw', hwrite', ht', hsecs', hbk', hcl'⟩
  intro i hi
  rw [hostk' i hi]
  have n0 : m.osp ≠ i := by bv_omega
  have n1 : m.osp + 1 ≠ i := by bv_omega
  rw [Mem.read_write_ne _ _ n1, Mem.read_write_ne _ _ n0]

/-! ## The hook -/

/-- Writing a cell with the value it holds changes nothing. -/
@[simp] theorem Mem.read_write_read {w : Nat} (mm : Mem w) (a b : BitVec w) :
    (mm.write a (mm.read a)).read b = mm.read b := by
  by_cases h : a = b
  · subst h; simp
  · simp [Mem.read_write_ne _ _ h]

/-- The steps of the hook path. -/
macro "hook_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq, exec_sel, exec_ldx, exec_ldy,
    exec_psh, exec_pop, exec_gto, exec_gbk, exec_sbk, exec_inc, exec_lda, exec_skz, exec_rea,
    exec_wri, exec_ldr, exec_pek, exec_rti, exec_equ, exec_ltu, exec_jz, exec_jnz, exec_clr,
    exec_gsr, Ustart.exec_ssr, exec_rte, getSys, setSys, Ustart.setWidth_append16,
    ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, *] <;>
    (repeat' apply And.intro) <;> intros <;> simp_all <;> bv_omega)

-- The longest path (a carry into K_SECS+3) runs 95 instructions.
set_option maxHeartbeats 16000000 in
/-- The tick handler entering a program's hook. The machine is at `0x0008`
just after interrupt entry from user mode (as in `tick_user`), a hook is
set (`K_HOOK+1` ≠ 0), the interrupted PC is in the application area, and
the program's stack has room for the gate. Then the handler's `RTE` enters
the hook in user mode at `K_HOOK+1 ‖ K_HOOK`, with SEL 0 and BANK 0 and
EPC there, the gate `0x0008` pushed on the program's stack (`0x00` then
`0x08`, so the hook's `RET` returns to `0x0008`), and the kernel stack as
it was at `0x0008`: the program's PC on top. `tk_a`, `tk_b`, `tk_bank` and
`tk_pcl` hold A, B, BANK and the PC's low byte, `tk_busy` is 1, and the
counters advance as in `tick`. `Q` and `R` are as in `tick_return_q`. -/
theorem tick_hook_q (m : Machine σ) (tr : TickRam bus)
    (Q : σ → Prop) (hirq : ∀ d, Q d → bus.irqRequested d = false) (hQ : Q m.dev)
    (hQc : ∀ d, Q (bus.cycle d) = Q d) (hQw : ∀ d a v, Q (bus.ramWrite d 0xFF a v) = Q d)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = vectorAddr)
    (hsel : m.sel = false) (himode : m.imode = true)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8188) (hroomU : m.osp.toNat < 0x1F00)
    (hhook : tr.val m.dev 0xFF 0xFE ≠ 0) (hprog : 0x60 ≤ m.stack.read (m.sp - 2)) :
    ∃ n, let m' := run bus n m
      m'.pc = tr.val m.dev 0xFF 0xFE ++ tr.val m.dev 0xFF 0xFD ∧ m'.state = .fetch ∧
      m'.mode = true ∧ m'.sel = false ∧ m'.bank = 0 ∧ m'.page = m.page ∧
      m'.epc = tr.val m.dev 0xFF 0xFE ++ tr.val m.dev 0xFF 0xFD ∧ m'.smode = true ∧
      m'.imode = true ∧ m'.ssel = m.ssel ∧ m'.spage = m.spage ∧
      m'.sp = m.osp + 2 ∧ m'.stack.read m.osp = 0x00 ∧ m'.stack.read (m.osp + 1) = 0x08 ∧
      (∀ i, i < m.osp → m'.stack.read i = m.ostack.read i) ∧
      m'.osp = m.sp ∧ (∀ i, i < m.sp → m'.ostack.read i = m.stack.read i) ∧
      m'.cause = m.cause ∧ m'.faddr = m.faddr ∧ m'.code = m.code ∧ m'.fault = m.fault ∧
      m'.wait = m.wait ∧ m'.spw = m.spw ∧ m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xC0 = m.a ∧ tr.val m'.dev 0xFF 0xC1 = m.b ∧
      tr.val m'.dev 0xFF 0xC2 = m.bank ∧ tr.val m'.dev 0xFF 0xC3 = m.stack.read (m.sp - 1) ∧
      tr.val m'.dev 0xFF 0xFF = 1 ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) ∧
      (∀ R : σ → Prop, (∀ d, R (bus.cycle d) = R d) →
        (∀ d a v, 0x80 ≤ a → R (bus.ramWrite d 0xFF a v) = R d) → R m.dev → R m'.dev) := by
  have r : ∀ d a, 128#8 ≤ a → bus.ramRead d 255#8 a = (tr.val d 255#8 a, d) := tr.read
  have ws : ∀ d a v, 128#8 ≤ a → tr.val (bus.ramWrite d 255#8 a v) 255#8 a = v := tr.write_same
  have wo : ∀ d a v a', 128#8 ≤ a → a' ≠ a →
      tr.val (bus.ramWrite d 255#8 a v) 255#8 a' = tr.val d 255#8 a' := tr.write_other
  have wb : ∀ d a v bank a', 128#8 ≤ a → bank ≠ 255#8 →
      tr.val (bus.ramWrite d 255#8 a v) bank a' = tr.val d bank a' := tr.write_bank
  have hQw' : ∀ d a v, Q (bus.ramWrite d 255#8 a v) = Q d := hQw
  have hcy := tr.cycle
  have hrt := tr.irqReturn
  simp only [CodeAt, vectorCode, irqCode, vectorAddr, irqAddr] at hvec hcode hpc
  simp at hvec hcode hpc
  have s1 : m.sp ≠ 8191 := by bv_omega
  have s2 : m.sp + 1 ≠ 8191 := by bv_omega
  have s3 : m.sp + 2 ≠ 8191 := by bv_omega
  have s4 : m.sp + 3 ≠ 0 := by bv_omega
  have s5 : m.sp + 2 ≠ 0 := by bv_omega
  have s6 : m.sp + 1 ≠ 0 := by bv_omega
  have s7 : m.sp ≠ 0 := by bv_omega
  have s8 : m.sp - 1 ≠ 0 := by bv_omega
  have s9 : m.sp - 1 ≠ 8191 := by bv_omega
  have e1 : m.sp + 3 - 1 = m.sp + 2 := by bv_omega
  have e2 : m.sp + 2 - 1 = m.sp + 1 := by bv_omega
  have e3 : m.sp + 1 - 1 = m.sp := by bv_omega
  have e4 : m.sp - 1 + 1 = m.sp := by bv_omega
  have e5 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  have d1 : m.sp ≠ m.sp - 1 := by bv_omega
  have d2 : m.sp ≠ m.sp - 2 := by bv_omega
  have d3 : m.sp + 1 ≠ m.sp - 1 := by bv_omega
  have d4 : m.sp + 1 ≠ m.sp - 2 := by bv_omega
  have d5 : m.sp + 2 ≠ m.sp - 1 := by bv_omega
  have d6 : m.sp + 2 ≠ m.sp - 2 := by bv_omega
  have d7 : m.sp - 1 ≠ m.sp - 2 := by bv_omega
  have l2 : ¬ m.sp < 2 := by bv_omega
  have f2 : m.sp + 1 + 1 = m.sp + 2 := by bv_omega
  have f3 : m.sp + 2 + 1 = m.sp + 3 := by bv_omega
  have kst : ∀ (v1 v2 v3 : Byte) (i : BitVec 13), i < m.sp →
      ((((m.stack.write m.sp v1).write (m.sp + 1) v2).write (m.sp + 2) v3).write (m.sp - 1)
        (m.stack.read (m.sp - 1))).read i = m.stack.read i := by
    intro v1 v2 v3 i hi
    by_cases e : m.sp - 1 = i
    · subst e; simp
    · rw [Mem.read_write_ne _ _ e, Mem.read_write_ne _ _ (by bv_omega),
        Mem.read_write_ne _ _ (by bv_omega), Mem.read_write_ne _ _ (by bv_omega)]
  have u1 : m.osp ≠ 8191 := by bv_omega
  have u2 : m.osp + 1 ≠ 8191 := by bv_omega
  have u3 : m.osp + 1 ≠ m.osp := by bv_omega
  have u4 : m.osp + 1 + 1 = m.osp + 2 := by bv_omega
  have uroom : (m.osp >>> 8).setWidth 8 < 31#8 := by bv_omega
  have iu : ∀ i, i < m.osp → m.osp ≠ i ∧ m.osp + 1 ≠ i := by intros; constructor <;> bv_omega
  have ik : ∀ i, i < m.sp → m.sp ≠ i ∧ m.sp + 1 ≠ i ∧ m.sp + 2 ≠ i ∧ (m.sp - 1 = i ∨ m.sp - 1 ≠ i) := by
    intros; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  simp only [ne_eq] at s1 s2 s3 s4 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 d7 u1 u2 u3
  simp at s1 s2 s3 s4 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 d7 e1 e2 e3 e4 e5 l2 f2 f3 u1 u2 u3 u4
  have l2' : ¬ m.sp < 2#13 := by bv_omega
  have hprog' : ¬ m.stack.read (m.sp - 2#13) < 96#8 := by bv_omega
  clear hsp hroom hroomU hprog
  simp only [TickRam.secs, tickCells]
  generalize ht : tr.val m.dev 255#8 248#8 = t
  generalize hs0 : tr.val m.dev 255#8 249#8 = u0
  generalize hs1 : tr.val m.dev 255#8 250#8 = u1
  generalize hs2 : tr.val m.dev 255#8 251#8 = u2
  generalize hs3 : tr.val m.dev 255#8 252#8 = u3
  generalize hh : tr.val m.dev 255#8 254#8 = hook at hhook
  have h0 : ¬ hook = 0#8 := hhook
  by_cases c0 : t + 1#8 = 100#8
  · have c0' : t = 99#8 := by bv_omega
    by_cases c1 : u0 + 1#8 = 0#8
    · by_cases c2 : u1 + 1#8 = 0#8
      · by_cases c3 : u2 + 1#8 = 0#8
        · exact ⟨95, by q_run⟩
        · exact ⟨91, by q_run⟩
      · exact ⟨85, by q_run⟩
    · exact ⟨79, by q_run⟩
  · have c0' : ¬ t = 99#8 := by bv_omega
    exact ⟨70, by q_run⟩

/-- The tick handler entering a program's hook. The machine is at `0x0008`
just after interrupt entry from user mode (as in `tick_user`), a hook is
set (`K_HOOK+1` ≠ 0), the interrupted PC is in the application area, and
the program's stack has room for the gate. Then the handler's `RTE` enters
the hook in user mode at `K_HOOK+1 ‖ K_HOOK`, with SEL 0 and BANK 0 and
EPC there, the gate `0x0008` pushed on the program's stack (`0x00` then
`0x08`, so the hook's `RET` returns to `0x0008`), and the kernel stack as
it was at `0x0008`: the program's PC on top. `tk_a`, `tk_b`, `tk_bank` and
`tk_pcl` hold A, B, BANK and the PC's low byte, `tk_busy` is 1, and the
counters advance as in `tick`. -/
theorem tick_hook (m : Machine σ) (tr : TickRam bus)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = vectorAddr)
    (hsel : m.sel = false) (himode : m.imode = true)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8188) (hroomU : m.osp.toNat < 0x1F00)
    (hhook : tr.val m.dev 0xFF 0xFE ≠ 0) (hprog : 0x60 ≤ m.stack.read (m.sp - 2)) :
    ∃ n, let m' := run bus n m
      m'.pc = tr.val m.dev 0xFF 0xFE ++ tr.val m.dev 0xFF 0xFD ∧ m'.state = .fetch ∧
      m'.mode = true ∧ m'.sel = false ∧ m'.bank = 0 ∧ m'.page = m.page ∧
      m'.epc = tr.val m.dev 0xFF 0xFE ++ tr.val m.dev 0xFF 0xFD ∧ m'.smode = true ∧
      m'.imode = true ∧ m'.ssel = m.ssel ∧ m'.spage = m.spage ∧
      m'.sp = m.osp + 2 ∧ m'.stack.read m.osp = 0x00 ∧ m'.stack.read (m.osp + 1) = 0x08 ∧
      (∀ i, i < m.osp → m'.stack.read i = m.ostack.read i) ∧
      m'.osp = m.sp ∧ (∀ i, i < m.sp → m'.ostack.read i = m.stack.read i) ∧
      m'.cause = m.cause ∧ m'.faddr = m.faddr ∧ m'.code = m.code ∧ m'.fault = m.fault ∧
      m'.wait = m.wait ∧ m'.spw = m.spw ∧ m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xC0 = m.a ∧ tr.val m'.dev 0xFF 0xC1 = m.b ∧
      tr.val m'.dev 0xFF 0xC2 = m.bank ∧ tr.val m'.dev 0xFF 0xC3 = m.stack.read (m.sp - 1) ∧
      tr.val m'.dev 0xFF 0xFF = 1 ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) := by
  obtain ⟨n, h⟩ := tick_hook_q bus m tr (fun _ => True) (fun d _ => hirq d) trivial
    (fun _ => rfl) (fun _ _ _ => rfl) hk hs hpc hsel himode hvec hcode hsp hroom hroomU hhook hprog
  refine ⟨n, ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, -⟩ := h
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33⟩

end Machine
