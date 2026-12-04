import Gp8.Ticks

/-!
# The tick interrupting the kernel, on the reference devices

`Tick.lean` proves the handler, when it interrupts the kernel, on a bus that
requests no further interrupt (`tick`, `tick_kernel`). This file states it
the way `TickUser.lean` states the program's case: no interrupt requested
while a property `Q` of the devices holds, `Q` kept by device cycles and by
writes to bank 255 (`tick_q`, `tick_kernel_q`), so that it applies on the
reference devices, where interrupt entry turns the enable off and only the
`RTI` turns it on (`Devices.tick_kernel_dev`).
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

-- The longest path (a hook set, a carry into K_SECS+3) runs 87 instructions.
set_option maxHeartbeats 16000000 in
/-- `tick`, with no interrupt requested only while `Q` holds, and any
property `R` of the devices that their cycles, writes to bank 255's window
and the interrupt return keep, kept. -/
theorem tick_q (m : Machine σ) (tr : TickRam bus)
    (Q : σ → Prop) (hirq : ∀ d, Q d → bus.irqRequested d = false) (hQ : Q m.dev)
    (hQc : ∀ d, Q (bus.cycle d) = Q d) (hQw : ∀ d a v, Q (bus.ramWrite d 0xFF a v) = Q d)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = vectorAddr)
    (hsel : m.sel = false) (himode : m.imode = false)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8188)
    (hret : m.stack.read (m.sp - 2) < 0x60) :
    ∃ n, let m' := run bus n m
      m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧ m'.state = .fetch ∧
      m'.mode = false ∧ m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.ssel ∧ m'.page = m.spage ∧
      m'.bank = m.bank ∧ m'.sp = m.sp - 2 ∧
      (∀ i, i < m.sp - 2 → m'.stack.read i = m.stack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.osp = m.osp ∧ m'.ostack = m.ostack ∧
      m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧ m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (tr.val m.dev 0xFF 0xFE ≠ 0 → tr.val m'.dev 0xFF 0xFF = 0) ∧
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
  have hret' : m.stack.read (m.sp - 2#13) < 96#8 := hret
  clear hsp hroom hret
  simp only [TickRam.secs, tickCells]
  generalize ht : tr.val m.dev 255#8 248#8 = t
  generalize hs0 : tr.val m.dev 255#8 249#8 = u0
  generalize hs1 : tr.val m.dev 255#8 250#8 = u1
  generalize hs2 : tr.val m.dev 255#8 251#8 = u2
  generalize hs3 : tr.val m.dev 255#8 252#8 = u3
  generalize hh : tr.val m.dev 255#8 254#8 = hook
  -- a whole second?  then how far the carry goes;  then the hook
  by_cases c0 : t + 1#8 = 100#8
  · have c0' : t = 99#8 := by bv_omega
    by_cases c1 : u0 + 1#8 = 0#8
    · by_cases c2 : u1 + 1#8 = 0#8
      · by_cases c3 : u2 + 1#8 = 0#8
        · by_cases h0 : hook = 0#8
          · exact ⟨52, by tickq_run⟩
          · exact ⟨87, by tickq_run⟩
        · by_cases h0 : hook = 0#8
          · exact ⟨48, by tickq_run⟩
          · exact ⟨83, by tickq_run⟩
      · by_cases h0 : hook = 0#8
        · exact ⟨42, by tickq_run⟩
        · exact ⟨77, by tickq_run⟩
    · by_cases h0 : hook = 0#8
      · exact ⟨36, by tickq_run⟩
      · exact ⟨71, by tickq_run⟩
  · have c0' : ¬ t = 99#8 := by bv_omega
    by_cases h0 : hook = 0#8
    · exact ⟨27, by tickq_run⟩
    · exact ⟨62, by tickq_run⟩

set_option maxHeartbeats 1000000 in
/-- `tick_kernel`, with no interrupt requested only while `Q` holds, and
any property `R` of the devices kept by their cycles, by writes to bank
255's window, by the interrupt return and by its acknowledgement, kept. -/
theorem tick_kernel_q (m : Machine σ) (tr : TickRam bus)
    (Q : σ → Prop) (hirq : ∀ d, Q d → bus.irqRequested d = false)
    (hQ : Q (bus.cycle (bus.irqAcknowledge m.dev)))
    (hQc : ∀ d, Q (bus.cycle d) = Q d) (hQw : ∀ d a v, Q (bus.ramWrite d 0xFF a v) = Q d)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc < 0x6000)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hroom : m.sp.toNat ≤ 8186) :
    ∃ n, let m' := run bus n (finish bus (m.enterInterrupt bus))
      m'.pc = m.pc ∧ m'.state = .fetch ∧ m'.mode = false ∧
      m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.sel ∧ m'.page = m.page ∧ m'.bank = m.bank ∧
      m'.sp = m.sp ∧ (∀ i, i < m.sp → m'.stack.read i = m.stack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.osp = m.osp ∧ m'.ostack = m.ostack ∧
      m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧ m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) ∧
      (∀ R : σ → Prop, (∀ d, R (bus.cycle d) = R d) →
        (∀ d a v, 0x80 ≤ a → R (bus.ramWrite d 0xFF a v) = R d) →
        (∀ d, R (bus.irqReturn d) = R d) → (∀ d, R (bus.irqAcknowledge d) = R d) →
        R m.dev → R m'.dev) := by
  obtain ⟨k1, s1, pc1, sel1, im1, ssel1, spage1, sp1, st1, a1, b1, bank1, code1, epc1, smode1,
    cause1, faddr1, osp1, ostack1, fault1, wait1, spw1, write1, dev1⟩ :=
    enter_kernel bus m hk hs (by omega)
  generalize finish bus (m.enterInterrupt bus) = m1 at *
  have d0 : m.sp + 1 ≠ m.sp := by bv_omega
  have e2 : m.sp + 2 - 2 = m.sp := by bv_omega
  have e1 : m.sp + 2 - 1 = m.sp + 1 := by bv_omega
  have hret : m1.stack.read (m1.sp - 2) < 0x60 := by
    rw [st1, sp1, e2, Mem.read_write_ne _ _ d0, Mem.read_write_self]
    bv_omega
  have hv : ∀ d bank a, tr.val (bus.cycle (bus.irqAcknowledge d)) bank a = tr.val d bank a := by
    intro d bank a; rw [tr.cycle, tr.irqAcknowledge]
  obtain ⟨n, h⟩ := tick_q bus m1 tr Q hirq (by rw [dev1]; exact hQ) hQc hQw k1 s1 pc1 sel1 im1
    (code1 ▸ hvec) (code1 ▸ hcode)
    (by rw [sp1]; bv_omega) (by rw [sp1]; bv_omega) hret
  refine ⟨n, ?_⟩
  simp only [st1, sp1, e1, e2, Mem.read_write_self, Mem.read_write_ne _ _ d0, word_halves,
    a1, b1, ssel1, spage1, bank1, epc1, smode1, cause1, faddr1, code1, osp1, ostack1, fault1,
    wait1, spw1, write1, dev1, hv, TickRam.secs] at h ⊢
  obtain ⟨hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', hstk', hepc', hsmode',
    hcause', hfaddr', hcode', hosp', hostack', hfault', hwait', hspw', hwrite', ht', hsecs', -,
    hbk', hcl', hR⟩ := h
  refine ⟨hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', ?_, hepc', hsmode',
    hcause', hfaddr', hcode', hosp', hostack', hfault', hwait', hspw', hwrite', ht', hsecs',
    hbk', hcl', fun R hc hw hr ha h0 => hR R hc hw hr (by rw [hc, ha]; exact h0)⟩
  intro i hi
  rw [hstk' i hi]
  have n0 : m.sp ≠ i := by bv_omega
  have n1 : m.sp + 1 ≠ i := by bv_omega
  rw [Mem.read_write_ne _ _ n1, Mem.read_write_ne _ _ n0]

end Machine
