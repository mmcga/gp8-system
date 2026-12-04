import Gp8.Devices

/-!
# Theorems about the CPU

The CPU theorems hold for every bus. The last section is about the
reference devices. Every proof is checked by the Lean kernel and uses only
the standard axioms.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-! ## The ALU matches the spec's bit-field notation (spec §6.2) -/

theorem dbl_spec : ∀ x : Byte, x <<< 1 = x.extractLsb' 0 7 ++ 0#1 := by decide +kernel
theorem shr_spec : ∀ x : Byte, x >>> 1 = 0#1 ++ x.extractLsb' 1 7 := by decide +kernel
theorem rol_spec : ∀ x : Byte, x.rotateLeft 1 = x.extractLsb' 0 7 ++ x.extractLsb' 7 1 := by
  decide +kernel
theorem ror_spec : ∀ x : Byte, x.rotateRight 1 = x.extractLsb' 0 1 ++ x.extractLsb' 1 7 := by
  decide +kernel
theorem swn_spec : ∀ x : Byte, x.rotateLeft 4 = x.extractLsb' 0 4 ++ x.extractLsb' 4 4 := by
  decide +kernel

/-! ## Simplification lemmas -/

section lemmas
variable (m : Machine σ) (v : Byte)

@[simp] theorem setX_state : (m.setX v).state = m.state := by unfold setX; split <;> rfl
@[simp] theorem setX_pc : (m.setX v).pc = m.pc := by unfold setX; split <;> rfl
@[simp] theorem setX_sp : (m.setX v).sp = m.sp := by unfold setX; split <;> rfl
@[simp] theorem setX_sel : (m.setX v).sel = m.sel := by unfold setX; split <;> rfl
@[simp] theorem setX_code : (m.setX v).code = m.code := by unfold setX; split <;> rfl
@[simp] theorem setX_stack : (m.setX v).stack = m.stack := by unfold setX; split <;> rfl
@[simp] theorem setX_dev : (m.setX v).dev = m.dev := by unfold setX; split <;> rfl
@[simp] theorem setX_x : (m.setX v).x = v := by unfold setX x; split <;> simp_all
@[simp] theorem setY_state : (m.setY v).state = m.state := by unfold setY; split <;> rfl
@[simp] theorem setY_pc : (m.setY v).pc = m.pc := by unfold setY; split <;> rfl

end lemmas

/-! ## One instruction at a time -/

section finish
variable (m : Machine σ)
@[simp] theorem finish_a : (finish bus m).a = m.a := by simp only [finish]; split <;> rfl
@[simp] theorem finish_b : (finish bus m).b = m.b := by simp only [finish]; split <;> rfl
@[simp] theorem finish_sel : (finish bus m).sel = m.sel := by simp only [finish]; split <;> rfl
@[simp] theorem finish_pc : (finish bus m).pc = m.pc := by simp only [finish]; split <;> rfl
@[simp] theorem finish_ir : (finish bus m).ir = m.ir := by simp only [finish]; split <;> rfl
@[simp] theorem finish_sp : (finish bus m).sp = m.sp := by simp only [finish]; split <;> rfl
@[simp] theorem finish_lat : (finish bus m).lat = m.lat := by simp only [finish]; split <;> rfl
@[simp] theorem finish_state : (finish bus m).state = m.state := by simp only [finish]; split <;> rfl
@[simp] theorem finish_code : (finish bus m).code = m.code := by simp only [finish]; split <;> rfl
@[simp] theorem finish_stack : (finish bus m).stack = m.stack := by simp only [finish]; split <;> rfl
@[simp] theorem finish_x : (finish bus m).x = m.x := by simp only [finish, x]; split <;> rfl
@[simp] theorem finish_mode : (finish bus m).mode = m.mode := by simp only [finish]; split <;> rfl
@[simp] theorem finish_osp : (finish bus m).osp = m.osp := by simp only [finish]; split <;> rfl
@[simp] theorem finish_ostack : (finish bus m).ostack = m.ostack := by
  simp only [finish]; split <;> rfl
end finish

/-- A cycle in state FETCH with no interrupt due executes the instruction
at PC, in kernel mode. -/
theorem cycle_fetch (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (hi : m.interruptDue bus = false) :
    m.cycle bus = finish bus (execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }) := by
  simp [cycle, stopped, hs, hi, hk]

/-! ## A stopped machine takes no cycle (spec §5) -/

/-- HLT and faults stop the machine; only RUN/STEP or reset change it. -/
theorem cycle_stopped (m : Machine σ) (h : m.stopped = true) : m.cycle bus = m := by
  simp [cycle, h]

/-! ## A fault leaves PC on the faulting instruction (spec §7) -/

/-- In kernel mode, executing an instruction fetched in state FETCH either
faults with PC stepped back by one, or does not fault at all. -/
theorem execute_fault_pc (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (h : (execute bus m).state = .faulted) : (execute bus m).pc = m.pc - 1 := by
  unfold execute at *
  split at *
  · simp [raise, raiseAt, hk]
  · rename_i op _
    cases op <;>
      simp_all [raise, raiseAt, stall, withOperand, ramLoad, jumpBy, ramRead, flashWrite,
        getSys, setSys, switchMode] <;>
      (repeat' split at *) <;> simp_all

/-- The theorem of spec §7: when an instruction faults, PC holds the address
of the faulting instruction. -/
theorem fault_pc (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (hi : m.interruptDue bus = false)
    (hf : (m.cycle bus).state = .faulted) : (m.cycle bus).pc = m.pc := by
  rw [cycle_fetch bus m hk hs hi] at hf ⊢
  rw [finish_state] at hf
  rw [finish_pc, execute_fault_pc bus { m with ir := m.code.read m.pc, pc := m.pc + 1 } hk hs hf]
  show m.pc + 1 - 1 = m.pc
  bv_omega

/-! ## Subroutine return: PLL, PPC (spec §6.3, §8) -/

/-- No interrupt is taken directly after `PLL`, so `PLL`, `PPC` always run
back to back (spec §8). -/
theorem no_interrupt_after_pll (m : Machine σ) (h : m.ir = Op.pll.byte) :
    m.interruptDue bus = false := by
  simp [interruptDue, h]

/-- `PLL`, `PPC` (the `RET` macro) returns to the address a call pushed,
high byte below low byte, and leaves A, B and SEL alone. No assumption about
interrupts is needed for the second instruction. -/
theorem ret (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (hi : m.interruptDue bus = false)
    (h1 : m.code.read m.pc = Op.pll.byte) (h2 : m.code.read (m.pc + 1) = Op.ppc.byte)
    (hsp : 2 ≤ m.sp.toNat) :
    let m' := (m.cycle bus).cycle bus
    m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧ m'.sp = m.sp - 2 ∧
    m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.sel ∧ m'.state = .fetch := by
  have hz : m.sp ≠ 0#13 := by intro h; simp [h] at hsp
  have hz1 : m.sp - 1#13 ≠ 0#13 := by bv_omega
  have h11 : m.sp - 1#13 - 1#13 = m.sp - 2#13 := by bv_omega
  have h2' : m.code.read (m.pc + 1#16) = Op.ppc.byte := h2
  have hpll : decode Op.pll.byte = some .pll := decode_byte _
  have hppc : decode Op.ppc.byte = some .ppc := decode_byte _
  rw [cycle_fetch bus m hk hs hi]
  generalize hm1 : finish bus (execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }) = m1
  have e1 : m1.state = .fetch ∧ m1.ir = Op.pll.byte ∧ m1.pc = m.pc + 1 ∧ m1.sp = m.sp - 1 ∧
      m1.lat = m.stack.read (m.sp - 1) ∧ m1.a = m.a ∧ m1.b = m.b ∧ m1.sel = m.sel ∧
      m1.code = m.code ∧ m1.stack = m.stack ∧ m1.mode = false := by
    subst hm1; simp [execute, h1, hpll, hz, hs, hk]
  obtain ⟨s1, ir1, pc1, sp1, lat1, a1, b1, sel1, code1, stack1, k1⟩ := e1
  rw [cycle_fetch bus m1 k1 s1 (no_interrupt_after_pll bus m1 ir1)]
  simp [execute, code1, pc1, h2', hppc, sp1, hz1, h11, lat1, a1, b1, sel1, s1, stack1]

/-! ## Subroutine call: CAL (spec §6.3) -/

/-- The return address `CAL` pushes, high byte then low byte, is the
address read back whole. -/
theorem word_halves (w : Word) : (w >>> 8).setWidth 8 ++ w.setWidth 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  split
  · simp_all
  · simp_all
    congr 1
    omega

/-- `CAL` pushes the address after it, high byte first, jumps to `X ‖ Y`,
and leaves A, B, SEL and the code alone. -/
theorem cal (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (hi : m.interruptDue bus = false) (h1 : m.code.read m.pc = Op.cal.byte)
    (hsp : m.sp.toNat ≤ 8189) :
    let m' := m.cycle bus
    m'.pc = m.x ++ m.y ∧ m'.sp = m.sp + 2 ∧
    m'.stack.read m.sp = ((m.pc + 1) >>> 8).setWidth 8 ∧
    m'.stack.read (m.sp + 1) = (m.pc + 1).setWidth 8 ∧
    m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.sel ∧ m'.state = .fetch ∧
    m'.mode = false ∧ m'.code = m.code := by
  have hcal : decode Op.cal.byte = some .cal := decode_byte _
  have hle : ¬ (8189#13 < m.sp) := by bv_omega
  rw [cycle_fetch bus m hk hs hi]
  simp [execute, h1, hcal, hle, hs, hk, x, y]

/-- `CAL` and then `RET` (`PLL`, `PPC`) at its target return to the
instruction after the `CAL`, with SP, A, B and SEL as they were. -/
theorem cal_ret (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (hi : m.interruptDue bus = false) (hi' : (m.cycle bus).interruptDue bus = false)
    (h1 : m.code.read m.pc = Op.cal.byte) (h2 : m.code.read (m.x ++ m.y) = Op.pll.byte)
    (h3 : m.code.read (m.x ++ m.y + 1) = Op.ppc.byte) (hsp : m.sp.toNat ≤ 8189) :
    let m' := ((m.cycle bus).cycle bus).cycle bus
    m'.pc = m.pc + 1 ∧ m'.sp = m.sp ∧ m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.sel ∧
    m'.state = .fetch := by
  obtain ⟨pc1, sp1, r0, r1, a1, b1, sel1, s1, k1, code1⟩ := cal bus m hk hs hi h1 hsp
  have hsp2 : 2 ≤ (m.cycle bus).sp.toNat := by rw [sp1]; bv_omega
  obtain ⟨pc2, sp2, a2, b2, sel2, s2⟩ :=
    ret bus (m.cycle bus) k1 s1 hi' (by rw [code1, pc1]; exact h2)
      (by rw [code1, pc1]; exact h3) hsp2
  have e2 : m.sp + 2 - 2 = m.sp := by bv_omega
  have e1 : m.sp + 2 - 1 = m.sp + 1 := by bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, s2⟩
  · rw [pc2, sp1, e2, e1, r0, r1, word_halves]
  · rw [sp2, sp1, e2]
  · rw [a2, a1]
  · rw [b2, b1]
  · rw [sel2, sel1]

/-! ## The stack: PSH, POP (spec §6.4) -/

/-- On a bus that requests no interrupts, `PSH` then `POP` restores X and SP. -/
theorem psh_pop (m : Machine σ) (hq : ∀ s, bus.irqRequested s = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (h1 : m.code.read m.pc = Op.psh.byte)
    (h2 : m.code.read (m.pc + 1) = Op.pop.byte) (hsp : m.sp ≠ 8191) :
    let m' := (m.cycle bus).cycle bus
    m'.x = m.x ∧ m'.sp = m.sp ∧ m'.pc = m.pc + 2 ∧ m'.state = .fetch := by
  have h2' : m.code.read (m.pc + 1#16) = Op.pop.byte := h2
  have hpsh : decode Op.psh.byte = some .psh := decode_byte _
  have hpop : decode Op.pop.byte = some .pop := decode_byte _
  have hsp' : m.sp ≠ 8191#13 := hsp
  have hnz : m.sp + 1#13 ≠ 0#13 := by bv_omega
  have hsub : m.sp + 1#13 - 1#13 = m.sp := by bv_omega
  have hpc : m.pc + 1#16 + 1#16 = m.pc + 2#16 := by bv_omega
  have quiet : ∀ m' : Machine σ, m'.interruptDue bus = false := by simp [interruptDue, hq]
  rw [cycle_fetch bus m hk hs (quiet m)]
  generalize hm1 : finish bus (execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }) = m1
  have e1 : m1.state = .fetch ∧ m1.pc = m.pc + 1 ∧ m1.sp = m.sp + 1 ∧ m1.sel = m.sel ∧
      m1.x = m.x ∧ m1.code = m.code ∧ m1.stack = m.stack.write m.sp m.x ∧ m1.mode = false := by
    subst hm1; simp [execute, h1, hpsh, hsp', hs, x, hk]
  obtain ⟨s1, pc1, sp1, sel1, x1, code1, stack1, k1⟩ := e1
  rw [cycle_fetch bus m1 k1 s1 (quiet m1)]
  simp [execute, code1, pc1, h2', hpop, sp1, hnz, hsub, stack1, s1, hpc, k1]
  cases hsel : m.sel <;> simp [x, setX, sel1, hsel]

end Machine

/-! ## Scratch RAM on the reference devices (spec §3.3) -/

namespace Devices

/-- Banks in which scratch RAM is plain memory: the window and the common
area are separate cells. Bank 1 is excluded: its window is the common
area. -/
def PlainBank (bank : Byte) : Prop := (bank < 64 ∧ bank ≠ 1) ∨ 128 ≤ bank

/-- A plain bank is a low bank other than 1, or a high bank. -/
theorem PlainBank.cases {bank : Byte} (hb : PlainBank bank) :
    (bank < 64 ∧ bank ≠ 1 ∧ ¬ 128 ≤ bank) ∨ (¬ bank < 64 ∧ 128 ≤ bank) := by
  revert bank; unfold PlainBank; decide +kernel

/-- In a low bank other than 1, the window is not block 0 (the common area). -/
theorem window_ne_common : ∀ bank : Byte, bank < 64 → bank ≠ 1 → (bank ^^^ 1).setWidth 6 ≠ 0#6 := by
  decide +kernel

/-- Physical addresses are block ‖ offset: they differ if the offsets do… -/
theorem append_ne_low {k : Nat} {p p' : BitVec k} {q q' : BitVec 7} (h : q ≠ q') :
    p ++ q ≠ p' ++ q' := by
  intro e; apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun z => z.getLsbD i) e
  simpa [BitVec.getLsbD_append, hi] using this

/-- …or if the blocks do. -/
theorem append_ne_high {k : Nat} {p p' : BitVec k} {q q' : BitVec 7} (h : p ≠ p') :
    p ++ q ≠ p' ++ q' := by
  intro e; apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun z => z.getLsbD (i + 7)) e
  simpa [BitVec.getLsbD_append, show ¬ (i + 7 < 7) by omega] using this

/-- Reading plain scratch RAM changes no device state. -/
theorem ramRead_pure (d : Devices) (bank a : Byte) (hb : PlainBank bank) :
    (ramRead d bank a).2 = d := by
  rcases hb.cases with ⟨b1, b2, b3⟩ | ⟨b1, b3⟩ <;> by_cases h1 : a < 0x80 <;>
    simp only [ramRead, h1, b1, b3, ↓reduceIte]

/-- A read returns the byte last written to the same address. -/
theorem ramRead_ramWrite_self (d : Devices) (bank a v : Byte) (hb : PlainBank bank) :
    (ramRead (ramWrite d bank a v) bank a).1 = v := by
  rcases hb.cases with ⟨b1, b2, b3⟩ | ⟨b1, b3⟩ <;> by_cases h1 : a < 0x80 <;>
    simp only [ramRead, ramWrite, h1, b1, b3, ↓reduceIte, Mem.read_write_self]

/-- A write leaves every other address alone. -/
theorem ramRead_ramWrite_ne (d : Devices) (bank a a' v : Byte) (hb : PlainBank bank)
    (h : a ≠ a') : (ramRead (ramWrite d bank a v) bank a').1 = (ramRead d bank a').1 := by
  rcases hb.cases with ⟨b1, b2, b3⟩ | ⟨b1, b3⟩ <;> by_cases h1 : a < 0x80 <;>
    by_cases h2 : a' < 0x80 <;>
    simp only [ramRead, ramWrite, h1, h2, b1, b3, ↓reduceIte] <;>
    (rw [Mem.read_write_ne]
     first
     | (apply append_ne_low; bv_omega)
     | exact append_ne_high (window_ne_common bank b1 b2)
     | exact append_ne_high (Ne.symm (window_ne_common bank b1 b2)))

/-- Bank 1 is not plain: its window shows the common area, so writing
`$05` changes `$85`. -/
theorem bank1_aliases (d : Devices) (v : Byte) :
    (ramRead (ramWrite d 1 0x05 v) 1 0x85).1 = v := by
  have : (0x05 : Byte) < 0x80 := by decide
  have : ¬ (0x85 : Byte) < 0x80 := by decide
  have : (1 : Byte) < 64 := by decide
  simp only [ramRead, ramWrite, *, ↓reduceIte]
  exact Mem.read_write_self _ _ _

end Devices
