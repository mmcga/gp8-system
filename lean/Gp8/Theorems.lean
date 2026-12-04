import Gp8.Devices

/-!
# Theorems about the CPU

The CPU theorems hold for every bus. The last section is about the
reference devices.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-! ## The ALU matches the spec's bit-field notation (spec §6.2) -/

theorem dbl_spec (x : Byte) : x <<< 1 = x.extractLsb' 0 7 ++ 0#1 := by bv_decide
theorem shr_spec (x : Byte) : x >>> 1 = 0#1 ++ x.extractLsb' 1 7 := by bv_decide
theorem rol_spec (x : Byte) : x.rotateLeft 1 = x.extractLsb' 0 7 ++ x.extractLsb' 7 1 := by
  bv_decide
theorem ror_spec (x : Byte) : x.rotateRight 1 = x.extractLsb' 0 1 ++ x.extractLsb' 1 7 := by
  bv_decide
theorem swn_spec (x : Byte) : x.rotateLeft 4 = x.extractLsb' 0 4 ++ x.extractLsb' 4 4 := by
  bv_decide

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

/-! ## A stopped machine takes no cycle (spec §5) -/

/-- HLT and faults stop the machine; only RUN/STEP or reset change it. -/
theorem cycle_stopped (m : Machine σ) (h : m.stopped = true) : m.cycle bus = m := by
  simp [cycle, h]

/-! ## A fault leaves PC on the faulting instruction (spec §7) -/

/-- Executing an instruction fetched in state FETCH either faults with PC
stepped back by one, or does not fault at all. -/
theorem execute_fault_pc (m : Machine σ) (hs : m.state = .fetch)
    (h : (execute bus m).state = .faulted) : (execute bus m).pc = m.pc - 1 := by
  unfold execute at *
  split at *
  · simp [raise]
  · rename_i op _
    cases op <;>
      simp_all [raise, stall, operand, jumpBy, ramRead, flashWrite] <;>
      (repeat' split at *) <;> simp_all [raise, stall]

/-- The theorem of spec §7: when an instruction faults, PC holds the address
of the faulting instruction. -/
theorem fault_pc (m : Machine σ) (hs : m.state = .fetch) (hi : m.interruptDue bus = false)
    (hf : (m.cycle bus).state = .faulted) : (m.cycle bus).pc = m.pc := by
  have hstop : m.stopped = false := by simp [stopped, hs]
  simp only [cycle, hstop, hi, hs] at hf ⊢
  simp at hf ⊢
  split at hf <;> simp_all
  · rename_i hx
    have := execute_fault_pc bus { m with ir := m.code.read m.pc, pc := m.pc + 1 } hs hf
    simpa using this

end Machine
