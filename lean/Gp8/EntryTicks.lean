import Gp8.UstartTicks

/-!
# The kernel entry with ticks at any moment

`entry` (`Entry.lean`) is proved with the tick held off. Here the tick may
arrive between any two of the entry's instructions, on the reference
devices as they are: `entry_n` gives the number of steps of each path,
every state of the run without ticks is `Ready` (`entry_ready`), so
`kernel_ticks` applies (`entry_ticks`), and a state related to that run's
end is where the entry goes (`entry_end`).
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- The number of instructions the entry runs for `CAUSE` `c` and `K_CON`
`con`, to `entryTarget c con`. -/
def entryN (c con : Byte) : Nat :=
  if c < 0x80 then 9
  else if c &&& 0x7F = 1 then 19
  else if c &&& 0x7F < 16 then (if c &&& 0x7F < 2 then 29 else 47)
  else if con = 0 then 27
  else if (c &&& 0x7F) - 0x42 < 22 then 57
  else 34

-- The longest path runs 57 instructions through `simp`.
set_option maxHeartbeats 4000000 in
/-- `entry`, with its number of steps (`entryN`). -/
theorem entry_n (m : Machine σ) (cr : CommonRam bus) (c con : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = entryAddr)
    (hcode : CodeAt m.code entryAddr entryCode) (hc : m.cause = c)
    (hcon : cr.val m.dev 0x77 = con) (hroom : m.sp.toNat ≤ 8188) :
    let m' := run bus (entryN c con) m
    m'.pc = entryTarget c con ∧ m'.state = .fetch ∧ m'.mode = false ∧
    m'.sp = entrySp c con m.sp ∧ m'.bank = m.bank ∧ m'.sel = m.sel ∧ m'.epc = m.epc ∧
    m'.smode = m.smode ∧ m'.code = m.code ∧
    cr.val m'.dev 0x7D = (if c < 0x80 then c else c &&& 0x7F) ∧
    (∀ a : Byte, a < 0x80 → a ≠ 0x7D → cr.val m'.dev a = cr.val m.dev a) ∧
    (¬ c < 0x80 → c &&& 0x7F ≠ 1 → IsCall (c &&& 0x7F) con →
      m'.stack.read m.sp = 0x00 ∧ m'.stack.read (m.sp + 1) = 0xD3) := by
  -- (in the form simp leaves the code's bytes in: 125#8 is K_T0, 119#8 K_CON)
  have r7D : ∀ d b, bus.ramRead d b 125#8 = (cr.val d 125#8, d) :=
    fun d b => cr.read d b _ (by decide)
  have r77 : ∀ d b, bus.ramRead d b 119#8 = (cr.val d 119#8, d) :=
    fun d b => cr.read d b _ (by decide)
  have w7D : ∀ d b v, cr.val (bus.ramWrite d b 125#8 v) 125#8 = v :=
    fun d b v => cr.write_same d b _ v (by decide)
  have wo : ∀ d b v a, a < 128#8 → a ≠ 125#8 → cr.val (bus.ramWrite d b 125#8 v) a = cr.val d a :=
    fun d b v a ha hne => cr.write_other d b _ a v (by decide) ha hne
  have w77 : ∀ d b v, cr.val (bus.ramWrite d b 125#8 v) 119#8 = cr.val d 119#8 :=
    fun d b v => wo d b v _ (by decide) (by decide)
  have hcon' : cr.val m.dev 119#8 = con := hcon
  have hcy := cr.cycle
  simp only [CodeAt, entryCode, entryAddr] at hcode hpc
  simp at hcode hpc
  have s1 : m.sp ≠ 8191 := by bv_omega
  have s2 : m.sp + 1 ≠ 8191 := by bv_omega
  have s3 : m.sp + 1 + 1 ≠ 8191 := by bv_omega
  have s4 : m.sp + 1 ≠ 0 := by bv_omega
  have s5 : m.sp + 1 + 1 + 1 ≠ 0 := by bv_omega
  have e1 : m.sp + 1 - 1 = m.sp := by bv_omega
  have e2 : m.sp + 1 + 1 + 1 - 1 = m.sp + 1 + 1 := by bv_omega
  have e3 : m.sp + 1 + 1 = m.sp + 2 := by bv_omega
  have d1 : m.sp + 1 ≠ m.sp := by bv_omega
  have d2 : m.sp + 1 + 1 ≠ m.sp := by bv_omega
  have d3 : m.sp + 1 + 1 ≠ m.sp + 1 := by bv_omega
  have s6 : m.sp + 2 ≠ 8191 := by bv_omega
  have s7 : m.sp + 2 + 1 ≠ 0 := by bv_omega
  have e4 : m.sp + 2 + 1 - 1 = m.sp + 2 := by bv_omega
  have d4 : m.sp + 2 ≠ m.sp := by bv_omega
  have d5 : m.sp + 2 ≠ m.sp + 1 := by bv_omega
  simp only [ne_eq] at s1 s2 s3 s4 s5 s6 s7 d1 d2 d3 d4 d5
  simp at s1 s2 s3 s4 s5 s6 s7 d1 d2 d3 d4 d5 e1 e2 e3 e4
  clear hroom
  by_cases hf : c < 128#8
  · rw [show entryN c con = 9 by simp [entryN, *]]
    cases hsel : m.sel <;> entry_run
  by_cases h1 : c &&& 127#8 = 1#8
  · rw [show entryN c con = 19 by simp [entryN, *]]
    cases hsel : m.sel <;> entry_run
  generalize hn : c &&& 127#8 = n at h1
  by_cases h16 : n < 16#8
  · have g16 : ¬ 16#8 ≤ n := by bv_omega
    by_cases h2 : n < 2#8
    · have g2 : ¬ 2#8 ≤ n := by bv_omega
      rw [show entryN c con = 29 by simp [entryN, *]]
      cases hsel : m.sel <;> entry_run
    · have g2 : 2#8 ≤ n := by bv_omega
      rw [show entryN c con = 47 by simp [entryN, *]]
      cases hsel : m.sel <;> entry_run
  have g16 : 16#8 ≤ n := by bv_omega
  have g2 : 2#8 ≤ n := by bv_omega
  have g2' : ¬ n < 2#8 := by bv_omega
  by_cases hc0 : con = 0#8
  · rw [show entryN c con = 27 by simp [entryN, *]]
    cases hsel : m.sel <;> entry_run
  by_cases hr : n - 66#8 < 22#8
  · rw [show entryN c con = 57 by simp [entryN, *]]
    cases hsel : m.sel <;> entry_run
  · have gr : 22#8 ≤ n - 66#8 := by bv_omega
    rw [show entryN c con = 34 by simp [entryN, *]]
    cases hsel : m.sel <;> entry_run

end Machine

namespace Devices

open Machine

set_option maxHeartbeats 64000000 in
/-- Every state of the entry's run without ticks, before it reaches
`entryTarget`, is `Ready`: in kernel mode, about to fetch one of the
entry's instructions, with room on the stack for a tick (the entry pushes
at most three bytes) and a pure next instruction. -/
theorem entry_ready (m : Machine Devices) (c con : Byte)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = entryAddr)
    (hcode : CodeAt m.code entryAddr entryCode) (hc : m.cause = c)
    (hcon : quietCommon.val m.dev 0x77 = con)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hirq : CodeAt m.code irqAddr irqCode)
    (hroom : m.sp.toNat ≤ 8183) :
    ∀ i < entryN c con, Ready (run quiet i m) := by
  -- (in the form simp leaves the code's bytes in: 125#8 is K_T0, 119#8 K_CON)
  have r7D : ∀ d b, quiet.ramRead d b 125#8 = (quietCommon.val d 125#8, d) :=
    fun d b => quietCommon.read d b _ (by decide)
  have r77 : ∀ d b, quiet.ramRead d b 119#8 = (quietCommon.val d 119#8, d) :=
    fun d b => quietCommon.read d b _ (by decide)
  have w7D : ∀ d b v, quietCommon.val (quiet.ramWrite d b 125#8 v) 125#8 = v :=
    fun d b v => quietCommon.write_same d b _ v (by decide)
  have wo : ∀ d b v a, a < 128#8 → a ≠ 125#8 → quietCommon.val (quiet.ramWrite d b 125#8 v) a = quietCommon.val d a :=
    fun d b v a ha hne => quietCommon.write_other d b _ a v (by decide) ha hne
  have w77 : ∀ d b v, quietCommon.val (quiet.ramWrite d b 125#8 v) 119#8 = quietCommon.val d 119#8 :=
    fun d b v => wo d b v _ (by decide) (by decide)
  have hcon' : quietCommon.val m.dev 119#8 = con := hcon
  have hcy := quietCommon.cycle
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  simp only [CodeAt, entryCode, entryAddr] at hcode hpc
  simp at hcode hpc
  have s1 : m.sp ≠ 8191 := by bv_omega
  have s2 : m.sp + 1 ≠ 8191 := by bv_omega
  have s3 : m.sp + 1 + 1 ≠ 8191 := by bv_omega
  have s4 : m.sp + 1 ≠ 0 := by bv_omega
  have s5 : m.sp + 1 + 1 + 1 ≠ 0 := by bv_omega
  have e1 : m.sp + 1 - 1 = m.sp := by bv_omega
  have e2 : m.sp + 1 + 1 + 1 - 1 = m.sp + 1 + 1 := by bv_omega
  have e3 : m.sp + 1 + 1 = m.sp + 2 := by bv_omega
  have d1 : m.sp + 1 ≠ m.sp := by bv_omega
  have d2 : m.sp + 1 + 1 ≠ m.sp := by bv_omega
  have d3 : m.sp + 1 + 1 ≠ m.sp + 1 := by bv_omega
  have s6 : m.sp + 2 ≠ 8191 := by bv_omega
  have s7 : m.sp + 2 + 1 ≠ 0 := by bv_omega
  have e4 : m.sp + 2 + 1 - 1 = m.sp + 2 := by bv_omega
  have d4 : m.sp + 2 ≠ m.sp := by bv_omega
  have d5 : m.sp + 2 ≠ m.sp + 1 := by bv_omega
  simp only [ne_eq] at s1 s2 s3 s4 s5 s6 s7 d1 d2 d3 d4 d5
  simp at s1 s2 s3 s4 s5 s6 s7 d1 d2 d3 d4 d5 e1 e2 e3 e4
  have t0 : m.sp.toNat ≤ 8186 := by omega
  have t1 : (m.sp + 1).toNat ≤ 8186 := by bv_omega
  have t2 : (m.sp + 2).toNat ≤ 8186 := by bv_omega
  have t3 : (m.sp + 1 + 1).toNat ≤ 8186 := by bv_omega
  have t4 : (m.sp + 1 + 1 + 1).toNat ≤ 8186 := by bv_omega
  have t5 : (m.sp + 2 + 1).toNat ≤ 8186 := by bv_omega
  by_cases hf : c < 128#8
  · rw [show entryN c con = 9 by simp [entryN, *]]
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega
  by_cases h1 : c &&& 127#8 = 1#8
  · rw [show entryN c con = 19 by simp [entryN, *]]
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
    cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega
  generalize hn : c &&& 127#8 = n at h1
  by_cases h16 : n < 16#8
  · have g16 : ¬ 16#8 ≤ n := by bv_omega
    by_cases h2 : n < 2#8
    · have g2 : ¬ 2#8 ≤ n := by bv_omega
      rw [show entryN c con = 29 by simp [entryN, *]]
      intro i hi
      have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
      cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
        simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega
    · have g2 : 2#8 ≤ n := by bv_omega
      rw [show entryN c con = 47 by simp [entryN, *]]
      intro i hi
      have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by omega
      cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
        simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega
  have g16 : 16#8 ≤ n := by bv_omega
  have g2 : 2#8 ≤ n := by bv_omega
  have g2' : ¬ n < 2#8 := by bv_omega
  by_cases hc0 : con = 0#8
  · rw [show entryN c con = 27 by simp [entryN, *]]
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
    cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega
  by_cases hr : n - 66#8 < 22#8
  · rw [show entryN c con = 57 by simp [entryN, *]]
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
    cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega
  · have gr : 22#8 ≤ n - 66#8 := by bv_omega
    rw [show entryN c con = 34 by simp [entryN, *]]
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
    cases hsel : m.sel <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ready_iff] <;>
      simp (config := { maxSteps := 4000000, decide := true }) [run, cycle_noirq, exec_sel,
        exec_add, exec_sub, exec_and, exec_dbl, exec_shr, exec_ldr, exec_ldx, exec_ldy, exec_psh,
        exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz, exec_gsr, exec_wri, exec_gto, getSys,
        Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, stopped, Pure, PureOp, OkAddr, *] <;>
        omega

/-- **The entry, with ticks at any moment**, on the reference devices as
they are. From `0x0080` in kernel mode, with the kernel's code in place and
room for three bytes and a tick on the kernel stack, at every step `k`
there is an anchor `j ≤ k`, a state related (`Sim`) to a state of the
entry's run without ticks, which is related to its end, or from which the
run reaches another such state after `k`: until it reaches a state related
to the end, the machine is in the entry or handling a tick that
interrupted it. -/
theorem entry_ticks (m : Machine Devices) (c con : Byte)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = entryAddr)
    (hcode : CodeAt m.code entryAddr entryCode) (hc : m.cause = c)
    (hcon : quietCommon.val m.dev 0x77 = con) (hkc : KernelCode m.code)
    (hroom : m.sp.toNat ≤ 8183) :
    ∀ k, ∃ j ≤ k, (∃ i ≤ entryN c con, Sim (run quiet i m) (run bus j m)) ∧
      (Sim (run quiet (entryN c con) m) (run bus j m) ∨
        ∃ l, k < j + l ∧ ∃ i ≤ entryN c con, Sim (run quiet i m) (run bus (j + l) m)) :=
  kernel_ticks (fun i => run quiet i m) _ (fun i _ => run_succ' quiet i m)
    (entry_ready m c con hk hs hpc hcode hc hcon hkc.vec hkc.irq hroom) m (sim_refl m)

/-- Related devices hold the same common RAM. -/
theorem common_sim {d d' : Devices} (h : DevSim d d') (a : Byte) :
    quietCommon.val d' a = quietCommon.val d a := by
  show common d' a = common d a
  simp only [common, h.1]

/-- **Where the entry goes, reached through ticks.** A state `p` related to
the end of the entry's run without ticks is at `entryTarget c con`, in
kernel mode, with the stack as `entrySp` says, BANK, SEL, EPC, SMODE and
the code as they were, `K_T0` holding `c` (a fault) or the call's number,
every other common RAM cell as it was, and for a call that exists the
address of `u_rte` pushed for its `RET`. -/
theorem entry_end (m : Machine Devices) (c con : Byte)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = entryAddr)
    (hcode : CodeAt m.code entryAddr entryCode) (hc : m.cause = c)
    (hcon : quietCommon.val m.dev 0x77 = con) (hroom : m.sp.toNat ≤ 8183)
    (p : Machine Devices) (hp : Sim (run quiet (entryN c con) m) p) :
    p.pc = entryTarget c con ∧ p.state = .fetch ∧ p.mode = false ∧
      p.sp = entrySp c con m.sp ∧ p.bank = m.bank ∧ p.sel = m.sel ∧ p.epc = m.epc ∧
      p.smode = m.smode ∧ p.code = m.code ∧
      quietCommon.val p.dev 0x7D = (if c < 0x80 then c else c &&& 0x7F) ∧
      (∀ a : Byte, a < 0x80 → a ≠ 0x7D → quietCommon.val p.dev a = quietCommon.val m.dev a) ∧
      (¬ c < 0x80 → c &&& 0x7F ≠ 1 → IsCall (c &&& 0x7F) con →
        p.stack.read m.sp = 0x00 ∧ p.stack.read (m.sp + 1) = 0xD3) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    entry_n quiet m quietCommon c con quiet_irq hk hs hpc hcode hc hcon (by omega)
  generalize run quiet (entryN c con) m = t at *
  refine ⟨hp.pc.trans e1, hp.state.trans e2, hp.mode.trans e3, hp.sp.trans e4,
    hp.bank.trans e5, hp.sel.trans e6, hp.epc.trans e7, hp.smode.trans e8, hp.code.trans e9,
    (common_sim hp.dev _).trans e10, fun a ha hn => (common_sim hp.dev a).trans (e11 a ha hn),
    fun h1 h2 h3 => ?_⟩
  obtain ⟨s1, s2⟩ := e12 h1 h2 h3
  have hsp : t.sp = m.sp + 2 := by
    rw [e4]; simp only [entrySp, h1, h2, h3, ite_false, ite_true]
  have k : ∀ i, i < t.sp → p.stack.read i = t.stack.read i := fun i hi => by
    have := hp.kstack i (by simp only [ksp, e3, Bool.false_eq_true, ite_false]; exact hi)
    simpa [kstack, e3, hp.mode] using this
  exact ⟨(k _ (by rw [hsp]; bv_omega)).trans s1, (k _ (by rw [hsp]; bv_omega)).trans s2⟩

end Devices
