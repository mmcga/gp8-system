import Gp8.Entry
import Gp8.Protection

/-!
# Starting a program, `u_start` at `0x0688`

The monitor's `r` and the OS's `k_exec` start every program by jumping to
`u_start` (`kernel/kernel.asm`) with the program's start address in
`K_T1:K_T0` (common RAM `0x7E`, `0x7D`). This file is about that routine
and what follows it.

* `u_start`: from kernel mode at `ustartAddr`, for every SEL, BANK, PAGE,
  kernel stack, user stack pointer, EPC, SMODE and value of the
  accumulators, the routine's machine code, as it is in the kernel image,
  ends in user mode at the start `hi ‖ lo`, with the kernel stack empty,
  the user stack holding only the exit gate `0x0000`, BANK 0, PAGE 0,
  SEL 0, A = `hi`, B = `lo` and `k_fault` cleared. It writes no other RAM
  cell. A start below `0x6000` is not excluded: its fetch is then a user
  fault, which `Protection.lean` and `entry` cover.
* `u_start_user`: the state `u_start` leaves meets the preconditions of
  `Protection.lean`'s user-mode theorems, so for as long as the program
  stays in user mode the machine runs, the kernel stack stays empty and the
  kernel's code (below `0x6000`) is unchanged (`user_runs_while`).
* `user_ret_exit`: a top-level `RET` (`PLL`, `PPC`) with the user stack as
  `u_start` left it returns to `0x0000`, whose fetch is a user fault (F08)
  that enters the kernel at `0x0080` with EPC = `0x0000`: the exit gate
  the entry recognizes.

The RAM is any bus whose RAM cells (`IsRamCell`) read as plain memory, and
on which writing `k_fault` (bank 63's cell `0xE2`) changes no other cell
(`KfaultRam`); the reference devices are one (`Devices.kfaultRam`).
`make test` checks that `ustartCode` is the kernel's.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- The RAM cells of the map (§3.3): the common area, the windows of banks
0-63 (scratch RAM) and 64-71 (the frame buffer), and of banks 128-255
(extended RAM). Banks 72-127 are device registers or nothing. -/
def IsRamCell (bank a : Byte) : Prop := a < 0x80 ∨ bank < 72 ∨ 128 ≤ bank

instance (bank a : Byte) : Decidable (IsRamCell bank a) := by unfold IsRamCell; infer_instance

/-- A bus whose RAM cells are plain memory, as far as `u_start` uses it.
`cell d bank a` is `RAM[a]` through `bank` in state `d`: a read of a RAM
cell changes nothing and gives it, the common area is the same through
every bank, device cycles leave every cell alone, and writing `k_fault`
(bank 63, `0xE2`) sets it and no other cell. -/
structure KfaultRam where
  cell : σ → Byte → Byte → Byte
  read : ∀ d bank a, IsRamCell bank a → bus.ramRead d bank a = (cell d bank a, d)
  common : ∀ d bank a, a < 0x80 → cell d bank a = cell d 0 a
  write_fault : ∀ d v, cell (bus.ramWrite d 63 0xE2 v) 63 0xE2 = v
  write_fault_other : ∀ d v bank a, IsRamCell bank a → ¬ (bank = 63 ∧ a = 0xE2) →
    cell (bus.ramWrite d 63 0xE2 v) bank a = cell d bank a
  cycle : ∀ d bank a, IsRamCell bank a → cell (bus.cycle d) bank a = cell d bank a

/-- Where u_start starts in the kernel image. -/
def ustartAddr : Word := 0x0688

/-- u_start's bytes, `ustartAddr` to its `RTE`. -/
def ustartCode : List Byte :=
  [Op.emp.byte, Op.ldx.byte, 0x3F, Op.sbk.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0xE2,
   Op.wri.byte, Op.clr.byte, Op.ldy.byte, 0x06, Op.ssr.byte, Op.ldy.byte, 0x07, Op.ssr.byte,
   Op.ldy.byte, 0x08, Op.ssr.byte, Op.ssr.byte, Op.ldr.byte, 0x7D, Op.ldy.byte, 0x01,
   Op.ssr.byte, Op.ldr.byte, 0x7E, Op.ldy.byte, 0x02, Op.ssr.byte, Op.ldx.byte, 0x01,
   Op.ldy.byte, 0x05, Op.ssr.byte, Op.clr.byte, Op.ldy.byte, 0x01, Op.lda.byte, Op.skz.byte,
   Op.sel.byte, Op.clr.byte, Op.sbk.byte, Op.spg.byte, Op.sel.byte, Op.ldr.byte, 0x7D,
   Op.sel.byte, Op.ldr.byte, 0x7E, Op.rte.byte]

namespace Ustart

/-! ## The steps u_start needs -/

section exec
variable (m : Machine σ)
theorem exec_emp (h : m.ir = Op.emp.byte) : execute bus m = { m with sp := 0 } := by
  simp [execute, h]
theorem exec_sbk (h : m.ir = Op.sbk.byte) : execute bus m = { m with bank := m.x } := by
  simp [execute, h]
theorem exec_spg (h : m.ir = Op.spg.byte) :
    execute bus m = { m with page := m.x.setWidth 3 } := by
  simp [execute, h]
theorem exec_lda (h : m.ir = Op.lda.byte) : execute bus m = m.setX m.a := by
  simp [execute, h]
theorem exec_skz (h : m.ir = Op.skz.byte) :
    execute bus m = if m.x = 0 then { m with pc := m.pc + 1 } else m := by
  simp [execute, h]
theorem exec_ssr (hk : m.mode = false) (h : m.ir = Op.ssr.byte) :
    execute bus m = m.setSys m.y m.x := by
  simp [execute, h, hk]
end exec

theorem append_setWidth {n w : Nat} (x : BitVec n) (y : BitVec w) :
    (x ++ y).setWidth w = y := by
  ext i hi
  simp [BitVec.getLsbD_append, hi, BitVec.getLsbD_eq_getElem]

/-- The low byte of USP after `SSR 6` (USP is 13 bits, so the width is
`13`, not `5 + 8`). -/
theorem setWidth_append13 (x : BitVec 5) (y : Byte) :
    BitVec.setWidth 8 (x ++ y : BitVec 13) = y :=
  append_setWidth x y
/-- The low byte of EPC after `SSR 1`. -/
theorem setWidth_append16 (x y : Byte) : BitVec.setWidth 8 (x ++ y : BitVec 16) = y :=
  append_setWidth x y

/-! ## Cycles in user mode -/

/-- On a bus that raises no interrupt, a cycle in FETCH in user mode at an
address the program may fetch from executes the instruction there. -/
theorem cycle_user (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hu : m.mode = true) (hs : m.state = .fetch) (hpc : userBase ≤ m.pc) :
    m.cycle bus = finish bus (execute bus { m with ir := m.code.read m.pc, pc := m.pc + 1 }) := by
  have : ¬ m.pc < userBase := by bv_omega
  simp [cycle, stopped, interruptDue, hirq, hs, hu, this]

/-- …and below `0x6000` the fetch is a user fault (§12.2). -/
theorem cycle_user_fault (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hu : m.mode = true) (hs : m.state = .fetch) (hpc : m.pc < userBase) :
    m.cycle bus = finish bus (m.userFault .userFetch m.pc m.pc) := by
  simp [cycle, stopped, interruptDue, hirq, hs, hu, hpc]

/-- A cycle that starts and ends in user mode leaves the kernel's stack
pointer alone. -/
theorem user_osp (m : Machine σ) (hu : m.mode = true) (hu' : (m.cycle bus).mode = true) :
    (m.cycle bus).osp = m.osp := by
  cases hns : m.stopped
  · rcases cycle_cases bus m hns with h | h | ⟨m₀, -, hm, -, -, ho, -, h⟩ <;> rw [h] at hu' ⊢ <;>
      simp only [finish_osp, finish_mode] at hu' ⊢
    · revert hu'
      simp only [enterInterrupt]
      split <;> split <;> simp [switchMode, hu]
    · simp [userFault, switchMode, hu] at hu'
    · have := (execute_kstack bus m₀ (hm ▸ hu)).2
      simp only [ksp, hu', ite_true] at this
      rw [this, ho]
  · simp [cycle, hns]

end Ustart

open Ustart

/-! ## u_start -/

/-- The steps every path needs. -/
macro "ustart_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq, exec_sel, exec_clr, exec_emp,
    exec_sbk, exec_spg, exec_lda, exec_skz, exec_ssr, exec_ldr, exec_ldx, exec_ldy, exec_wri,
    exec_rte, setSys, ramRead, x, y, setX, setY, switchMode, setWidth_append13,
    setWidth_append16, *])

-- 35 instructions (36 when SEL is 1 and NORMSEL's `SEL` runs) through `simp`.
set_option maxHeartbeats 4000000 in
/-- u_start: from `ustartAddr` in kernel mode, with the start `hi ‖ lo` in
`K_T1:K_T0`, for every SEL, BANK, PAGE, stack depth and accumulators, the
kernel's code enters user mode at the start: the kernel stack is empty, the
user stack holds only the exit gate (`0x00`, `0x00`: the low byte on top,
where `RET`'s `PLL` takes it, the high byte below it for `PPC`), BANK 0,
PAGE 0, SEL 0, A = `hi`, B = `lo`, `k_fault` reads 0, and every other RAM
cell and the code are unchanged. -/
theorem u_start (m : Machine σ) (ram : KfaultRam bus) (lo hi : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = ustartAddr)
    (hcode : CodeAt m.code ustartAddr ustartCode)
    (hlo : ram.cell m.dev 0 0x7D = lo) (hhi : ram.cell m.dev 0 0x7E = hi) :
    ∃ n, let m' := run bus n m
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
  · refine ⟨35, ?_⟩
    ustart_run
    intro bank a h hne
    simp only [(frame bank a h hne).1, (frame bank a h hne).2]
  · refine ⟨36, ?_⟩
    ustart_run
    intro bank a h hne
    simp only [(frame bank a h hne).1, (frame bank a h hne).2]

/-! ## The program runs under `Protection.lean`'s theorems -/

/-- From a state in user mode with room on the kernel stack, for as long as
the machine stays in user mode it does not stop (`user_runs`), the kernel
stack pointer does not move, and the code below `0x6000` is unchanged
(`user_code`). -/
theorem user_runs_while (m : Machine σ) (hu : m.mode = true) (hns : m.stopped = false)
    (hroom : m.osp ≤ 8189) (k : Nat) (hall : ∀ j ≤ k, (run bus j m).mode = true) :
    (run bus k m).stopped = false ∧ (run bus k m).osp = m.osp ∧
    ∀ a, a < userBase → (run bus k m).code.read a = m.code.read a := by
  induction k generalizing m with
  | zero => exact ⟨hns, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have hu1 : (m.cycle bus).mode = true := hall 1 (by omega)
    have hns1 := user_runs bus m hu hns hroom
    have hosp1 := user_osp bus m hu hu1
    obtain ⟨h1, h2, h3⟩ := ih (m.cycle bus) hu1 hns1 (hosp1 ▸ hroom)
      (fun j hj => hall (j + 1) (by omega))
    exact ⟨h1, h2.trans hosp1, fun a ha => (h3 a ha).trans (user_code bus m hu a ha)⟩

/-- The state u_start leaves meets the preconditions of `user_runs`,
`user_kstack`, `user_entry` and `user_code` (user mode, running, room on
the kernel stack), and keeps meeting them: for every `k` such that the
program has stayed in user mode, the machine has not stopped, the kernel
stack is still empty, and the kernel's code below `0x6000` is the one
u_start ran from. -/
theorem u_start_user (m : Machine σ) (ram : KfaultRam bus) (lo hi : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = ustartAddr)
    (hcode : CodeAt m.code ustartAddr ustartCode)
    (hlo : ram.cell m.dev 0 0x7D = lo) (hhi : ram.cell m.dev 0 0x7E = hi) :
    ∃ n, let m' := run bus n m
      m'.mode = true ∧ m'.pc = hi ++ lo ∧ m'.stopped = false ∧ m'.osp ≤ 8189 ∧
      ∀ k, (∀ j ≤ k, (run bus j m').mode = true) →
        (run bus k m').stopped = false ∧ (run bus k m').osp = 0 ∧
        ∀ a, a < userBase → (run bus k m').code.read a = m.code.read a := by
  obtain ⟨n, hu, hpc', hs', hosp, -, -, -, -, -, -, -, -, hcode', -⟩ :=
    u_start bus m ram lo hi hirq hk hs hpc hcode hlo hhi
  have hns : (run bus n m).stopped = false := by simp [stopped, hs']
  have hroom : (run bus n m).osp ≤ 8189 := by rw [hosp]; decide
  refine ⟨n, hu, hpc', hns, hroom, fun k hall => ?_⟩
  obtain ⟨h1, h2, h3⟩ := user_runs_while bus (run bus n m) hu hns hroom k hall
  exact ⟨h1, h2.trans hosp, fun a ha => (h3 a ha).trans (by rw [hcode'])⟩

/-- The exit gate: a `RET` (`PLL`, `PPC`) in the application area, with the
user stack as u_start left it, returns to `0x0000` in user mode; fetching
there is a user fault (F08) that enters the kernel at `0x0080` with
EPC = `0x0000` and SMODE = user, on the kernel stack the program ran over. -/
theorem user_ret_exit (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hu : m.mode = true) (hs : m.state = .fetch)
    (hpc : userBase ≤ m.pc) (hpc1 : userBase ≤ m.pc + 1)
    (h1 : m.code.read m.pc = Op.pll.byte) (h2 : m.code.read (m.pc + 1) = Op.ppc.byte)
    (hsp : m.sp = 2) (hs1 : m.stack.read 1 = 0x00) (hs0 : m.stack.read 0 = 0x00) :
    let m₁ := (m.cycle bus).cycle bus
    let m₂ := m₁.cycle bus
    m₁.mode = true ∧ m₁.pc = 0x0000 ∧ m₁.sp = 0 ∧ m₁.state = .fetch ∧
    m₂.mode = false ∧ m₂.pc = 0x0080 ∧ m₂.state = .fetch ∧ m₂.epc = 0x0000 ∧
    m₂.cause = 8 ∧ m₂.smode = true ∧ m₂.sp = m.osp := by
  intro m₁ m₂
  simp only [m₁, m₂]
  have hpll : decode Op.pll.byte = some .pll := decode_byte _
  have hppc : decode Op.ppc.byte = some .ppc := decode_byte _
  have hs1' : m.stack.read 1#13 = 0#8 := hs1
  have hs0' : m.stack.read 0#13 = 0#8 := hs0
  have h2' : m.code.read (m.pc + 1#16) = Op.ppc.byte := h2
  have e1 : (m.cycle bus).mode = true ∧ (m.cycle bus).state = .fetch ∧
      (m.cycle bus).pc = m.pc + 1 ∧ (m.cycle bus).sp = 1 ∧ (m.cycle bus).lat = 0 ∧
      (m.cycle bus).code = m.code ∧ (m.cycle bus).stack = m.stack ∧
      (m.cycle bus).osp = m.osp := by
    rw [cycle_user bus m hirq hu hs hpc]
    simp [execute, h1, hpll, hsp, hs, hu, hs1']
  obtain ⟨u1, s1, pc1, sp1, lat1, code1, st1, osp1⟩ := e1
  generalize hm1 : m.cycle bus = m1 at *
  have e2 : (m1.cycle bus).mode = true ∧ (m1.cycle bus).pc = 0x0000 ∧ (m1.cycle bus).sp = 0 ∧
      (m1.cycle bus).state = .fetch ∧ (m1.cycle bus).osp = m.osp := by
    rw [cycle_user bus _ hirq u1 s1 (pc1 ▸ hpc1)]
    simp [execute, code1, pc1, h2', hppc, sp1, lat1, st1, hs0', s1, u1, osp1]
  obtain ⟨u2, pc2, sp2, s2, osp2⟩ := e2
  refine ⟨u2, pc2, sp2, s2, ?_⟩
  have hlt : (m1.cycle bus).pc < userBase := by rw [pc2]; decide
  rw [cycle_user_fault bus _ hirq u2 s2 hlt]
  simp [userFault, switchMode, u2, pc2, osp2, Fault.code]

end Machine

/-! ## The reference devices' RAM is plain memory -/

namespace Devices

namespace Ustart

theorem take_xram (d : Devices) : (take d).xram = d.xram := by
  unfold take; split <;> rfl
theorem take_fb (d : Devices) : (take d).fb = d.fb := by
  unfold take; split <;> rfl

theorem displayCycle_xram (d : Devices) : (displayCycle d).xram = d.xram := by
  unfold displayCycle
  simp only []
  by_cases h : d.displayBusy = 0 <;> simp only [h, ite_true, ite_false] <;>
    (repeat' split) <;> simp [take_xram]
theorem displayCycle_fb (d : Devices) : (displayCycle d).fb = d.fb := by
  unfold displayCycle
  simp only []
  by_cases h : d.displayBusy = 0 <;> simp only [h, ite_true, ite_false] <;>
    (repeat' split) <;> simp [take_fb]

theorem cycle_xram (d : Devices) : (cycle d).xram = d.xram := by
  unfold cycle
  simp only []
  split <;> simp [displayCycle_xram]
theorem cycle_fb (d : Devices) : (cycle d).fb = d.fb := by
  unfold cycle
  simp only []
  split <;> simp [displayCycle_fb]

/-- Bank 63's window is block 62, which no other low bank shows… -/
theorem kfault_block : ∀ bank : Byte, bank < 64 → bank ≠ 63 →
    (bank ^^^ 1).setWidth 6 ≠ ((63 : Byte) ^^^ 1).setWidth 6 := by decide +kernel
/-- …and in it, `0xE2` is the only window address at offset `0x62`. -/
theorem kfault_off : ∀ a : Byte, ¬ a < 0x80 → a ≠ 0xE2 →
    a.setWidth 7 ≠ (0xE2 : Byte).setWidth 7 := by decide +kernel

/-- Reading a RAM cell changes no device state. -/
theorem ramRead_ram (d : Devices) (bank a : Byte) (h : Machine.IsRamCell bank a) :
    (ramRead d bank a).2 = d := by
  unfold ramRead
  rcases h with h | h | h <;> (repeat' split) <;> first | rfl | bv_omega

end Ustart

open Ustart

/-- The reference devices satisfy `KfaultRam`, so `u_start` holds for them. -/
def kfaultRam : Machine.KfaultRam bus where
  cell d bank a := (ramRead d bank a).1
  read d bank a h := by
    show ramRead d bank a = ((ramRead d bank a).1, d)
    exact Prod.ext rfl (ramRead_ram d bank a h)
  common d bank a h := by
    have h' : a < 128#8 := h
    simp [ramRead, h']
  write_fault d v := by simp [bus, ramRead, ramWrite]
  write_fault_other d v bank a h hne := by
    show (ramRead (ramWrite d 63 0xE2 v) bank a).1 = (ramRead d bank a).1
    have hE : ¬ (0xE2 : Byte) < 0x80 := by decide
    have h63 : (63 : Byte) < 64 := by decide
    simp only [ramWrite, hE, h63, ite_false, ite_true]
    unfold ramRead
    by_cases ha : a < 0x80
    · simp only [ha, ite_true]
      rw [Mem.read_write_ne]
      exact append_ne_high (by decide)
    · by_cases hb : bank < 64
      · simp only [ha, hb, ite_true, ite_false]
        rw [Mem.read_write_ne]
        by_cases hb63 : bank = 63
        · subst hb63; exact append_ne_low (Ne.symm (kfault_off a ha (fun e => hne ⟨rfl, e⟩)))
        · exact append_ne_high (Ne.symm (kfault_block bank hb hb63))
      · rcases h with h | h | h
        · exact absurd h ha
        · have : ¬ 128 ≤ bank := by bv_omega
          simp only [ha, hb, h, this, ite_true, ite_false]
        · simp only [ha, hb, h, ite_true, ite_false]
  cycle d bank a h := by
    show (ramRead (Devices.cycle d) bank a).1 = (ramRead d bank a).1
    unfold ramRead
    rcases h with h | h | h
    · simp only [h, ite_true, cycle_sram]
    · by_cases ha : a < 0x80
      · simp only [ha, ite_true, cycle_sram]
      · by_cases hb : bank < 64
        · simp only [ha, hb, ite_true, ite_false, cycle_sram]
        · have : ¬ 128 ≤ bank := by bv_omega
          simp only [ha, hb, h, this, ite_true, ite_false, cycle_fb]
    · have : ¬ bank < 64 := by bv_omega
      by_cases ha : a < 0x80
      · simp only [ha, ite_true, cycle_sram]
      · simp only [ha, this, h, ite_true, ite_false, cycle_xram]

end Devices
