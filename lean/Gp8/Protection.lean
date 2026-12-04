import Gp8.Steps

/-!
# Protection

spec/isa.md §12: what one cycle in user mode can and cannot do, for any bus.

* `user_code`: the code RAM below `0x6000` is unchanged.
* `user_kstack`: everything on the kernel stack is unchanged.
* `user_entry`: kernel mode is entered only at `0x0080` (`SYS` or a fault)
  or at `0x0008` (an interrupt).
* `user_runs`: the machine does not stop, as long as the kernel stack has
  room for an interrupt.
* `user_dev`: any property of the devices that the RAM accesses the map
  allows, the console, the devices' own cycle and interrupt entry keep, the
  cycle keeps.

For the reference devices, `user_kernel_ram` then shows that no cycle in
user mode changes the kernel's RAM banks, the private ABI cells, the flash
or the tick period.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-! ## The code RAM -/

theorem ne_of_user {w a : Word} (h1 : userBase ≤ w) (h2 : a < userBase) : w ≠ a := by
  intro e; subst e; exact absurd h2 (BitVec.not_lt.mpr h1)

/-- Executing an instruction in user mode leaves the code RAM below the
application area alone: `SCM` is the only instruction left that writes it,
and only at `X ‖ Y ≥ 0x6000`. -/
theorem execute_code (m : Machine σ) (hu : m.mode = true) (a : Word) (ha : a < userBase) :
    (execute bus m).code.read a = m.code.read a := by
  unfold execute
  split
  · simp [raise, raiseAt, userFault, switchMode, hu]
  · rename_i op _
    cases op <;>
      simp [hu, raise, raiseAt, userFault, switchMode, stall, withOperand, ramLoad, jumpBy,
        ramRead, setX, setY] <;>
      (repeat' split) <;> (try simp_all) <;>
      (rw [Mem.read_write_ne _ _ (ne_of_user (by assumption) ha)])

/-- No cycle in user mode changes the code RAM below the application area. -/
theorem user_code (m : Machine σ) (hu : m.mode = true) (a : Word) (ha : a < userBase) :
    (m.cycle bus).code.read a = m.code.read a := by
  unfold cycle
  split
  · rfl
  · rw [finish_code]
    split
    · simp only [enterInterrupt]
      split <;> split <;> simp [switchMode, hu]
    · split
      · split
        · simp [userFault, switchMode, hu]
        · exact execute_code bus { m with ir := m.code.read m.pc, pc := m.pc + 1 } hu a ha
      · exact execute_code bus { m with state := .fetch } hu a ha

/-! ## The kernel stack, kernel entry and running -/

section
variable (m : Machine σ) (v : Byte)
@[simp] theorem setX_mode : (m.setX v).mode = m.mode := by unfold setX; split <;> rfl
@[simp] theorem setX_osp : (m.setX v).osp = m.osp := by unfold setX; split <;> rfl
@[simp] theorem setX_ostack : (m.setX v).ostack = m.ostack := by unfold setX; split <;> rfl
@[simp] theorem setY_mode : (m.setY v).mode = m.mode := by unfold setY; split <;> rfl
@[simp] theorem setY_osp : (m.setY v).osp = m.osp := by unfold setY; split <;> rfl
@[simp] theorem setY_ostack : (m.setY v).ostack = m.ostack := by unfold setY; split <;> rfl
@[simp] theorem setY_stack : (m.setY v).stack = m.stack := by unfold setY; split <;> rfl
@[simp] theorem setY_sp : (m.setY v).sp = m.sp := by unfold setY; split <;> rfl
@[simp] theorem setY_code : (m.setY v).code = m.code := by unfold setY; split <;> rfl
@[simp] theorem setY_dev : (m.setY v).dev = m.dev := by unfold setY; split <;> rfl
end

/-- The kernel stack and its pointer, in either mode. -/
def kstack (m : Machine σ) : Mem 13 := if m.mode then m.ostack else m.stack
def ksp (m : Machine σ) : BitVec 13 := if m.mode then m.osp else m.sp

/-- Every instruction, every branch, in user mode. -/
macro "user_cases" : tactic => `(tactic|
  (unfold execute
   split
   · simp [raise, raiseAt, userFault, switchMode, kstack, ksp, *]
   · rename_i op _
     cases op <;>
       simp [raise, raiseAt, userFault, switchMode, stall, withOperand, ramLoad, jumpBy,
         ramRead, kstack, ksp, *] <;>
       (repeat' split) <;> simp_all))

/-- An instruction in user mode leaves the kernel stack as it was. -/
theorem execute_kstack (m : Machine σ) (hu : m.mode = true) :
    kstack (execute bus m) = m.ostack ∧ ksp (execute bus m) = m.osp := by
  user_cases

/-- An instruction in user mode stays in user mode or enters the kernel at
`0x0080`. -/
theorem execute_entry (m : Machine σ) (hu : m.mode = true) :
    (execute bus m).mode = true ∨ (execute bus m).pc = 0x0080 := by
  user_cases

/-- An instruction fetched in user mode does not halt or fault the machine. -/
theorem execute_runs (m : Machine σ) (hu : m.mode = true) (hs : m.state = .fetch) :
    (execute bus m).state = .fetch ∨ (execute bus m).state = .execute := by
  user_cases

theorem finish_kstack (m : Machine σ) : kstack (finish bus m) = kstack m := by
  simp [kstack]

/-- A cycle of a running machine is interrupt entry, a fetch fault, or an
instruction executed by a machine with the same mode, code, other stack and
devices. -/
theorem cycle_cases (m : Machine σ) (hns : m.stopped = false) :
    m.cycle bus = finish bus (m.enterInterrupt bus) ∨
    m.cycle bus = finish bus (m.userFault .userFetch m.pc m.pc) ∨
    ∃ m₀ : Machine σ, m₀.state = .fetch ∧ m₀.mode = m.mode ∧ m₀.code = m.code ∧
      m₀.ostack = m.ostack ∧ m₀.osp = m.osp ∧ m₀.dev = m.dev ∧
      m.cycle bus = finish bus (execute bus m₀) := by
  by_cases hi : m.interruptDue bus = true
  · left; simp [cycle, hns, hi]
  · right
    by_cases hs : m.state = .fetch
    · by_cases hf : (m.mode && decide (m.pc < userBase)) = true
      · left; simp only [cycle, hns, hi, hs, hf]; simp
      · right
        exact ⟨{ m with ir := m.code.read m.pc, pc := m.pc + 1 }, hs, rfl, rfl, rfl, rfl, rfl,
          by simp only [cycle, hns, hi, hs, hf]; simp⟩
    · right
      exact ⟨{ m with state := .fetch }, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp only [cycle, hns, hi, hs]; simp⟩

theorem not_stopped {m : Machine σ} (h : m.state = .fetch ∨ m.state = .execute) :
    m.stopped = false := by
  rcases h with h | h <;> simp [stopped, h]

/-- In user mode, a cycle enters kernel mode only at `0x0080` (`SYS` or a
fault) or at `0x0008` (an interrupt). -/
theorem user_entry (m : Machine σ) (hu : m.mode = true) :
    (m.cycle bus).mode = true ∨ (m.cycle bus).pc = 0x0080 ∨ (m.cycle bus).pc = 0x0008 := by
  cases hns : m.stopped
  · rcases cycle_cases bus m hns with h | h | ⟨m₀, -, hm, -, -, -, -, h⟩ <;> rw [h] <;>
      simp only [finish_mode, finish_pc]
    · simp only [enterInterrupt]
      split <;> split <;> simp [switchMode, hu]
    · simp [userFault, switchMode, hu]
    · rcases execute_entry bus m₀ (hm ▸ hu) with e | e
      · exact .inl e
      · exact .inr (.inl e)
  · exact .inl (by simp [cycle, hns, hu])

/-- In user mode, a cycle never stops the machine, as long as the kernel
stack has room for an interrupt. -/
theorem user_runs (m : Machine σ) (hu : m.mode = true) (hns : m.stopped = false)
    (hroom : m.osp ≤ 8189) : (m.cycle bus).stopped = false := by
  have hroom' : ¬ 8189#13 < m.osp := by bv_omega
  have hs : m.state = .fetch ∨ m.state = .execute := by
    cases e : m.state <;> simp_all [stopped]
  rcases cycle_cases bus m hns with h | h | ⟨m₀, h0, hm, -, -, -, -, h⟩ <;> rw [h] <;>
    apply not_stopped <;> rw [finish_state]
  · simp only [enterInterrupt]
    rcases hs with hs | hs <;> simp [hs, hu, hroom', switchMode]
  · simp [userFault, switchMode, hu]
  · exact execute_runs bus m₀ (hm ▸ hu) h0

/-- In user mode, a cycle leaves alone everything on the kernel stack. -/
theorem user_kstack (m : Machine σ) (hu : m.mode = true) (i : BitVec 13) (hi : i < m.osp) :
    (kstack (m.cycle bus)).read i = m.ostack.read i := by
  cases hns : m.stopped
  · rcases cycle_cases bus m hns with h | h | ⟨m₀, -, hm, -, ho, -, -, h⟩ <;> rw [h, finish_kstack]
    · simp only [enterInterrupt]
      split <;> split <;> simp [switchMode, kstack, hu] <;>
        (rw [Mem.read_write_ne, Mem.read_write_ne] <;> bv_omega)
    · simp [userFault, switchMode, kstack, hu]
    · rw [(execute_kstack bus m₀ (hm ▸ hu)).1, ho]
  · simp [cycle, hns, kstack, hu]

section dev
variable (P : σ → Prop)
  (hread : ∀ d bank a, userRam bank a false = true → P d → P (bus.ramRead d bank a).2)
  (hwrite : ∀ d bank a v, userRam bank a true = true → P d → P (bus.ramWrite d bank a v))
  (hin : ∀ d v d', bus.input d = some (v, d') → P d → P d')
  (hout : ∀ d v d', bus.output d v = some d' → P d → P d')
  (hcli : ∀ d, P d → P (bus.clearInput d))
  (hclo : ∀ d, P d → P (bus.clearOutput d))
include hread hwrite hin hout hcli hclo

theorem execute_dev (m : Machine σ) (hu : m.mode = true) (hP : P m.dev) :
    P (execute bus m).dev := by
  unfold execute
  split
  · simp [raise, raiseAt, userFault, switchMode, hu, hP]
  · rename_i op _
    cases op <;>
      simp [raise, raiseAt, userFault, switchMode, stall, withOperand, ramLoad, ramOk, jumpBy,
        ramRead, hu, hP] <;>
      (repeat' split) <;>
      first
      | exact hin _ _ _ ‹_› hP
      | exact hout _ _ _ ‹_› hP
      | simp_all

/-- In user mode a cycle reaches the devices only through RAM accesses that
the map allows, the console, the devices' own cycle, and interrupt entry.
So a property of the devices that those keep, the cycle keeps. -/
theorem user_dev (m : Machine σ) (hu : m.mode = true) (hP : P m.dev)
    (hack : ∀ d, P d → P (bus.irqAcknowledge d)) (hcyc : ∀ d, P d → P (bus.cycle d)) :
    P (m.cycle bus).dev := by
  cases hns : m.stopped
  · rcases cycle_cases bus m hns with h | h | ⟨m₀, -, hm, -, -, -, hd, h⟩ <;> rw [h, finish_dev] <;>
      apply hcyc
    · simp only [enterInterrupt]
      split <;> split <;> simp [switchMode, hu, hP, hack]
    · simp [userFault, switchMode, hu, hP]
    · exact execute_dev bus P hread hwrite hin hout hcli hclo m₀ (hm ▸ hu) (hd ▸ hP)
  · simpa [cycle, hns] using hP
end dev
end Machine

/-! ## The reference devices -/

namespace Devices

/-- The kernel's static RAM cells, as block ‖ offset (§3.3): the blocks of
banks 56–63, which are blocks 56–63, and the private common cells
`0x76`–`0x7F` in block 0. -/
def KernelCell (blk : BitVec 6) (off : BitVec 7) : Prop := 56 ≤ blk ∨ (blk = 0 ∧ 0x76 ≤ off)

/-- `d` keeps what the kernel owns in `d₀`: its static RAM cells, bank 255's
block of the extended RAM (block `0x7E`), the flash and the tick period. -/
def Kept (d₀ d : Devices) : Prop :=
  (∀ blk off, KernelCell blk off → d.sram.read (blk ++ off) = d₀.sram.read (blk ++ off)) ∧
  (∀ off : BitVec 7, d.xram.read (0x7E#7 ++ off) = d₀.xram.read (0x7E#7 ++ off)) ∧
  d.flash = d₀.flash ∧ d.tickPeriod = d₀.tickPeriod

theorem Kept.trans {d₀ d₁ d₂ : Devices} (h₁ : Kept d₀ d₁) (h₂ : Kept d₁ d₂) : Kept d₀ d₂ :=
  ⟨fun b o hk => (h₂.1 b o hk).trans (h₁.1 b o hk), fun o => (h₂.2.1 o).trans (h₁.2.1 o),
   h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

/-- A change that leaves the four parts alone keeps them. -/
theorem kept_of {d₀ d : Devices} (h : Kept d₀ d) (d' : Devices) (hs : d'.sram = d.sram)
    (hx : d'.xram = d.xram) (hf : d'.flash = d.flash) (ht : d'.tickPeriod = d.tickPeriod) :
    Kept d₀ d' := by
  rw [Kept, hs, hx, hf, ht]; exact h

theorem registerRead_parts (d : Devices) (reg : BitVec 7) :
    (registerRead d reg).2.sram = d.sram ∧ (registerRead d reg).2.xram = d.xram ∧
    (registerRead d reg).2.flash = d.flash ∧ (registerRead d reg).2.tickPeriod = d.tickPeriod := by
  unfold registerRead
  split
  · simp
  · split <;> simp

theorem ramRead_parts (d : Devices) (bank a : Byte) :
    (ramRead d bank a).2.sram = d.sram ∧ (ramRead d bank a).2.xram = d.xram ∧
    (ramRead d bank a).2.flash = d.flash ∧ (ramRead d bank a).2.tickPeriod = d.tickPeriod := by
  unfold ramRead
  repeat' split
  all_goals first | exact registerRead_parts _ _ | simp

theorem registerWrite_parts (d : Devices) (reg : BitVec 7) (v : Byte) (h : reg ≠ 0x2A) :
    (registerWrite d reg v).sram = d.sram ∧ (registerWrite d reg v).xram = d.xram ∧
    (registerWrite d reg v).flash = d.flash ∧
    (registerWrite d reg v).tickPeriod = d.tickPeriod := by
  have h' : reg.toNat ≠ 0x2A := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  unfold registerWrite
  split
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | (exfalso; apply h'; assumption)

/-- The low banks user mode may use have windows outside the kernel's
blocks and outside the common area. -/
theorem user_block : ∀ bank : Byte, bank < 64 → bank ≠ 1 → ¬ (56 ≤ bank ∧ bank ≤ 63) →
    ¬ 56 ≤ (bank ^^^ 1).setWidth 6 ∧ (bank ^^^ 1).setWidth 6 ≠ 0 := by
  decide +kernel

/-- The high banks user mode may use have windows outside bank 255's. -/
theorem user_xblock : ∀ bank : Byte, 128 ≤ bank → bank ≠ 255 → (bank ^^^ 1).setWidth 7 ≠ 0x7E := by
  decide +kernel

/-- A write at offset `off` of block `b`, where `b` is block 0 and `off`
is below `0x76`, misses every kernel cell. -/
theorem common_ne {b : BitVec 6} {off : BitVec 7} (hb : b = 0) (h : off < 0x76) (blk : BitVec 6)
    (o : BitVec 7) (hk : KernelCell blk o) : (b ++ off) ≠ blk ++ o := by
  subst hb
  rcases hk with hk | ⟨rfl, hk⟩
  · exact append_ne_high (by intro e; subst e; exact absurd hk (by decide))
  · exact append_ne_low (by bv_omega)

/-- What a write `userRam` allows says about the bank and the address. -/
theorem userRam_write {bank a : Byte} (hu : Machine.userRam bank a true = true) :
    (a < 128 → a < 0x76) ∧ (¬ a < 128 → bank = 1 → a < 0xF6) ∧
    (¬ a < 128 → bank ≠ 1 → ¬ (56 ≤ bank ∧ bank ≤ 63) ∧ bank ≠ 255 ∧ (bank = 127 → a ≠ 0xAA)) := by
  unfold Machine.userRam at hu
  simp at hu
  refine ⟨fun h1 => ?_, fun h1 hb => ?_, fun h1 hb => ?_⟩
  · simpa [show a < 128#8 from h1] using hu
  · simpa [show ¬ a < 128#8 from h1, hb] using hu
  · simp only [show ¬ a < 128#8 from h1, show ¬ bank = 1#8 from hb, ↓reduceIte] at hu
    refine ⟨fun ⟨h5, h6⟩ => ?_, hu.1.2, fun h7 => ?_⟩
    · rcases hu.1.1 with h' | h' <;> bv_omega
    · rcases hu.2 with h' | h'
      · exact absurd h7 h'
      · exact h'.1

theorem ramWrite_kept (d : Devices) (bank a v : Byte) (hu : Machine.userRam bank a true = true) :
    Kept d (ramWrite d bank a v) := by
  obtain ⟨f1, f2, f3⟩ := userRam_write hu
  unfold ramWrite
  dsimp only
  split
  · rename_i h1
    exact ⟨fun blk o hk => Mem.read_write_ne _ _
      (common_ne rfl (by have := f1 h1; bv_omega) blk o hk), fun _ => rfl, rfl, rfl⟩
  rename_i h1
  split
  · rename_i h2
    by_cases hb1 : bank = 1
    · exact ⟨fun blk o hk => Mem.read_write_ne _ _
        (common_ne (by rw [hb1]; decide) (by have := f2 h1 hb1; bv_omega) blk o hk),
        fun _ => rfl, rfl, rfl⟩
    obtain ⟨n56, n0⟩ := user_block bank h2 hb1 (f3 h1 hb1).1
    refine ⟨fun blk o hk' => Mem.read_write_ne _ _ ?_, fun _ => rfl, rfl, rfl⟩
    rcases hk' with hk' | ⟨rfl, -⟩
    · exact append_ne_high (by intro e; rw [e] at n56; exact n56 hk')
    · exact append_ne_high n0
  split
  · rename_i h3
    have nx := user_xblock bank h3 (f3 h1 (by intro e; subst e; exact absurd h3 (by decide))).2.1
    exact ⟨fun _ _ _ => rfl, fun o => Mem.read_write_ne _ _ (append_ne_high nx), rfl, rfl⟩
  split
  · exact ⟨fun _ _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  split
  · rename_i h5
    have hb1 : bank ≠ 1 := by intro e; subst e; exact absurd h5 (by decide)
    have hr : a.setWidth 7 ≠ 0x2A := by
      intro e
      exact (f3 h1 hb1).2.2 h5 (by bv_omega)
    obtain ⟨e1, e2, e3, e4⟩ := registerWrite_parts d (a.setWidth 7) v hr
    exact ⟨fun _ _ _ => by rw [e1], fun _ => by rw [e2], e3, e4⟩
  · exact ⟨fun _ _ _ => rfl, fun _ => rfl, rfl, rfl⟩
theorem take_parts (d : Devices) :
    (take d).sram = d.sram ∧ (take d).xram = d.xram ∧ (take d).flash = d.flash ∧
    (take d).tickPeriod = d.tickPeriod := by
  unfold take; split <;> simp

theorem displayCycle_parts (d : Devices) :
    (displayCycle d).sram = d.sram ∧ (displayCycle d).xram = d.xram ∧
    (displayCycle d).flash = d.flash ∧ (displayCycle d).tickPeriod = d.tickPeriod := by
  unfold displayCycle
  dsimp only
  have t1 := take_parts d
  split <;> split <;> (try split) <;>
    simp_all [take_parts]

theorem cycle_parts (d : Devices) :
    (cycle d).sram = d.sram ∧ (cycle d).xram = d.xram ∧ (cycle d).flash = d.flash ∧
    (cycle d).tickPeriod = d.tickPeriod := by
  have := displayCycle_parts d
  unfold cycle; dsimp only; split <;> simp [this]

/-- On the reference devices, whatever their interrupt line does (`irq`),
no cycle in user mode changes the kernel's static RAM cells (banks 56–63
and the private common cells), bank 255, the flash, or the tick period. -/
theorem user_kernel_ram_irq (irq : Devices → Bool) (m : Machine Devices) (hu : m.mode = true) :
    Kept m.dev (m.cycle { bus with irqRequested := irq }).dev := by
  apply Machine.user_dev { bus with irqRequested := irq } (Kept m.dev)
  · intro d bank a _ hk
    obtain ⟨e1, e2, e3, e4⟩ := ramRead_parts d bank a
    exact kept_of hk _ e1 e2 e3 e4
  · intro d bank a v hw hk
    exact hk.trans (ramWrite_kept d bank a v hw)
  · intro d v d' h hk
    simp only [bus] at h
    cases hq : d.inQ[0]? <;> simp [hq] at h
    obtain ⟨-, rfl⟩ := h
    exact kept_of hk _ rfl rfl rfl rfl
  · intro d v d' h hk
    simp only [bus] at h
    split at h <;> simp at h
    subst h
    exact kept_of hk _ rfl rfl rfl rfl
  · intro d hk; exact kept_of hk _ rfl rfl rfl rfl
  · intro d hk; exact kept_of hk _ rfl rfl rfl rfl
  · exact hu
  · exact ⟨fun _ _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  · intro d hk; exact kept_of hk _ rfl rfl rfl rfl
  · intro d hk
    obtain ⟨e1, e2, e3, e4⟩ := cycle_parts d
    exact kept_of hk _ e1 e2 e3 e4

/-- On the reference devices, no cycle in user mode changes the kernel's
static RAM cells (banks 56–63 and the private common cells), bank 255, the
flash, or the tick period. -/
theorem user_kernel_ram (m : Machine Devices) (hu : m.mode = true) :
    Kept m.dev (m.cycle bus).dev :=
  user_kernel_ram_irq bus.irqRequested m hu

end Devices
