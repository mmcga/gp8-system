import Gp8.Ticks

/-!
# Ticks are invisible to the kernel's own code

A tick that interrupts the kernel returns to it with its registers and its
RAM as they were, apart from the tick's cells (`tick_kernel`). This file
shows that one instruction of the kernel's code then does what it would have
done with no tick, as long as it does not look at what a tick changes.

* `Sim m m'`: `m'` is `m` as a tick may leave it: the same registers, the
  same stacks (the kernel stack below its pointer), the same code, and the
  same RAM, flash and tick period (`DevSim`), apart from bank 255's tick
  cells; IMODE, SSEL, SPAGE, the `PLL` latch, IR, the instruction count,
  the stack above its pointer and the devices' other state may differ.
* `Pure m`: the instruction `m` fetches next does not look at those: it is
  not `INP`, `OUT`, `OFU`, `CLI`, `CLO`, `IEM`, `RTI`, `PPC`, `SPM` or
  `SER`, and it reads no device register and no tick cell.
* `sim_execute`: in kernel mode, executing a pure instruction from `e` and
  from `e` with what a tick may change replaced (`ticked`) gives related
  states. `KernelRuns.lean` builds whole runs from it.
-/

namespace Devices

open Machine

/-- An offset in bank 255's block that is one of the tick's cells. -/
def TickOff (off : BitVec 7) : Prop := (off.setWidth 8 ||| 0x80) ∈ tickCells

instance (off : BitVec 7) : Decidable (TickOff off) := by unfold TickOff; infer_instance

/-- Device states alike in everything a pure instruction reads. -/
def DevSim (d d' : Devices) : Prop :=
  d'.sram = d.sram ∧ d'.fb = d.fb ∧ d'.flash = d.flash ∧ d'.tickPeriod = d.tickPeriod ∧
  ∀ (blk off : BitVec 7), ¬ (blk = 0x7E ∧ TickOff off) →
    d'.xram.read (blk ++ off) = d.xram.read (blk ++ off)

/-- A RAM address a pure instruction may read. -/
def OkAddr (bank a : Byte) : Prop := a < 0x80 ∨ (bank ≠ 127 ∧ ¬ (bank = 255 ∧ a ∈ tickCells))

instance (bank a : Byte) : Decidable (OkAddr bank a) := by unfold OkAddr; infer_instance

/-- The opcodes a pure instruction may have. -/
def PureOp (op : Byte) : Prop :=
  op ≠ Op.inp.byte ∧ op ≠ Op.out.byte ∧ op ≠ Op.iem.byte ∧ op ≠ Op.ofu.byte ∧
  op ≠ Op.cli.byte ∧ op ≠ Op.clo.byte ∧ op ≠ Op.rti.byte ∧ op ≠ Op.ppc.byte ∧
  op ≠ Op.spm.byte ∧ op ≠ Op.ser.byte

/-- The instruction `m` fetches next is pure. -/
def Pure (m : Machine Devices) : Prop :=
  let op := m.code.read m.pc
  PureOp op ∧ (op = Op.ldr.byte → OkAddr m.bank (m.code.read (m.pc + 1))) ∧
    (op = Op.rdx.byte → OkAddr m.bank m.x) ∧ (op = Op.rea.byte → OkAddr m.bank m.y)

/-- `m'` is `m` as a tick may leave it. -/
structure Sim (m m' : Machine Devices) : Prop where
  a : m'.a = m.a
  b : m'.b = m.b
  sel : m'.sel = m.sel
  pc : m'.pc = m.pc
  sp : m'.sp = m.sp
  bank : m'.bank = m.bank
  page : m'.page = m.page
  state : m'.state = m.state
  fault : m'.fault = m.fault
  wait : m'.wait = m.wait
  spw : m'.spw = m.spw
  write : m'.write = m.write
  code : m'.code = m.code
  mode : m'.mode = m.mode
  osp : m'.osp = m.osp
  smode : m'.smode = m.smode
  epc : m'.epc = m.epc
  faddr : m'.faddr = m.faddr
  cause : m'.cause = m.cause
  kstack : ∀ i, i < ksp m → (kstack m').read i = (kstack m).read i
  ustack : (if m.mode then m'.stack else m'.ostack) = (if m.mode then m.stack else m.ostack)
  dev : DevSim m.dev m'.dev

/-- The instruction in IR, about to execute, is pure. -/
def PureE (e : Machine Devices) : Prop :=
  PureOp e.ir ∧ (e.ir = Op.ldr.byte → OkAddr e.bank (e.code.read e.pc)) ∧
    (e.ir = Op.rdx.byte → OkAddr e.bank e.x) ∧ (e.ir = Op.rea.byte → OkAddr e.bank e.y)

/-- A write at the same place, of the same value, keeps related memories
related. -/
theorem read_write_both {w : Nat} {m m' : Mem w} (a b : BitVec w) (v : Byte)
    (h : a ≠ b → m'.read b = m.read b) : (m'.write a v).read b = (m.write a v).read b := by
  by_cases e : a = b
  · subst e; simp
  · rw [Mem.read_write_ne _ _ e, Mem.read_write_ne _ _ e]; exact h e

theorem registerWrite_sim {d d' : Devices} (hd : DevSim d d') (reg : BitVec 7) (v : Byte) :
    DevSim (registerWrite d reg v) (registerWrite d' reg v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  unfold registerWrite
  split
  · dsimp only; split <;> exact ⟨h1, h2, h3, h4, h5⟩
  · split <;> first
      | exact ⟨h1, h2, h3, h4, h5⟩
      | exact ⟨h1, rfl, h3, h4, h5⟩
      | exact ⟨h1, h2, h3, rfl, h5⟩

theorem ramWrite_sim {d d' : Devices} (hd : DevSim d d') (bank a v : Byte) :
    DevSim (ramWrite d bank a v) (ramWrite d' bank a v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  unfold ramWrite
  dsimp only
  split
  · exact ⟨by rw [h1], h2, h3, h4, h5⟩
  · split
    · exact ⟨by rw [h1], h2, h3, h4, h5⟩
    · split
      · refine ⟨h1, h2, h3, h4, fun blk off hn => ?_⟩
        exact read_write_both _ _ _ (fun _ => h5 blk off hn)
      · split
        · exact ⟨h1, by rw [h2], h3, h4, h5⟩
        · split
          · exact registerWrite_sim ⟨h1, h2, h3, h4, h5⟩ _ _
          · exact ⟨h1, h2, h3, h4, h5⟩

theorem cycle_sim {d d' : Devices} (hd : DevSim d d') : DevSim (cycle d) (cycle d') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  obtain ⟨a1, a2, a3, a4⟩ := cycle_parts d
  obtain ⟨b1, b2, b3, b4⟩ := cycle_parts d'
  refine ⟨by rw [a1, b1, h1], by rw [Ustart.cycle_fb, Ustart.cycle_fb, h2], by rw [a3, b3, h3],
    by rw [a4, b4, h4], fun blk off hn => by rw [a2, b2]; exact h5 blk off hn⟩

theorem bank255 : ∀ b : Byte, 128 ≤ b → (b ^^^ 1).setWidth 7 = 0x7E#7 → b = 255 := by decide

theorem tickOff_cell : ∀ a : Byte, 128 ≤ a → TickOff (a.setWidth 7) → a ∈ tickCells := by decide

/-- Bank 255's tick cells and the device registers are the only RAM a
related state may read differently. -/
theorem ramRead_sim {d d' : Devices} (hd : DevSim d d') (bank a : Byte) (h : OkAddr bank a) :
    (ramRead d' bank a).1 = (ramRead d bank a).1 ∧
      DevSim (ramRead d bank a).2 (ramRead d' bank a).2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have hd : DevSim d d' := ⟨h1, h2, h3, h4, h5⟩
  unfold ramRead
  dsimp only
  by_cases ha : a < 0x80
  · simp only [ha, ite_true]; exact ⟨by rw [h1], hd⟩
  · simp only [ha, ite_false]
    by_cases hb : bank < 64
    · simp only [hb, ite_true]; exact ⟨by rw [h1], hd⟩
    · simp only [hb, ite_false]
      by_cases hc : 128 ≤ bank
      · simp only [hc, ite_true]
        refine ⟨?_, hd⟩
        apply h5
        rintro ⟨e1, e2⟩
        rcases h with h | ⟨_, h255⟩
        · exact ha h
        · have hb255 := bank255 bank hc e1
          exact h255 ⟨hb255, tickOff_cell a (by bv_omega) e2⟩
      · simp only [hc, ite_false]
        by_cases hf : bank < 72
        · simp only [hf, ite_true]; exact ⟨by rw [h2], hd⟩
        · simp only [hf, ite_false]
          by_cases h127 : bank = 127
          · rcases h with h | ⟨h, _⟩
            · exact absurd h ha
            · exact absurd h127 h
          · simp only [h127, ite_false]; exact ⟨trivial, hd⟩

/-- A read of an address a pure instruction may read changes no device. -/
theorem ramRead_snd_ok (d : Devices) (bank a : Byte) (h : OkAddr bank a) :
    (ramRead d bank a).2 = d := by
  unfold ramRead
  dsimp only
  repeat' split
  all_goals first | rfl | (rcases h with h | ⟨h, _⟩ <;> first | (exfalso; bv_omega) | simp_all)

theorem ramRead_ok (m : Machine Devices) (a : Byte) (h : OkAddr m.bank a) :
    m.ramRead bus a = ((Devices.ramRead m.dev m.bank a).1, m) := by
  unfold Machine.ramRead
  simp only [bus]
  rw [show Devices.ramRead m.dev m.bank a = ((Devices.ramRead m.dev m.bank a).1, m.dev) from
    Prod.ext rfl (ramRead_snd_ok _ _ _ h)]

/-- `e` with what a tick may change replaced. -/
def ticked (e : Machine Devices) (d' : Devices) (i' s' : Bool) (p' : BitVec 3) (l' : Byte)
    (n' : Nat) (st' : Mem 13) : Machine Devices :=
  { e with
    dev := d'
    imode := i'
    ssel := s'
    spage := p'
    lat := l'
    instructions := n'
    stack := st' }

set_option maxHeartbeats 8000000 in
/-- **One pure instruction keeps related states related**, in kernel mode. -/
theorem sim_execute (e : Machine Devices) (d' : Devices) (i' s' : Bool) (p' : BitVec 3)
    (l' : Byte) (n' : Nat) (st' : Mem 13) (hk : e.mode = false)
    (hst : ∀ i, i < e.sp → st'.read i = e.stack.read i) (hd : DevSim e.dev d') (hp : PureE e) :
    Sim (execute bus e) (execute bus (ticked e d' i' s' p' l' n' st')) := by
  obtain ⟨hop, hldr, hrdx, hrea⟩ := hp
  have ws : ∀ b a v, DevSim (bus.ramWrite e.dev b a v) (bus.ramWrite d' b a v) :=
    fun b a v => ramWrite_sim hd b a v
  have rv : ∀ a, OkAddr e.bank a →
      (Devices.ramRead d' e.bank a).1 = (Devices.ramRead e.dev e.bank a).1 :=
    fun a h => (ramRead_sim hd e.bank a h).1
  have fr : ∀ a, bus.flashRead d' a = bus.flashRead e.dev a := fun a => by
    simp [bus, hd.2.2.1]
  have ks1 : ∀ v i, ¬ e.sp = 8191#13 → i < e.sp + 1#13 →
      (st'.write e.sp v).read i = (e.stack.write e.sp v).read i := fun v i h1 h2 =>
    read_write_both _ _ _ (fun hne => hst i (by bv_omega))
  have ks4 : ∀ v w i, ¬ 8189#13 < e.sp → i < e.sp + 2#13 →
      ((st'.write e.sp v).write (e.sp + 1#13) w).read i =
        ((e.stack.write e.sp v).write (e.sp + 1#13) w).read i := fun v w i h1 h2 =>
    read_write_both _ _ _ (fun hne => read_write_both _ _ _ (fun hne' => hst i (by bv_omega)))
  have ks2 : ¬ e.sp = 0#13 → st'.read (e.sp - 1#13) = e.stack.read (e.sp - 1#13) :=
    fun h => hst _ (by bv_omega)
  have ks3 : ∀ i, ¬ e.sp = 0#13 → i < e.sp - 1#13 → st'.read i = e.stack.read i :=
    fun i h1 h2 => hst i (by bv_omega)
  have ks5 : ∀ i, ¬ e.sp < 2#13 → i < e.sp - 2#13 → st'.read i = e.stack.read i :=
    fun i h1 h2 => hst i (by bv_omega)
  have hrdx2 : e.ir = Op.rdx.byte → OkAddr e.bank (if e.sel then e.b else e.a) := hrdx
  have hrea2 : e.ir = Op.rea.byte → OkAddr e.bank (if e.sel then e.a else e.b) := hrea
  clear hrdx hrea
  unfold execute ticked
  dsimp only
  cases hsel : e.sel <;> simp only [hsel, Bool.false_eq_true, ite_true, ite_false] at hrdx2 hrea2 <;>
  cases hdec : decode e.ir with
  | none =>
    simp only [raise, raiseAt, hk, Bool.false_eq_true, ite_false]
    constructor <;> simp_all [kstack, ksp]
  | some op =>
    have hir := byte_of_decode hdec
    cases op <;>
      simp [hir, hsel, PureOp, raise, raiseAt, userFault, switchMode, stall, withOperand, ramLoad,
        ramOk, jumpBy, ramRead_ok, getSys, setSys, setX, setY, x, y, flashWrite, hk] at hop hrdx2 hrea2 ⊢ <;>
      (repeat' split) <;>
      (try (constructor <;> simp_all [kstack, ksp, ramRead_ok]))

end Devices
