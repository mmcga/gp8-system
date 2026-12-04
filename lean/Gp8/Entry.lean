import Gp8.Steps

/-!
# The kernel entry, `u_entry` at `0x0080`

A program enters the kernel only through `0x0080` (`SYS` and its faults,
`Protection.lean`) or `0x0008` (the tick). This file is about the first:
the dispatch in `kernel/kernel.asm` that turns `CAUSE` into a place in
the kernel.

`entry`: from `0x0080` in kernel mode, for every `CAUSE`, every value of
`K_CON`, every SEL and every value of the accumulators, the entry's
machine code, as it is in the kernel image, arrives at `entryTarget`: the
fault path, `k_sethook`, the bad-call path, or the slot of a system call
that exists, with the address of its `RTE` pushed for the call's `RET`.
On the way it writes only `K_T0` and the kernel stack: BANK, SEL, EPC,
SMODE and every other common RAM cell, the program's ABI cells among them,
are as they were. `u_rte`: the `RTE` returns to `EPC` in the mode
`SMODE` saved.

The RAM is any bus whose common area (`0x00`-`0x7F`) is plain memory
(`CommonRam`); the reference devices are one (`Devices.commonRam`).
`make test` checks that `entryCode` is the kernel's.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- A bus whose common RAM cells (`0x00`-`0x7F`, the same in every bank)
are plain memory: a read changes nothing and gives what was written last,
and device cycles leave them alone. `val d a` is cell `a` in state `d`. -/
structure CommonRam where
  val : σ → Byte → Byte
  read : ∀ d bank a, a < 0x80 → bus.ramRead d bank a = (val d a, d)
  write_same : ∀ d bank a v, a < 0x80 → val (bus.ramWrite d bank a v) a = v
  write_other : ∀ d bank a a' v, a < 0x80 → a' < 0x80 → a' ≠ a →
    val (bus.ramWrite d bank a v) a' = val d a'
  cycle : ∀ d a, val (bus.cycle d) a = val d a

/-- Where u_entry starts. -/
def entryAddr : Word := 0x0080

/-- u_entry's bytes, `entryAddr` to `u_rte`'s `RTE`. -/
def entryCode : List Byte :=
  [Op.psh.byte, Op.ldy.byte, 0x00, Op.gsr.byte, Op.ldy.byte, 0x7D, Op.wri.byte,
   Op.ldy.byte, 0x80, Op.ltu.byte, Op.ldy.byte, 0x72, Op.jnz.byte, Op.pop.byte,
   Op.ldr.byte, 0x7D, Op.ldy.byte, 0x7F, Op.and.byte, Op.ldy.byte, 0x7D, Op.wri.byte,
   Op.ldy.byte, 0x01, Op.equ.byte, Op.ldy.byte, 0x38, Op.jnz.byte, Op.ldr.byte, 0x7D,
   Op.ldy.byte, 0x10, Op.ltu.byte, Op.ldy.byte, 0x10, Op.jnz.byte, Op.ldr.byte, 0x77,
   Op.ldy.byte, 0x47, Op.jz.byte, Op.ldr.byte, 0x7D, Op.ldy.byte, 0x42, Op.sub.byte,
   Op.ldy.byte, 0x16, Op.ltu.byte, Op.ldy.byte, 0x3C, Op.jz.byte, Op.ldr.byte, 0x7D,
   Op.ldy.byte, 0x02, Op.ltu.byte, Op.ldy.byte, 0x34, Op.jnz.byte, Op.ldx.byte, 0x00,
   Op.psh.byte, Op.ldx.byte, 0xD3, Op.psh.byte, Op.ldr.byte, 0x7D, Op.dbl.byte,
   Op.dbl.byte, Op.dbl.byte, Op.psh.byte, Op.ldr.byte, 0x7D, Op.ldy.byte, 0x40,
   Op.and.byte, Op.shr.byte, Op.shr.byte, Op.sel.byte, Op.pop.byte, Op.sel.byte,
   Op.gto.byte, Op.rte.byte]

/-- The places the entry can go (`kernel/kernel.asm`). -/
def uRte : Word := 0x00D3
def uSethook : Word := 0x00D4
def uBadcall : Word := 0x00F0
def uFault : Word := 0x00FF

/-- The slot of call `n`, as the entry computes it. -/
def slot (n : Byte) : Word := (((n &&& 0x40) >>> 1) >>> 1) ++ (((n <<< 1) <<< 1) <<< 1)

/-- `SYS n` is a call that exists: `n` = 2-15, the core's, or, while the OS
runs (`K_CON` ≠ 0), `n` = `0x42`-`0x57`, the OS's. -/
def IsCall (n con : Byte) : Prop :=
  (2 ≤ n ∧ n < 16) ∨ (16 ≤ n ∧ con ≠ 0 ∧ n - 0x42 < 22)

instance (n con : Byte) : Decidable (IsCall n con) := by unfold IsCall; infer_instance

/-- Where the entry goes for `CAUSE` = `c` with `K_CON` = `con`: a fault
(`c` < `0x80`) to the fault path; `SYS 1` to `k_sethook`; a call that
exists to its slot; any other `SYS` to the bad-call path. -/
def entryTarget (c con : Byte) : Word :=
  if c < 0x80 then uFault
  else if c &&& 0x7F = 1 then uSethook
  else if IsCall (c &&& 0x7F) con then slot (c &&& 0x7F)
  else uBadcall

/-- The slots are where spec/kernel.md §3.1 puts the calls: `8n` for the
core's, `0x1000 + 8(n - 0x40)` for the OS's. -/
theorem slot_core : ∀ n : Byte, n < 16 → (slot n).toNat = n.toNat * 8 := by decide +kernel
theorem slot_os : ∀ n : Byte, 0x42 ≤ n → n < 0x58 →
    (slot n).toNat = 0x1000 + (n.toNat - 0x40) * 8 := by decide +kernel

section fin
variable (m : Machine σ)
@[simp] theorem finish_imode : (finish bus m).imode = m.imode := by simp only [finish]; split <;> rfl
@[simp] theorem finish_smode : (finish bus m).smode = m.smode := by simp only [finish]; split <;> rfl
@[simp] theorem finish_epc : (finish bus m).epc = m.epc := by simp only [finish]; split <;> rfl
@[simp] theorem finish_cause : (finish bus m).cause = m.cause := by simp only [finish]; split <;> rfl
@[simp] theorem finish_faddr : (finish bus m).faddr = m.faddr := by simp only [finish]; split <;> rfl
end fin

section exec
variable (m : Machine σ)
theorem exec_gsr (hk : m.mode = false) (h : m.ir = Op.gsr.byte) :
    execute bus m = m.getSys m.y := by simp [execute, h, hk]
theorem exec_wri (hk : m.mode = false) (h : m.ir = Op.wri.byte) :
    execute bus m = { m with dev := bus.ramWrite m.dev m.bank m.y m.x } := by
  simp [execute, h, ramOk, hk]
theorem exec_and (h : m.ir = Op.and.byte) : execute bus m = m.setX (m.x &&& m.y) := by
  simp [execute, h]
theorem exec_sub (h : m.ir = Op.sub.byte) : execute bus m = m.setX (m.x - m.y) := by
  simp [execute, h]
theorem exec_dbl (h : m.ir = Op.dbl.byte) : execute bus m = m.setX (m.x <<< 1) := by
  simp [execute, h]
theorem exec_shr (h : m.ir = Op.shr.byte) : execute bus m = m.setX (m.x >>> 1) := by
  simp [execute, h]
theorem exec_jnz (h : m.ir = Op.jnz.byte) :
    execute bus m = if m.x ≠ 0 then m.jumpBy m.y else m := by simp [execute, h]
theorem exec_gto (h : m.ir = Op.gto.byte) : execute bus m = { m with pc := m.x ++ m.y } := by
  simp [execute, h]
theorem exec_rte (hk : m.mode = false) (h : m.ir = Op.rte.byte) :
    execute bus m = { m with pc := m.epc }.switchMode m.smode := by simp [execute, h, hk]
end exec

/-- The kernel stack after the entry: X pushed for a fault, the `RTE`'s
address for a call, nothing otherwise. -/
def entrySp (c con : Byte) (sp : BitVec 13) : BitVec 13 :=
  if c < 0x80 then sp + 1
  else if c &&& 0x7F = 1 then sp
  else if IsCall (c &&& 0x7F) con then sp + 2
  else sp

/-- The steps every path needs. -/
macro "entry_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq, exec_sel, exec_add, exec_sub, exec_and, exec_dbl, exec_shr,
    exec_ldr, exec_ldx, exec_ldy, exec_psh, exec_pop, exec_ltu, exec_equ, exec_jz, exec_jnz,
    exec_gsr, exec_wri, exec_gto, getSys, ramRead, x, y, setX, setY, jumpBy,
    entryTarget, entrySp, IsCall, slot, uFault, uSethook, uBadcall, uRte, Byte.ofBool,
    *] <;> intros <;> simp_all)

-- The longest path runs 57 instructions through `simp`.
set_option maxHeartbeats 4000000 in
/-- The entry: from `0x0080`, for every `CAUSE` `c`, `K_CON` `con`, SEL and
accumulators, the kernel's code goes to `entryTarget c con`, with the
kernel stack as `entrySp` says (a call's `RET` returns to `u_rte`), `K_T0`
holding `c` (a fault) or the call's number, and everything else a program
could see or the kernel relies on unchanged: BANK, SEL, EPC, SMODE, the
code, and every other common RAM cell. -/
theorem entry (m : Machine σ) (cr : CommonRam bus) (c con : Byte)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = entryAddr)
    (hcode : CodeAt m.code entryAddr entryCode) (hc : m.cause = c)
    (hcon : cr.val m.dev 0x77 = con) (hroom : m.sp.toNat ≤ 8188) :
    ∃ n, let m' := run bus n m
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
  · exact ⟨9, by cases hsel : m.sel <;> entry_run⟩
  by_cases h1 : c &&& 127#8 = 1#8
  · exact ⟨19, by cases hsel : m.sel <;> entry_run⟩
  generalize hn : c &&& 127#8 = n at h1
  by_cases h16 : n < 16#8
  · have g16 : ¬ 16#8 ≤ n := by bv_omega
    by_cases h2 : n < 2#8
    · have g2 : ¬ 2#8 ≤ n := by bv_omega
      exact ⟨29, by cases hsel : m.sel <;> entry_run⟩
    · have g2 : 2#8 ≤ n := by bv_omega
      exact ⟨47, by cases hsel : m.sel <;> entry_run⟩
  have g16 : 16#8 ≤ n := by bv_omega
  have g2 : 2#8 ≤ n := by bv_omega
  have g2' : ¬ n < 2#8 := by bv_omega
  by_cases hc0 : con = 0#8
  · exact ⟨27, by cases hsel : m.sel <;> entry_run⟩
  by_cases hr : n - 66#8 < 22#8
  · exact ⟨57, by cases hsel : m.sel <;> entry_run⟩
  · have gr : 22#8 ≤ n - 66#8 := by bv_omega
    exact ⟨34, by cases hsel : m.sel <;> entry_run⟩

/-- `u_rte` returns to `EPC`, in the mode `SMODE` holds. -/
theorem u_rte (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = uRte)
    (hcode : m.code.read uRte = Op.rte.byte) :
    let m' := m.cycle bus
    m'.pc = m.epc ∧ m'.mode = m.smode ∧ m'.state = .fetch := by
  have hrte : decode Op.rte.byte = some .rte := decode_byte _
  simp [uRte] at hpc hcode
  rw [cycle_noirq bus m hirq hk hs]
  simp [execute, hpc, hcode, hrte, hk, hs, switchMode]
  split <;> simp_all

end Machine

/-! ## The reference devices' common RAM is plain memory -/

namespace Devices

/-- The SRAM cell of common address `a` (below `0x80`). -/
def common (d : Devices) (a : Byte) : Byte := d.sram.read (0#6 ++ a.setWidth 7)

theorem take_sram (d : Devices) : (take d).sram = d.sram := by
  unfold take; split <;> rfl

theorem displayCycle_sram (d : Devices) : (displayCycle d).sram = d.sram := by
  unfold displayCycle
  simp only []
  by_cases h : d.displayBusy = 0 <;> simp only [h, ite_true, ite_false] <;>
    (repeat' split) <;> simp [take_sram]

theorem cycle_sram (d : Devices) : (cycle d).sram = d.sram := by
  unfold cycle
  simp only []
  split <;> simp [displayCycle_sram]

theorem common_addr {a a' : Byte} (ha : a < 0x80) (ha' : a' < 0x80) (h : a' ≠ a) :
    (0#6 ++ a.setWidth 7 : BitVec 13) ≠ 0#6 ++ a'.setWidth 7 := by
  intro e
  apply h
  have := congrArg BitVec.toNat e
  simp [BitVec.toNat_append, BitVec.toNat_setWidth] at this
  apply BitVec.eq_of_toNat_eq
  have h1 : a.toNat < 128 := by bv_omega
  have h2 : a'.toNat < 128 := by bv_omega
  omega

/-- The reference devices satisfy `CommonRam`, so `entry` holds for them. -/
def commonRam : Machine.CommonRam bus where
  val := common
  read d bank a ha := by
    have h : a < 128#8 := ha
    simp [bus, ramRead, common, h]
  write_same d bank a v ha := by
    have h : a < 128#8 := ha
    simp [bus, ramWrite, common, h]
  write_other d bank a a' v ha ha' hne := by
    have h : a < 128#8 := ha
    simp [bus, ramWrite, common, h, Mem.read_write_ne _ _ (common_addr ha ha' hne)]
  cycle d a := by simp [bus, common, cycle_sram]

end Devices
