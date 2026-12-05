import Gp8.FlashCalls

/-!
# The short calls: `k_fread`, `k_version`, `k_kbhit`, `k_getc`

From each call's slot to the program, on the reference devices with the
tick held off: what it returns, and that it changes nothing else but the
common cells it names. The entry has pushed the return to `u_rte`
(`entry_end`); the call's `RET` takes it and the `RTE` returns to the
program. `make test` checks the byte copies.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

section exec
variable (m : Machine σ)
theorem exec_iem (h : m.ir = Op.iem.byte) :
    execute bus m = m.setX (Byte.ofBool (bus.inputEmpty m.dev)) := by simp [execute, h]
end exec

end Machine

namespace Devices

open Machine

theorem q_inputEmpty (d : Devices) : quiet.inputEmpty d = d.inQ.isEmpty := rfl
theorem q_exec_inp (m : Machine Devices) (b : Byte) (h : m.ir = Op.inp.byte)
    (hq : m.dev.inQ[0]? = some b) :
    execute quiet m =
      { m.setX b with wait := false,
                      dev := { m.dev with inQ := m.dev.inQ.extract 1 m.dev.inQ.size } } := by
  simp [execute, h, quiet, bus, hq]

/-- After a write, an SRAM cell other than those written reads as before. -/
macro "frame_close" : tactic => `(tactic|
  (intros; repeat (rw [Mem.read_write_ne _ _ (fun e => by simp_all)])))

theorem take_inQ (d : Devices) : (take d).inQ = d.inQ := by
  unfold take; split <;> rfl

theorem displayCycle_inQ (d : Devices) : (displayCycle d).inQ = d.inQ := by
  unfold displayCycle
  dsimp only
  split <;> split <;> (try split) <;> simp [take_inQ]

theorem q_cycle_inQ (d : Devices) : (quiet.cycle d).inQ = d.inQ := by
  show (cycle d).inQ = _
  unfold cycle; dsimp only; split <;> simp [displayCycle_inQ]

macro "short_run" : tactic => `(tactic|
  simp (config := { maxSteps := 8000000, decide := true }) [run, cycle_noirq, cycle_exec,
    exec_sel, exec_clr, exec_ldr, exec_ldx, exec_ldy, exec_wri, exec_gbk, exec_sbk,
    Machine.Ustart.exec_spg, exec_equ, exec_jnz, exec_jz, exec_pll, exec_ppc, exec_psh, exec_pop,
    exec_gto, exec_rte, exec_inc, exec_lpm, exec_bts, exec_xch, exec_ltu, exec_iem, q_exec_inp,
    q_inputEmpty, q_cycle_inQ, Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, switchMode,
    q_cycle_sram, q_cycle_flash, q_read, q_ramRead, q_write_sram, q_write_other, q_cycle_xram,
    q_cycle_fb, *])

/-- `k_fread`'s slot (`JP sys_fread`) and body, to its last `RET`. -/
def frslotAddr : Word := 0x0060
def frslotCode : List Byte := [Op.ldy.byte, 0xD9, Op.ldx.byte, 0x08, Op.gto.byte]
def freadAddr : Word := 0x08D9
def freadCode : List Byte :=
  [Op.gbk.byte, Op.ldy.byte, 0x76, Op.wri.byte, Op.ldx.byte, 0x3F, Op.sbk.byte, Op.clr.byte,
   Op.spg.byte, Op.ldr.byte, 0x71, Op.ldy.byte, 0x07, Op.xch.byte, Op.ltu.byte, Op.ldy.byte,
   0x11, Op.jz.byte, Op.ldx.byte, 0xFF, Op.ldy.byte, 0x71, Op.wri.byte, Op.ldx.byte, 0x00,
   Op.ldy.byte, 0x70, Op.wri.byte, Op.ldr.byte, 0x76, Op.sbk.byte, Op.ldr.byte, 0x70,
   Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x71, Op.spg.byte, Op.sel.byte, Op.ldr.byte, 0x72,
   Op.sel.byte, Op.ldr.byte, 0x73, Op.lpm.byte, Op.ldy.byte, 0x70, Op.wri.byte, Op.clr.byte,
   Op.spg.byte, Op.ldr.byte, 0x76, Op.sbk.byte, Op.ldr.byte, 0x70, Op.pll.byte, Op.ppc.byte]

/-- `k_version`'s slot and body. -/
def verslotAddr : Word := 0x0078
def verslotCode : List Byte := [Op.ldy.byte, 0x98, Op.ldx.byte, 0x09, Op.gto.byte]
def versionAddr : Word := 0x0998
def versionCode : List Byte :=
  [Op.clr.byte, Op.spg.byte, Op.ldx.byte, 0xAB, Op.ldy.byte, 0x72, Op.wri.byte, Op.ldx.byte,
   0x09, Op.ldy.byte, 0x73, Op.wri.byte, Op.ldx.byte, 0x21, Op.ldy.byte, 0x70, Op.wri.byte,
   Op.pll.byte, Op.ppc.byte]

/-- `k_kbhit`'s slot and body. -/
def kbslotAddr : Word := 0x0028
def kbslotCode : List Byte := [Op.ldy.byte, 0x8E, Op.ldx.byte, 0x09, Op.gto.byte]
def kbhitAddr : Word := 0x098E
def kbhitCode : List Byte :=
  [Op.clr.byte, Op.spg.byte, Op.iem.byte, Op.inc.byte, Op.bts.byte, Op.ldy.byte, 0x70,
   Op.wri.byte, Op.pll.byte, Op.ppc.byte]

/-- `k_getc`, in its slot. -/
def getcAddr : Word := 0x0020
def getcCode : List Byte :=
  [Op.clr.byte, Op.spg.byte, Op.inp.byte, Op.ldy.byte, 0x70, Op.wri.byte, Op.pll.byte,
   Op.ppc.byte]

/-- What every call here starts from: kernel mode at the slot, the entry's
return to `u_rte` on the stack. -/
structure AtSlot (m : Machine Devices) (slot : Word) : Prop where
  kernel : m.mode = false
  fetch : m.state = .fetch
  pc : m.pc = slot
  rte : m.code.read 0x00D3 = Op.rte.byte
  ret0 : m.stack.read (m.sp - 2) = 0x00
  ret1 : m.stack.read (m.sp - 1) = 0xD3
  low : 2 ≤ m.sp.toNat
  room : m.sp.toNat ≤ 8189

/-- Every call here returns as `fwrite_call` does: to `EPC`, in the mode
`SMODE` saved, in state FETCH, with the code unchanged. -/
def Returned (m m' : Machine Devices) : Prop :=
  m'.pc = m.epc ∧ m'.mode = m.smode ∧ m'.state = .fetch ∧ m'.code = m.code ∧
    m'.dev.flash = m.dev.flash ∧ m'.dev.xram = m.dev.xram ∧ m'.dev.fb = m.dev.fb

set_option maxHeartbeats 16000000 in
/-- **`k_version`**: `K_A` = `K_VERSION` (`0x21`) and `K_P` the address of
the name string (`0x09AB`); no other SRAM cell changes (SRAM cells 112,
114, 115 are `K_A`, `K_P`, `K_P+1`). -/
theorem version_call (m : Machine Devices) (h : AtSlot m verslotAddr)
    (hslot : CodeAt m.code verslotAddr verslotCode) (hcode : CodeAt m.code versionAddr versionCode) :
    ∃ n, let m' := run quiet n m
      Returned m m' ∧ m'.bank = m.bank ∧ m'.page = 0 ∧
      m'.dev.sram.read 112 = 0x21 ∧ m'.dev.sram.read 114 = 0xAB ∧ m'.dev.sram.read 115 = 0x09 ∧
      (∀ i : BitVec 13, i ≠ 112 → i ≠ 114 → i ≠ 115 → m'.dev.sram.read i = m.dev.sram.read i) := by
  simp only [CodeAt, verslotCode, verslotAddr, versionCode, versionAddr] at hslot hcode
  simp at hslot hcode
  obtain ⟨hk, hs, hpc, hrte, hret0, hret1, hsp, hroom⟩ := h
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have s3 : m.sp ≠ 0 := by bv_omega
  have s5 : m.sp - 1 ≠ 0 := by bv_omega
  have e2 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  simp only [ne_eq] at s3 s5
  simp at s3 s5 e2 hret0 hret1 hrte
  simp only [verslotAddr] at hpc
  simp at hpc
  refine ⟨17, ?_⟩
  cases hsel : m.sel <;> cases hsm : m.smode <;> simp only [Returned] <;> short_run <;> frame_close

set_option maxHeartbeats 16000000 in
/-- **`k_kbhit`**: `K_A` is 1 if an input byte is waiting, 0 if not; no other
SRAM cell changes. -/
theorem kbhit_call (m : Machine Devices) (h : AtSlot m kbslotAddr)
    (hslot : CodeAt m.code kbslotAddr kbslotCode) (hcode : CodeAt m.code kbhitAddr kbhitCode) :
    ∃ n, let m' := run quiet n m
      Returned m m' ∧ m'.bank = m.bank ∧ m'.page = 0 ∧
      m'.dev.sram.read 112 = (if m.dev.inQ.isEmpty then 0 else 1) ∧
      (∀ i : BitVec 13, i ≠ 112 → m'.dev.sram.read i = m.dev.sram.read i) := by
  simp only [CodeAt, kbslotCode, kbslotAddr, kbhitCode, kbhitAddr] at hslot hcode
  simp at hslot hcode
  obtain ⟨hk, hs, hpc, hrte, hret0, hret1, hsp, hroom⟩ := h
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have s3 : m.sp ≠ 0 := by bv_omega
  have s5 : m.sp - 1 ≠ 0 := by bv_omega
  have e2 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  simp only [ne_eq] at s3 s5
  simp at s3 s5 e2 hret0 hret1 hrte
  simp only [kbslotAddr] at hpc
  simp at hpc
  refine ⟨13, ?_⟩
  cases he : m.dev.inQ.isEmpty <;> cases hsel : m.sel <;> cases hsm : m.smode <;>
    simp only [Returned] <;> short_run <;> frame_close

set_option maxHeartbeats 16000000 in
/-- **`k_getc`**, with an input byte `b` waiting: `K_A` = `b`; no other SRAM
cell changes. (With none waiting, `INP` waits.) -/
theorem getc_call (m : Machine Devices) (b : Byte) (h : AtSlot m getcAddr)
    (hcode : CodeAt m.code getcAddr getcCode) (hb : m.dev.inQ[0]? = some b) :
    ∃ n, let m' := run quiet n m
      Returned m m' ∧ m'.bank = m.bank ∧ m'.page = 0 ∧ m'.dev.sram.read 112 = b ∧
      (∀ i : BitVec 13, i ≠ 112 → m'.dev.sram.read i = m.dev.sram.read i) := by
  simp only [CodeAt, getcCode, getcAddr] at hcode
  simp at hcode
  obtain ⟨hk, hs, hpc, hrte, hret0, hret1, hsp, hroom⟩ := h
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have s3 : m.sp ≠ 0 := by bv_omega
  have s5 : m.sp - 1 ≠ 0 := by bv_omega
  have e2 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  simp only [ne_eq] at s3 s5
  simp at s3 s5 e2 hret0 hret1 hrte
  simp only [getcAddr] at hpc
  simp at hpc
  refine ⟨8, ?_⟩
  cases hsel : m.sel <;> cases hsm : m.smode <;> simp only [Returned] <;> short_run <;> frame_close

set_option maxHeartbeats 16000000 in
/-- **`k_fread`**: for a page `K_B` ≤ 7, `K_A` is the byte at `K_B` : `K_P+1`
: `K_P` (page 0 is read from the code RAM it is copied to); for any other
`K_B`, `K_A` = 0 and `K_B` = `0xFF`. No SRAM cell changes but `K_SAVBANK`
(118), `K_A` (112) and `K_B` (113), and the flash does not change. -/
theorem fread_call (m : Machine Devices) (kB p0 p1 : Byte) (h : AtSlot m frslotAddr)
    (hslot : CodeAt m.code frslotAddr frslotCode) (hcode : CodeAt m.code freadAddr freadCode)
    (hB : m.dev.sram.read 113 = kB) (hP0 : m.dev.sram.read 114 = p0)
    (hP1 : m.dev.sram.read 115 = p1) :
    ∃ n, let m' := run quiet n m
      Returned m m' ∧ m'.bank = m.bank ∧ m'.page = 0 ∧
      (∀ i : BitVec 13, i ≠ 112 → i ≠ 113 → i ≠ 118 → m'.dev.sram.read i = m.dev.sram.read i) ∧
      (kB ≤ 7 → m'.dev.sram.read 112 =
        (if kB.setWidth 3 = 0 then m.code.read (p1 ++ p0)
         else m.dev.flash.read (kB.setWidth 3 ++ p1 ++ p0))) ∧
      (7 < kB → m'.dev.sram.read 112 = 0 ∧ m'.dev.sram.read 113 = 0xFF) := by
  simp only [CodeAt, frslotCode, frslotAddr, freadCode, freadAddr] at hslot hcode
  simp at hslot hcode
  obtain ⟨hk, hs, hpc, hrte, hret0, hret1, hsp, hroom⟩ := h
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have s3 : m.sp ≠ 0 := by bv_omega
  have s5 : m.sp - 1 ≠ 0 := by bv_omega
  have e2 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  simp only [ne_eq] at s3 s5
  simp at s3 s5 e2 hret0 hret1 hrte
  simp only [frslotAddr] at hpc
  simp at hpc hB hP0 hP1
  by_cases h7 : 7#8 < kB
  · have h7' : ¬ kB ≤ 7#8 := by bv_omega
    refine ⟨28, ?_⟩
    cases hsel : m.sel <;> cases hsm : m.smode <;> simp only [Returned] <;> short_run <;>
      frame_close
  · have h7' : kB ≤ 7#8 := by bv_omega
    refine ⟨33, ?_⟩
    cases hsel : m.sel <;> cases hsm : m.smode <;> simp only [Returned] <;> short_run <;>
      frame_close

end Devices
