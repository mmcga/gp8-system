import Gp8.Isolation
import Gp8.Anchors

/-!
# The raw flash calls, `k_fwrite` and `k_ferase`

From its slot to the program, on the reference devices with the tick held
off: `fwrite_call` programs one byte of flash page 7, `ferase_call` erases
one 4 KiB sector of page 7, and each refuses any other page with `E_RANGE`.
Neither changes a flash byte outside page 7 (pages 0-6 hold the kernel and
the file system), any RAM but its two common cells (`K_SAVBANK`, `K_A`), or
the code. The entry has pushed the return to `u_rte` (`entry_end`); the
call's `RET` takes it and the `RTE` returns to the program.

The erase waits 25000 cycles: `ser_wait` runs them at once, and
`erase_other_page` shows the erase's 4096 writes stay in their page.
`make test` checks that the four byte copies are the kernel's.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

section exec
variable (m : Machine σ)
theorem exec_spm (hk : m.mode = false) (h : m.ir = Op.spm.byte) :
    execute bus m = m.flashWrite bus true := by simp [execute, h, hk]
theorem exec_ser (hk : m.mode = false) (h : m.ir = Op.ser.byte) :
    execute bus m = m.flashWrite bus false := by simp [execute, h, hk]
theorem exec_lpm (hk : m.mode = false) (h : m.ir = Op.lpm.byte) :
    execute bus m = m.setX (if m.page = 0 then m.code.read (m.x ++ m.y)
      else bus.flashRead m.dev (m.page ++ m.x ++ m.y)) := by simp [execute, h, hk]
theorem exec_bts (h : m.ir = Op.bts.byte) : execute bus m = m.setX (m.x &&& 1) := by
  simp [execute, h]
theorem exec_swn (h : m.ir = Op.swn.byte) : execute bus m = m.setX (m.x.rotateLeft 4) := by
  simp [execute, h]
end exec

/-- A cycle in the middle of an instruction, with no interrupt requested. -/
theorem cycle_exec (m : Machine σ) (hirq : ∀ d, bus.irqRequested d = false)
    (hs : m.state = .execute) :
    m.cycle bus = finish bus (execute bus { m with state := .fetch }) := by
  simp [cycle, stopped, interruptDue, hirq, hs]

end Machine

namespace Devices

open Machine

theorem take_busy (d : Devices) : (take d).flashBusy = d.flashBusy := by
  unfold take; split <;> rfl

theorem displayCycle_busy (d : Devices) : (displayCycle d).flashBusy = d.flashBusy := by
  unfold displayCycle
  dsimp only
  split <;> split <;> (try split) <;> simp [take_busy]

theorem q_cycle_busy (d : Devices) : (quiet.cycle d).flashBusy = d.flashBusy - 1 := by
  show (cycle d).flashBusy = _
  unfold cycle; dsimp only; split <;> simp [displayCycle_busy]

theorem q_cycle_sram (d : Devices) : (quiet.cycle d).sram = d.sram := (cycle_parts d).1
theorem q_cycle_xram (d : Devices) : (quiet.cycle d).xram = d.xram := (cycle_parts d).2.1
theorem q_cycle_flash (d : Devices) : (quiet.cycle d).flash = d.flash := (cycle_parts d).2.2.1
theorem q_cycle_fb (d : Devices) : (quiet.cycle d).fb = d.fb := Ustart.cycle_fb d
theorem q_busy (d : Devices) : quiet.flashBusy d = decide (d.flashBusy > 0) := rfl
theorem q_read (d : Devices) (a : BitVec 19) : quiet.flashRead d a = d.flash.read a := rfl
section proj
variable (d : Devices) (a19 : BitVec 19) (b a v : Byte)
theorem q_prog_1 : (quiet.flashProgram d a19 v).1 = (d.flash.read a19 &&& v) := rfl
theorem q_prog_flash :
    (quiet.flashProgram d a19 v).2.flash = d.flash.write a19 (d.flash.read a19 &&& v) := rfl
theorem q_prog_busy : (quiet.flashProgram d a19 v).2.flashBusy = 10 := rfl
theorem q_prog_sram : (quiet.flashProgram d a19 v).2.sram = d.sram := rfl
theorem q_prog_xram : (quiet.flashProgram d a19 v).2.xram = d.xram := rfl
theorem q_prog_fb : (quiet.flashProgram d a19 v).2.fb = d.fb := rfl
theorem q_ramRead (ha : a < 0x80) :
    quiet.ramRead d b a = (d.sram.read (0#6 ++ a.setWidth 7), d) := by
  have h : a < 128#8 := ha
  simp [quiet, bus, ramRead, h]
theorem q_write_sram (ha : a < 0x80) :
    (quiet.ramWrite d b a v).sram = d.sram.write (0#6 ++ a.setWidth 7) v := by
  have h : a < 128#8 := ha
  simp [quiet, bus, ramWrite, h]
theorem q_write_other (ha : a < 0x80) :
    (quiet.ramWrite d b a v).flash = d.flash ∧ (quiet.ramWrite d b a v).flashBusy = d.flashBusy ∧
      (quiet.ramWrite d b a v).xram = d.xram ∧ (quiet.ramWrite d b a v).fb = d.fb := by
  have h : a < 128#8 := ha
  simp [quiet, bus, ramWrite, h]
end proj

theorem read_write_if' {w : Nat} (mem : Mem w) (a b : BitVec w) (v : Byte) :
    (mem.write a v).read b = if a = b then v else mem.read b := by
  by_cases h : a = b
  · subst h; simp
  · simp [h, Mem.read_write_ne _ _ h]

/-- An erase's writes: a run of writes of `0xFF` from `base` leaves every
other byte alone. -/
theorem erase_fold (base x : BitVec 19) : ∀ (n : Nat) (F : Mem 19),
    (∀ i < n, base + BitVec.ofNat 19 i ≠ x) →
    ((List.range n).foldl (fun f i => f.write (base + BitVec.ofNat 19 i) 0xFF) F).read x =
      F.read x := by
  intro n
  induction n with
  | zero => intro F _; rfl
  | succ n ih =>
    intro F h
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Mem.read_write_ne _ _ (h n (by omega))]
    exact ih F (fun i hi => h i (by omega))

theorem sector_low (a : BitVec 19) : (sectorBase a).toNat % 4096 = 0 := by
  have h : sectorBase a &&& 0xFFF#19 = 0 := by
    simp only [sectorBase, BitVec.and_assoc]
    rw [show (~~~(0xFFF : BitVec 19) &&& 0xFFF#19) = 0 from by decide]
    simp
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
  rw [show (4095 : Nat) % 2 ^ 19 = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

theorem sector_page (a : BitVec 19) : sectorBase a >>> 16 = a >>> 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sectorBase, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases h : 16 + i < 19
  · have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl | rfl | rfl <;> simp <;> decide
  · simp [BitVec.getLsbD_of_ge a (16 + i) (by omega)]

/-- An erase stays in its sector's page. -/
theorem erase_page (a x : BitVec 19) (hx : x >>> 16 ≠ a >>> 16) :
    ∀ i < 4096, sectorBase a + BitVec.ofNat 19 i ≠ x := by
  intro i hi e
  apply hx
  rw [← e, ← sector_page a]
  have l := sector_low a
  have b := (sectorBase a).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega


/-- `n` cycles of the devices. -/
def cycles : Nat → Devices → Devices
  | 0, d => d
  | n + 1, d => cycles n (quiet.cycle d)

theorem iter_parts : ∀ (n : Nat) (d : Devices), (cycles n d).sram = d.sram ∧
    (cycles n d).flash = d.flash ∧ (cycles n d).xram = d.xram ∧ (cycles n d).fb = d.fb
  | 0, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, d => by
    obtain ⟨h1, h2, h3, h4⟩ := iter_parts n (quiet.cycle d)
    exact ⟨h1.trans (q_cycle_sram _), h2.trans (q_cycle_flash _), h3.trans (q_cycle_xram _),
      h4.trans (q_cycle_fb _)⟩

theorem iter_sram (n : Nat) (d : Devices) : (cycles n d).sram = d.sram := (iter_parts n d).1
theorem iter_flash (n : Nat) (d : Devices) : (cycles n d).flash = d.flash := (iter_parts n d).2.1
theorem iter_xram (n : Nat) (d : Devices) : (cycles n d).xram = d.xram := (iter_parts n d).2.2.1
theorem iter_fb (n : Nat) (d : Devices) : (cycles n d).fb = d.fb := (iter_parts n d).2.2.2

/-- **The erase's wait.** In the middle of `SER` with the flash busy for
`k` more cycles, the machine waits `k + 1` cycles and finishes the
instruction; meanwhile only the devices run. -/
theorem ser_wait : ∀ (k : Nat) (m : Machine Devices), m.state = .execute → m.spw = true →
    m.ir = Op.ser.byte → m.mode = false → m.dev.flashBusy = k →
    run quiet (k + 1) m =
      { m with spw := false, wait := false, state := State.fetch, dev := cycles (k + 1) m.dev,
               instructions := m.instructions + 1 }
  | 0, m, hs, hw, hi, hk, hb => by
    have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
    simp [run, cycle_exec, exec_ser, Machine.flashWrite, finish, q_busy, cycles, hs, hw, hi, hk, hb,
      hq]
  | k + 1, m, hs, hw, hi, hk, hb => by
    have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
    have c1 : m.cycle quiet = { m with dev := quiet.cycle m.dev } := by
      simp [cycle_exec, exec_ser, Machine.flashWrite, finish, q_busy, hs, hw, hi, hk, hb, hq]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl]
    show run quiet (k + 1) (m.cycle quiet) = _
    rw [c1, ser_wait k { m with dev := quiet.cycle m.dev } hs hw hi hk
      (by simp [q_cycle_busy, hb])]
    rfl

section eproj
variable (d : Devices) (a19 : BitVec 19)
theorem q_erase :
    quiet.flashErase d a19 = { d with flash := eraseSector d.flash a19, flashBusy := 25000 } := rfl
theorem q_erase_sram : (quiet.flashErase d a19).sram = d.sram := by rw [q_erase]
theorem q_erase_xram : (quiet.flashErase d a19).xram = d.xram := by rw [q_erase]
theorem q_erase_fb : (quiet.flashErase d a19).fb = d.fb := by rw [q_erase]
theorem q_erase_busy : (quiet.flashErase d a19).flashBusy = 25000 := by rw [q_erase]
theorem q_erase_flash : (quiet.flashErase d a19).flash = eraseSector d.flash a19 := by rw [q_erase]
end eproj

/-- An erase changes no byte outside the page it is in. -/
theorem erase_other_page (d : Devices) (a x : BitVec 19) (hx : x >>> 16 ≠ a >>> 16) :
    (quiet.flashErase d a).flash.read x = d.flash.read x := by
  rw [q_erase_flash]; exact erase_fold _ x 4096 d.flash (erase_page a x hx)

theorem page7 (p1 p0 : Byte) : (7#3 ++ p1 ++ p0 : BitVec 19) >>> 16 = 7#19 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | h
  · simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    rw [if_neg (by decide), if_neg (by decide)]; decide
  · simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    rw [if_neg (by decide), if_neg (by decide)]; decide
  · simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    rw [if_neg (by decide), if_neg (by decide)]; decide
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (show 19 ≤ 16 + i by omega),
      BitVec.getLsbD_ofNat]
    have : 7 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) h)
    first | exact Nat.testBit_lt_two_pow this | (intro _; exact Nat.testBit_lt_two_pow this) | simp [Nat.testBit_lt_two_pow this]

/-- Where `k_ferase`'s slot is, and its bytes: `JP sys_ferase`. -/
def feslotAddr : Word := 0x0070
def feslotCode : List Byte := [Op.ldy.byte, 0x59, Op.ldx.byte, 0x09, Op.gto.byte]

/-- `sys_ferase`, to its last `RET`. -/
def feraseAddr : Word := 0x0959
def feraseCode : List Byte :=
  [Op.gbk.byte, Op.ldy.byte, 0x76, Op.wri.byte, Op.ldx.byte, 0x3F, Op.sbk.byte, Op.clr.byte,
   Op.spg.byte, Op.ldr.byte, 0x71, Op.ldy.byte, 0x07, Op.equ.byte, Op.ldy.byte, 0x0C,
   Op.jnz.byte, Op.ldx.byte, 0x0F, Op.ldy.byte, 0x70, Op.wri.byte, Op.ldr.byte, 0x76,
   Op.sbk.byte, Op.ldr.byte, 0x70, Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x71, Op.spg.byte,
   Op.sel.byte, Op.ldr.byte, 0x72, Op.sel.byte, Op.ldr.byte, 0x73, Op.ser.byte, Op.clr.byte,
   Op.spg.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0x70, Op.wri.byte, Op.ldr.byte, 0x76,
   Op.sbk.byte, Op.ldr.byte, 0x70, Op.pll.byte, Op.ppc.byte]

/-- Where `k_fwrite`'s slot is, and its bytes: `JP sys_fwrite`. -/
def fwslotAddr : Word := 0x0068
def fwslotCode : List Byte := [Op.ldy.byte, 0x12, Op.ldx.byte, 0x09, Op.gto.byte]

/-- `sys_fwrite`, to its last `RET`. -/
def fwriteAddr : Word := 0x0912
def fwriteCode : List Byte :=
  [Op.gbk.byte, Op.ldy.byte, 0x76, Op.wri.byte, Op.ldx.byte, 0x3F, Op.sbk.byte, Op.clr.byte,
   Op.spg.byte, Op.ldr.byte, 0x71, Op.ldy.byte, 0x07, Op.equ.byte, Op.ldy.byte, 0x0C,
   Op.jnz.byte, Op.ldx.byte, 0x0F, Op.ldy.byte, 0x70, Op.wri.byte, Op.ldr.byte, 0x76,
   Op.sbk.byte, Op.ldr.byte, 0x70, Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x71, Op.spg.byte,
   Op.ldr.byte, 0x70, Op.psh.byte, Op.sel.byte, Op.ldr.byte, 0x72, Op.sel.byte, Op.ldr.byte,
   0x73, Op.spm.byte, Op.sel.byte, Op.ldr.byte, 0x72, Op.sel.byte, Op.ldr.byte, 0x73,
   Op.lpm.byte, Op.psh.byte, Op.ldr.byte, 0x70, Op.sel.byte, Op.pop.byte, Op.sel.byte,
   Op.equ.byte, Op.inc.byte, Op.bts.byte, Op.swn.byte, Op.ldy.byte, 0x70, Op.wri.byte,
   Op.clr.byte, Op.spg.byte, Op.ldr.byte, 0x76, Op.sbk.byte, Op.ldr.byte, 0x70, Op.pll.byte,
   Op.ppc.byte]

/-- The common cell `a`'s SRAM address. -/
abbrev ca (a : Byte) : BitVec 13 := 0#6 ++ a.setWidth 7

macro "call_run" : tactic => `(tactic|
  simp (config := { maxSteps := 8000000, decide := true }) [run, cycle_noirq, cycle_exec,
    exec_sel, exec_clr, exec_ldr, exec_ldx, exec_ldy, exec_wri, exec_gbk, exec_sbk, Machine.Ustart.exec_spg,
    exec_equ, exec_jnz, exec_jz, exec_pll, exec_ppc, exec_psh, exec_pop, exec_gto, exec_rte,
    exec_inc, exec_spm, exec_lpm, exec_bts, exec_swn, Machine.flashWrite, Machine.stall,
    Machine.ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, switchMode,
    q_cycle_busy, q_cycle_sram, q_cycle_flash, q_busy, q_read, q_prog_1, q_prog_flash, q_prog_busy, q_prog_sram, q_prog_xram, q_prog_fb,
    q_ramRead, q_write_sram, q_write_other, q_cycle_xram, q_cycle_fb, exec_ser, q_erase_sram,
    q_erase_xram, q_erase_fb, q_erase_busy, iter_sram, iter_flash, iter_xram, iter_fb, *])

/-- The written byte's result code: `EQU`, `INC`, `BTS`, `SWN`. -/
theorem fw_result (r kA : Byte) :
    BitVec.rotateLeft ((if kA = r then 1#8 else 0#8) + 1#8 &&& 1#8) 4 =
      if r = kA then 0#8 else 16#8 := by
  by_cases h : r = kA
  · subst h; simp
  · have h' : ¬ kA = r := fun e => h e.symm
    simp only [h, h', ite_false]; decide

macro "fw_close" : tactic => `(tactic|
  exact ⟨fun i h1 h2 => by rw [Mem.read_write_ne _ _ (Ne.symm h1), Mem.read_write_ne _ _ (Ne.symm h2)],
    fun a ha => Mem.read_write_ne _ _ (Ne.symm ha), fw_result _ _⟩)

set_option maxHeartbeats 16000000 in
/-- **`k_fwrite`**, from its slot to the program, with the tick held off, on
the reference devices, with writes enabled and no flash write being waited
on. The entry has
left the return to `u_rte` on the kernel stack. The call returns to `EPC` in
the mode `SMODE` saved, with BANK as it was, PAGE 0 and the stack popped.
If `K_B` is 7 it programs the byte at page 7 : `K_P+1` : `K_P` with `K_A`
(flash can only clear bits) and `K_A` is 0 if the byte reads back as `K_A`,
`E_IO` if not; otherwise `K_A` is `E_RANGE` and the flash is unchanged.
No other flash byte changes, no SRAM cell but `K_SAVBANK` and `K_A`, no
extended RAM or frame buffer, and not the code. -/
theorem fwrite_call (m : Machine Devices) (kA kB p0 p1 : Byte)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = fwslotAddr)
    (hslot : CodeAt m.code fwslotAddr fwslotCode) (hcode : CodeAt m.code fwriteAddr fwriteCode)
    (hrte : m.code.read 0x00D3 = Op.rte.byte)
    (hret0 : m.stack.read (m.sp - 2) = 0x00) (hret1 : m.stack.read (m.sp - 1) = 0xD3)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8189)
    (hw : m.write = true) (hspw : m.spw = false)
    (hA : m.dev.sram.read (ca 0x70) = kA) (hB : m.dev.sram.read (ca 0x71) = kB)
    (hP0 : m.dev.sram.read (ca 0x72) = p0) (hP1 : m.dev.sram.read (ca 0x73) = p1) :
    ∃ n, let m' := run quiet n m
      m'.pc = m.epc ∧ m'.mode = m.smode ∧ m'.state = .fetch ∧ m'.bank = m.bank ∧
      m'.page = 0 ∧ m'.code = m.code ∧ m'.dev.xram = m.dev.xram ∧ m'.dev.fb = m.dev.fb ∧
      (∀ i, i ≠ ca 0x70 → i ≠ ca 0x76 → m'.dev.sram.read i = m.dev.sram.read i) ∧
      (∀ a, a ≠ (7#3 ++ p1 ++ p0) → m'.dev.flash.read a = m.dev.flash.read a) ∧
      (kB = 7 →
        m'.dev.flash.read (7#3 ++ p1 ++ p0) = (m.dev.flash.read (7#3 ++ p1 ++ p0) &&& kA) ∧
        m'.dev.sram.read (ca 0x70) =
          (if (m.dev.flash.read (7#3 ++ p1 ++ p0) &&& kA) = kA then 0 else 16)) ∧
      (kB ≠ 7 → m'.dev.flash = m.dev.flash ∧ m'.dev.sram.read (ca 0x70) = 15) := by
  simp only [CodeAt, fwslotCode, fwslotAddr, fwriteCode, fwriteAddr] at hslot hcode hpc
  simp at hslot hcode hpc
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  simp only [ca] at hA hB hP0 hP1 ⊢
  simp only [show BitVec.setWidth 7 (0x70 : Byte) = 0x70#7 from rfl,
    show BitVec.setWidth 7 (0x71 : Byte) = 0x71#7 from rfl,
    show BitVec.setWidth 7 (0x72 : Byte) = 0x72#7 from rfl,
    show BitVec.setWidth 7 (0x73 : Byte) = 0x73#7 from rfl,
    show BitVec.setWidth 7 (0x76 : Byte) = 0x76#7 from rfl,
    show (0#6 ++ 0x70#7 : BitVec 13) = 112#13 from rfl,
    show (0#6 ++ 0x71#7 : BitVec 13) = 113#13 from rfl,
    show (0#6 ++ 0x72#7 : BitVec 13) = 114#13 from rfl,
    show (0#6 ++ 0x73#7 : BitVec 13) = 115#13 from rfl,
    show (0#6 ++ 0x76#7 : BitVec 13) = 118#13 from rfl] at hA hB hP0 hP1 ⊢
  have s1 : m.sp ≠ 8191 := by bv_omega
  have s2 : m.sp + 1 ≠ 8191 := by bv_omega
  have s3 : m.sp ≠ 0 := by bv_omega
  have s4 : m.sp + 1 ≠ 0 := by bv_omega
  have s5 : m.sp - 1 ≠ 0 := by bv_omega
  have e1 : m.sp + 1 - 1 = m.sp := by bv_omega
  have e2 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  have d1 : m.sp - 1 ≠ m.sp - 2 := by bv_omega
  have d2 : m.sp ≠ m.sp - 1 := by bv_omega
  have d3 : m.sp ≠ m.sp - 2 := by bv_omega
  have l1 : ¬ 8190#13 < m.sp := by bv_omega
  simp only [ne_eq] at s1 s2 s3 s4 s5 d1 d2 d3
  simp at s1 s2 s3 s4 s5 d1 d2 d3 e1 e2 hret0 hret1 hrte
  by_cases h7 : kB = 7
  · subst h7
    cases hsel : m.sel
    · refine ⟨58, ?_⟩
      cases hsm : m.smode <;> call_run <;> fw_close
    · refine ⟨58, ?_⟩
      cases hsm : m.smode <;> call_run <;> fw_close
  · have h7' : ¬ kB = 7#8 := h7
    cases hsel : m.sel
    · refine ⟨24, ?_⟩
      cases hsm : m.smode <;> call_run <;>
        exact fun i h1 h2 => by rw [Mem.read_write_ne _ _ (Ne.symm h1), Mem.read_write_ne _ _ (Ne.symm h2)]
    · refine ⟨24, ?_⟩
      cases hsm : m.smode <;> call_run <;>
        exact fun i h1 h2 => by rw [Mem.read_write_ne _ _ (Ne.symm h1), Mem.read_write_ne _ _ (Ne.symm h2)]

set_option maxHeartbeats 16000000 in
/-- **`k_ferase`**, from its slot to the program, with the tick held off, on
the reference devices, with writes enabled and no flash write being waited
on. The call returns to `EPC` in the mode `SMODE` saved, with BANK as it
was and PAGE 0. If `K_B` is 7 it erases the 4 KiB sector of page 7 holding
`K_P+1` : `K_P`, waiting the 25000 cycles that takes, and `K_A` is 0;
otherwise `K_A` is `E_RANGE` and the flash is unchanged. Either way no flash
byte outside page 7 changes, no SRAM cell but `K_SAVBANK` and `K_A`, no
extended RAM or frame buffer, and not the code. -/
theorem ferase_call (m : Machine Devices) (kB p0 p1 : Byte)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = feslotAddr)
    (hslot : CodeAt m.code feslotAddr feslotCode) (hcode : CodeAt m.code feraseAddr feraseCode)
    (hrte : m.code.read 0x00D3 = Op.rte.byte)
    (hret0 : m.stack.read (m.sp - 2) = 0x00) (hret1 : m.stack.read (m.sp - 1) = 0xD3)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8189)
    (hw : m.write = true) (hspw : m.spw = false)
    (hB : m.dev.sram.read (ca 0x71) = kB)
    (hP0 : m.dev.sram.read (ca 0x72) = p0) (hP1 : m.dev.sram.read (ca 0x73) = p1) :
    ∃ n, let m' := run quiet n m
      m'.pc = m.epc ∧ m'.mode = m.smode ∧ m'.state = .fetch ∧ m'.bank = m.bank ∧
      m'.page = 0 ∧ m'.code = m.code ∧ m'.dev.xram = m.dev.xram ∧ m'.dev.fb = m.dev.fb ∧
      (∀ i, i ≠ ca 0x70 → i ≠ ca 0x76 → m'.dev.sram.read i = m.dev.sram.read i) ∧
      (∀ a : BitVec 19, a >>> 16 ≠ 7 → m'.dev.flash.read a = m.dev.flash.read a) ∧
      (kB = 7 → m'.dev.sram.read (ca 0x70) = 0) ∧
      (kB ≠ 7 → m'.dev.flash = m.dev.flash ∧ m'.dev.sram.read (ca 0x70) = 15) := by
  simp only [CodeAt, feslotCode, feslotAddr, feraseCode, feraseAddr] at hslot hcode hpc
  simp at hslot hcode hpc
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  simp only [ca] at hB hP0 hP1 ⊢
  simp only [show BitVec.setWidth 7 (0x70 : Byte) = 0x70#7 from rfl,
    show BitVec.setWidth 7 (0x71 : Byte) = 0x71#7 from rfl,
    show BitVec.setWidth 7 (0x72 : Byte) = 0x72#7 from rfl,
    show BitVec.setWidth 7 (0x73 : Byte) = 0x73#7 from rfl,
    show BitVec.setWidth 7 (0x76 : Byte) = 0x76#7 from rfl,
    show (0#6 ++ 0x70#7 : BitVec 13) = 112#13 from rfl,
    show (0#6 ++ 0x71#7 : BitVec 13) = 113#13 from rfl,
    show (0#6 ++ 0x72#7 : BitVec 13) = 114#13 from rfl,
    show (0#6 ++ 0x73#7 : BitVec 13) = 115#13 from rfl,
    show (0#6 ++ 0x76#7 : BitVec 13) = 118#13 from rfl] at hB hP0 hP1 ⊢
  have s3 : m.sp ≠ 0 := by bv_omega
  have s5 : m.sp - 1 ≠ 0 := by bv_omega
  have e2 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  simp only [ne_eq] at s3 s5
  simp at s3 s5 e2 hret0 hret1 hrte
  by_cases h7 : kB = 7
  · subst h7
    cases hsel : m.sel <;> cases hsm : m.smode <;>
    · refine ⟨22 + (24999 + 1) + 11, ?_⟩
      have w : (run quiet 22 m).state = .execute ∧ (run quiet 22 m).spw = true ∧
          (run quiet 22 m).ir = Op.ser.byte ∧ (run quiet 22 m).mode = false ∧
          (run quiet 22 m).dev.flashBusy = 24999 := by call_run
      rw [run_add' quiet (22 + (24999 + 1)) 11, run_add' quiet 22 (24999 + 1),
        ser_wait 24999 _ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2]
      call_run
      refine ⟨fun i h1 h2 => by
        rw [Mem.read_write_ne _ _ (Ne.symm h1), Mem.read_write_ne _ _ (Ne.symm h2)], fun a ha => ?_⟩
      rw [erase_other_page _ _ _ (by rw [page7]; exact ha)]
      simp [q_cycle_flash, q_write_other]
  · have h7' : ¬ kB = 7#8 := h7
    cases hsel : m.sel <;> cases hsm : m.smode <;>
    · refine ⟨24, ?_⟩
      call_run
      exact fun i h1 h2 => by rw [Mem.read_write_ne _ _ (Ne.symm h1), Mem.read_write_ne _ _ (Ne.symm h2)]

end Devices
