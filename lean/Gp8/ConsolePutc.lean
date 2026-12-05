import Gp8.ShortCalls

/-!
# `k_putc` of a printable character, through the OS console

The OS console (`kernel/console.asm`) keeps a copy of the 32x8 screen in
banks 58-59 and its state in bank 57 (`CON_BANK`). `putc_plain` follows
`k_putc` from its slot through `i_cout`, `OS_CONPUT`, `con_put`, `con_byte`,
`con_print`, `scr_addr`, `scr_put` and `con_sync` back to the program, for
a character that is not a control code, with the console in its ordinary
state (no capture, no escape sequence, no wrap pending), on the reference
devices with the tick held off and room in the output queue for the bytes
it sends. The character goes into the screen copy at the cursor, which
stays on the screen, and no other RAM changes but the console's own bank
and two common cells.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

section exec
variable (m : Machine σ)
theorem exec_cal (h : m.ir = Op.cal.byte) :
    execute bus m = if m.sp > 8189 then m.raise .pshFull else
      let st := (m.stack.write m.sp ((m.pc >>> 8).setWidth 8)).write (m.sp + 1) (m.pc.setWidth 8)
      { m with stack := st, sp := m.sp + 2, pc := m.x ++ m.y } := by simp [execute, h]
theorem exec_jmp (h : m.ir = Op.jmp.byte) : execute bus m = m.jumpBy m.x := by simp [execute, h]
end exec

end Machine

namespace Devices

open Machine

/-- A byte queued for the display. -/
def pushOut (d : Devices) (b : Byte) : Devices := { d with outQ := d.outQ.push b }

section po
variable (d : Devices) (b : Byte)
theorem po_sram : (pushOut d b).sram = d.sram := rfl
theorem po_flash : (pushOut d b).flash = d.flash := rfl
theorem po_xram : (pushOut d b).xram = d.xram := rfl
theorem po_fb : (pushOut d b).fb = d.fb := rfl
theorem po_size : (pushOut d b).outQ.size = d.outQ.size + 1 := by simp [pushOut]
end po

theorem q_exec_out (m : Machine Devices) (h : m.ir = Op.out.byte)
    (hr : m.dev.outQ.size < queueSize) :
    execute quiet m = { m with dev := pushOut m.dev m.x, wait := false } := by
  simp [execute, h, quiet, bus, hr, pushOut]

theorem q_winRead (d : Devices) (b a : Byte) (hb : b < 64) (ha : 0x80 ≤ a) :
    quiet.ramRead d b a = (d.sram.read ((b ^^^ 1).setWidth 6 ++ a.setWidth 7), d) := by
  have h : ¬ a < 128#8 := by bv_omega
  have h' : b < 64#8 := hb
  simp [quiet, bus, ramRead, h, h']
theorem q_winWrite_sram (d : Devices) (b a v : Byte) (hb : b < 64) (ha : 0x80 ≤ a) :
    (quiet.ramWrite d b a v).sram = d.sram.write ((b ^^^ 1).setWidth 6 ++ a.setWidth 7) v := by
  have h : ¬ a < 128#8 := by bv_omega
  have h' : b < 64#8 := hb
  simp [quiet, bus, ramWrite, h, h']
theorem q_winWrite_other (d : Devices) (b a v : Byte) (hb : b < 64) (ha : 0x80 ≤ a) :
    (quiet.ramWrite d b a v).flash = d.flash ∧ (quiet.ramWrite d b a v).xram = d.xram ∧
      (quiet.ramWrite d b a v).fb = d.fb ∧ (quiet.ramWrite d b a v).outQ = d.outQ := by
  have h : ¬ a < 128#8 := by bv_omega
  have h' : b < 64#8 := hb
  simp [quiet, bus, ramWrite, h, h']
theorem q_write_outQ (d : Devices) (b a v : Byte) (ha : a < 0x80) :
    (quiet.ramWrite d b a v).outQ = d.outQ := by
  have h : a < 128#8 := ha
  simp [quiet, bus, ramWrite, h]

theorem take_size (d : Devices) : (take d).outQ.size ≤ d.outQ.size := by
  unfold take; split <;> simp

theorem displayCycle_size (d : Devices) : (displayCycle d).outQ.size ≤ d.outQ.size := by
  unfold displayCycle
  dsimp only
  repeat' split
  all_goals first
    | exact Nat.le_refl _
    | exact take_size _
    | exact Nat.le_trans (take_size _) (take_size _)
    | (simp only []; exact take_size _)
    | (simp only []; exact Nat.le_refl _)
    | (show (take _).outQ.size ≤ _; exact take_size _)

theorem q_cycle_size (d : Devices) : (quiet.cycle d).outQ.size ≤ d.outQ.size := by
  show (cycle d).outQ.size ≤ _
  unfold cycle; dsimp only; split <;> simp <;> exact displayCycle_size d

theorem add_lit_cancel (x a b : BitVec 13) : (x + a = x + b) = (a = b) := by
  apply propext; constructor
  · intro h; have := congrArg (· - x) h; simpa [BitVec.add_comm] using this
  · intro h; rw [h]

/-- A write in one 128-byte block of SRAM leaves the cells of the others. -/
theorem rw_blk (mem : Mem 13) (p : BitVec 6) (x : BitVec 7) (n : BitVec 13) (v : Byte)
    (h : n >>> 7 ≠ p.setWidth 13) : (mem.write (p ++ x) v).read n = mem.read n := by
  apply Mem.read_write_ne
  intro e; apply h; rw [← e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  by_cases hh : 7 + i < 7
  · omega
  · simp [hh]
    by_cases h6 : i < 6
    · simp [h6]; intro; omega
    · simp [BitVec.getLsbD_of_ge p i (by omega)]

/-- The screen copy's cell for `row`, `col` (as `scr_addr` computes it):
block 59 for rows 0-3, 58 for rows 4-7, at `(row mod 4) * 32 + col`. -/
def scrIdx (row col : Byte) : BitVec 13 :=
  (BitVec.setWidth 6 (row >>> 2 + 58#8) ^^^ 1#6) ++ BitVec.setWidth 7 (col + BitVec.rotateLeft (row &&& 3#8) 4 <<< 1)

theorem blk_append (p : BitVec 6) (x : BitVec 7) : (p ++ x : BitVec 13) >>> 7 = p.setWidth 13 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  by_cases h6 : i < 6
  · simp [h6, show ¬ (7 + i < 7) by omega]; intro; omega
  · simp [show ¬ (7 + i < 7) by omega, BitVec.getLsbD_of_ge p i (by omega), BitVec.getLsbD_of_ge p (7 + i - 7) (by omega)]

theorem scr_blk (row col : Byte) (hr : row < 8) :
    scrIdx row col >>> 7 = 58#13 ∨ scrIdx row col >>> 7 = 59#13 := by
  unfold scrIdx; rw [blk_append]
  have : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 ∨ row = 4 ∨ row = 5 ∨ row = 6 ∨ row = 7 := by bv_omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem scr_ne (row col : Byte) (n : BitVec 13) (hr : row < 8) (hn : n >>> 7 = 56#13 ∨ n >>> 7 = 0#13) :
    scrIdx row col ≠ n := by
  intro e; subst e
  rcases scr_blk row col hr with h | h <;> rcases hn with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)

theorem rw_scr (mem : Mem 13) (row col v : Byte) (n : BitVec 13) (hr : row < 8)
    (hn : n >>> 7 = 56#13 ∨ n >>> 7 = 0#13) :
    (mem.write ((BitVec.setWidth 6 (row >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (col + BitVec.rotateLeft (row &&& 3#8) 4 <<< 1)) v).read n = mem.read n :=
  Mem.read_write_ne _ _ (scr_ne row col n hr hn)

theorem rw_scr2 (mem : Mem 13) (row col v : Byte) (n : BitVec 13) (hr : row < 8)
    (hn : n >>> 7 = 56#13 ∨ n >>> 7 = 0#13) :
    (mem.write n v).read ((BitVec.setWidth 6 (row >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (col + BitVec.rotateLeft (row &&& 3#8) 4 <<< 1)) =
      mem.read ((BitVec.setWidth 6 (row >>> 2 + 58#8) ^^^ 1#6) ++
      BitVec.setWidth 7 (col + BitVec.rotateLeft (row &&& 3#8) 4 <<< 1)) :=
  Mem.read_write_ne _ _ (fun e => scr_ne row col n hr hn e.symm)

theorem room_start {x N : Nat} (h : x + 0 < N) : x < N := by omega
theorem room_cycle {d : Devices} {k N : Nat} (h : d.outQ.size + k < N) :
    (quiet.cycle d).outQ.size + k < N := Nat.lt_of_le_of_lt (Nat.add_le_add_right (q_cycle_size d) k) h
theorem room_push {d : Devices} {b : Byte} {k N : Nat} (h : d.outQ.size + (k + 1) < N) :
    (pushOut d b).outQ.size + k < N := by rw [po_size]; omega
theorem room_lo {d : Devices} {b a v : Byte} {k N : Nat} (ha : a < 0x80) (h : d.outQ.size + k < N) :
    (quiet.ramWrite d b a v).outQ.size + k < N := by rw [q_write_outQ d b a v ha]; exact h
theorem room_win {d : Devices} {b a v : Byte} {k N : Nat} (hb : b < 64) (ha : 0x80 ≤ a)
    (h : d.outQ.size + k < N) : (quiet.ramWrite d b a v).outQ.size + k < N := by
  rw [(q_winWrite_other d b a v hb ha).2.2.2]; exact h

theorem or80_ge : ∀ x : Byte, (0x80 : Byte) ≤ x ||| 0x80#8 := by decide
theorem or80_ge' : ∀ x : Byte, 128#8 ≤ x ||| 128#8 := by decide
theorem or80_w7 : ∀ x : Byte, (x ||| 0x80#8).setWidth 7 = x.setWidth 7 := by decide
theorem blk56 : ∀ x : BitVec 7, (56#6 ++ x : BitVec 13) >>> 7 = 56#13 := by decide

/-- `k_putc`'s slot. -/
def pcslotAddr : Word := 0x0018
def pcslotCode : List Byte :=
  [Op.ldy.byte, 0xBB, Op.ldx.byte, 0x06, Op.gto.byte]
/-- `sys_putc`, to its `RET`. -/
def putcAddr : Word := 0x06BB
def putcCode : List Byte :=
  [Op.gbk.byte, Op.ldy.byte, 0x76, Op.wri.byte, Op.ldx.byte, 0x3F, Op.sbk.byte, Op.clr.byte,
   Op.spg.byte, Op.ldr.byte, 0x70, Op.psh.byte, Op.ldy.byte, 0x04, Op.ldx.byte, 0x03,
   Op.cal.byte, Op.ldr.byte, 0x76, Op.sbk.byte, Op.ldr.byte, 0x70, Op.pll.byte, Op.ppc.byte]
/-- `i_cout`, to its jump to `OS_CONPUT`. -/
def icoutAddr : Word := 0x0304
def icoutCode : List Byte :=
  [Op.ldr.byte, 0x77, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0xF0, Op.ldx.byte, 0x10,
   Op.gto.byte]
/-- `OS_CONPUT`: `JP con_put`. -/
def conslotAddr : Word := 0x10F0
def conslotCode : List Byte :=
  [Op.ldy.byte, 0x56, Op.ldx.byte, 0x39, Op.gto.byte]
/-- `con_put`, `con_byte`, `con_print` and `con_sync`, to `con_sync`'s `RET`. -/
def conputAddr : Word := 0x3956
def conputCode : List Byte :=
  [Op.gbk.byte, Op.psh.byte, Op.ldx.byte, 0x39, Op.sbk.byte, Op.pop.byte, Op.ldy.byte, 0x8A,
   Op.wri.byte, Op.ldy.byte, 0x8B, Op.pop.byte, Op.wri.byte, Op.ldy.byte, 0x8C, Op.pop.byte,
   Op.wri.byte, Op.pop.byte, Op.ldy.byte, 0x89, Op.wri.byte, Op.ldy.byte, 0x7F, Op.wri.byte,
   Op.ldy.byte, 0x7E, Op.ldx.byte, 0x39, Op.cal.byte, Op.ldr.byte, 0x8C, Op.psh.byte,
   Op.ldr.byte, 0x8B, Op.psh.byte, Op.ldr.byte, 0x8A, Op.sbk.byte, Op.pll.byte, Op.ppc.byte,
   Op.ldr.byte, 0x8D, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0xFA, Op.ldx.byte, 0x3B,
   Op.gto.byte, Op.ldr.byte, 0x85, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0x06, Op.ldx.byte,
   0x3B, Op.gto.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x02, Op.jnz.byte, Op.pll.byte,
   Op.ppc.byte, Op.ldy.byte, 0x0A, Op.equ.byte, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0x91,
   Op.ldx.byte, 0x3A, Op.gto.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x0D, Op.equ.byte,
   Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0x99, Op.ldx.byte, 0x3A, Op.gto.byte, Op.ldr.byte,
   0x89, Op.ldy.byte, 0x08, Op.equ.byte, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0xA6,
   Op.ldx.byte, 0x3A, Op.gto.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x09, Op.equ.byte,
   Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0xC0, Op.ldx.byte, 0x3A, Op.gto.byte, Op.ldr.byte,
   0x89, Op.ldy.byte, 0x0C, Op.equ.byte, Op.ldy.byte, 0x05, Op.jz.byte, Op.ldy.byte, 0xE3,
   Op.ldx.byte, 0x3A, Op.gto.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x1B, Op.equ.byte,
   Op.ldy.byte, 0x07, Op.jz.byte, Op.ldx.byte, 0x01, Op.ldy.byte, 0x85, Op.wri.byte, Op.pll.byte,
   Op.ppc.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x07, Op.equ.byte, Op.ldy.byte, 0x05, Op.jz.byte,
   Op.ldr.byte, 0x89, Op.out.byte, Op.pll.byte, Op.ppc.byte, Op.ldr.byte, 0x82, Op.ldy.byte,
   0x05, Op.jz.byte, Op.ldy.byte, 0x70, Op.ldx.byte, 0x3A, Op.cal.byte, Op.ldr.byte, 0x80,
   Op.ldy.byte, 0x91, Op.wri.byte, Op.ldr.byte, 0x81, Op.ldy.byte, 0x92, Op.wri.byte,
   Op.ldy.byte, 0x4D, Op.ldx.byte, 0x3C, Op.cal.byte, Op.ldr.byte, 0x89, Op.ldy.byte, 0x96,
   Op.wri.byte, Op.ldy.byte, 0x6D, Op.ldx.byte, 0x3C, Op.cal.byte, Op.ldy.byte, 0x40,
   Op.ldx.byte, 0x3A, Op.cal.byte, Op.ldr.byte, 0x89, Op.out.byte, Op.ldr.byte, 0x81,
   Op.ldy.byte, 0x1F, Op.equ.byte, Op.ldy.byte, 0x0D, Op.jz.byte, Op.ldx.byte, 0x01, Op.ldy.byte,
   0x82, Op.wri.byte, Op.ldx.byte, 0xFF, Op.ldy.byte, 0x83, Op.wri.byte, Op.ldx.byte, 0x0A,
   Op.jmp.byte, Op.ldy.byte, 0x81, Op.rea.byte, Op.inc.byte, Op.wri.byte, Op.ldy.byte, 0x84,
   Op.rea.byte, Op.inc.byte, Op.wri.byte, Op.pll.byte, Op.ppc.byte, Op.sel.byte, Op.ldr.byte,
   0x80, Op.sel.byte, Op.ldr.byte, 0x83, Op.equ.byte, Op.psh.byte, Op.sel.byte, Op.ldr.byte,
   0x81, Op.sel.byte, Op.ldr.byte, 0x84, Op.equ.byte, Op.sel.byte, Op.pop.byte, Op.sel.byte,
   Op.and.byte, Op.ldy.byte, 0x02, Op.jz.byte, Op.pll.byte, Op.ppc.byte, Op.ldx.byte, 0x1B,
   Op.out.byte, Op.ldx.byte, 0x59, Op.out.byte, Op.ldr.byte, 0x80, Op.out.byte, Op.ldr.byte,
   0x81, Op.out.byte, Op.ldr.byte, 0x80, Op.ldy.byte, 0x83, Op.wri.byte, Op.ldr.byte, 0x81,
   Op.ldy.byte, 0x84, Op.wri.byte, Op.pll.byte, Op.ppc.byte]
/-- `scr_addr` and `scr_put`, to `scr_put`'s `RET`. -/
def scrAddr : Word := 0x3C4D
def scrCode : List Byte :=
  [Op.ldr.byte, 0x91, Op.ldy.byte, 0x03, Op.and.byte, Op.swn.byte, Op.dbl.byte, Op.psh.byte,
   Op.ldr.byte, 0x92, Op.sel.byte, Op.pop.byte, Op.sel.byte, Op.add.byte, Op.ldy.byte, 0x80,
   Op.bor.byte, Op.ldy.byte, 0x94, Op.wri.byte, Op.ldr.byte, 0x91, Op.shr.byte, Op.shr.byte,
   Op.ldy.byte, 0x3A, Op.add.byte, Op.ldy.byte, 0x95, Op.wri.byte, Op.pll.byte, Op.ppc.byte,
   Op.ldr.byte, 0x96, Op.psh.byte, Op.ldr.byte, 0x94, Op.psh.byte, Op.ldr.byte, 0x95,
   Op.sbk.byte, Op.sel.byte, Op.pop.byte, Op.sel.byte, Op.pop.byte, Op.wri.byte, Op.ldx.byte,
   0x39, Op.sbk.byte, Op.pll.byte, Op.ppc.byte]

/-- Room for `k` more bytes after the next in the output queue. -/
def Room (k : Nat) (d : Devices) : Prop := d.outQ.size + k < queueSize

theorem Room.cycle {k : Nat} {d : Devices} (h : Room k d) : Room k (quiet.cycle d) :=
  room_cycle h
theorem Room.push {k : Nat} {d : Devices} {b : Byte} (h : Room (k + 1) d) : Room k (pushOut d b) :=
  room_push h
theorem Room.lo {k : Nat} {d : Devices} {b a v : Byte} (ha : a < 0x80) (h : Room k d) :
    Room k (quiet.ramWrite d b a v) := room_lo ha h
theorem Room.win {k : Nat} {d : Devices} {b a v : Byte} (hb : b < 64) (ha : 0x80 ≤ a)
    (h : Room k d) : Room k (quiet.ramWrite d b a v) := room_win hb ha h
theorem Room.down {k : Nat} {d : Devices} (h : Room (k + 1) d) : Room k d := by
  unfold Room at *; omega

theorem q_exec_out' (m : Machine Devices) (h : m.ir = Op.out.byte) (hr : Room 0 m.dev) :
    execute quiet m = { m with dev := pushOut m.dev m.x, wait := false } :=
  q_exec_out m h (by unfold Room at hr; omega)

macro "con_run" : tactic => `(tactic|
  simp (config := { maxSteps := 16000000, decide := true, maxDischargeDepth := 1000 }) [run,
    cycle_noirq, exec_sel, exec_clr, exec_ldr, exec_ldx, exec_ldy, exec_wri, exec_gbk, exec_sbk,
    Machine.Ustart.exec_spg, exec_equ, exec_jnz, exec_jz, exec_jmp, exec_pll, exec_ppc, exec_psh,
    exec_pop, exec_gto, exec_rte, exec_inc, exec_and, exec_add, exec_bor, exec_dbl, exec_shr,
    exec_swn, exec_rea, exec_cal, Machine.ramRead, Machine.ramLoad, Machine.ramOk,
    x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, q_cycle_sram, q_cycle_flash, q_cycle_xram,
    q_cycle_fb, q_ramRead, q_write_sram, q_write_other, q_winRead, q_winWrite_sram,
    q_winWrite_other, po_sram, po_flash, po_xram, po_fb, or80_w7, or80_ge, or80_ge', q_exec_out',
    Room.cycle, Room.push, Room.lo, Room.win, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    add_lit_cancel, rw_blk, rw_scr, rw_scr2, scrIdx, *])

/-- No other SRAM cell: the writes are to the screen cell, the console's
block (56) and the common cells `K_SAVBANK` (118) and `K_LAST` (127). -/
macro "putc_frame" : tactic => `(tactic|
  (intro i h1 h2 h3 h4
   repeat (rw [Mem.read_write_ne _ _ (by
     intro e; subst e
     first | exact h1 rfl | exact h3 rfl | exact h4 rfl | exact h2 (by decide))])))

macro "putc_case" n:num : tactic => `(tactic|
  (refine ⟨$n, ?_⟩; simp only [Returned]; con_run; putc_frame))

-- 24 cases (whether the LCD's cursor is the console's, column 31 or not, SEL, the
-- mode to return to), each 198 or 212 instructions through `simp`.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **`k_putc` of a printable character, through the OS console**, from the
slot to the program, on the reference devices with the tick held off. The
OS console is on (`K_CON` ≠ 0); the console is in its ordinary state: not
capturing, no escape sequence under way, no wrap pending, the cursor
(`row`, `col`) on the screen; `K_A` = `c` is not one of the control codes
the console acts on (NUL, BEL, BS, TAB, LF, FF, CR, ESC); there is room in
the output queue for the five bytes it may send (`Room 5`) and on the
kernel stack. Then `c` goes into the screen copy at the cursor
(`scrIdx row col`, in bank 58 or 59), and into `K_LAST`; the cursor moves
right, or at column 31 a wrap is left pending; and no other SRAM cell
changes but the console's own state (block 56, bank 57's window) and
`K_SAVBANK`. The flash, extended RAM, frame buffer and code do not change. -/
theorem putc_plain (m : Machine Devices) (c row col lrow lcol : Byte) (h : AtSlot m pcslotAddr)
    (h1 : CodeAt m.code pcslotAddr pcslotCode) (h2 : CodeAt m.code putcAddr putcCode)
    (h3 : CodeAt m.code icoutAddr icoutCode) (h4 : CodeAt m.code conslotAddr conslotCode)
    (h5 : CodeAt m.code conputAddr conputCode) (h6 : CodeAt m.code scrAddr scrCode)
    (hkcon : m.dev.sram.read 119 ≠ 0) (hA : m.dev.sram.read 112 = c)
    (hrow : m.dev.sram.read 7168 = row) (hcol : m.dev.sram.read 7169 = col)
    (hpend : m.dev.sram.read 7170 = 0) (hlrow : m.dev.sram.read 7171 = lrow)
    (hlcol : m.dev.sram.read 7172 = lcol) (hesc : m.dev.sram.read 7173 = 0)
    (hcap : m.dev.sram.read 7181 = 0) (hr8 : row < 8) (hc32 : col < 32)
    (hc : c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 8 ∧ c ≠ 9 ∧ c ≠ 12 ∧ c ≠ 27 ∧ c ≠ 7)
    (hroom : Room 5 m.dev) (hdeep : m.sp.toNat ≤ 8176) :
    ∃ n, let m' := run quiet n m
      Returned m m' ∧ m'.bank = m.bank ∧ m'.page = 0 ∧
      m'.dev.sram.read (scrIdx row col) = c ∧ m'.dev.sram.read 127 = c ∧
      m'.dev.sram.read 7168 = row ∧ m'.dev.sram.read 7173 = 0 ∧ m'.dev.sram.read 7181 = 0 ∧
      (col ≠ 31 → m'.dev.sram.read 7169 = col + 1 ∧ m'.dev.sram.read 7170 = 0) ∧
      (col = 31 → m'.dev.sram.read 7169 = 31 ∧ m'.dev.sram.read 7170 = 1) ∧
      (∀ i : BitVec 13, i ≠ scrIdx row col → i >>> 7 ≠ 56 → i ≠ 118 → i ≠ 127 →
        m'.dev.sram.read i = m.dev.sram.read i) := by
  simp only [CodeAt, pcslotCode, pcslotAddr, putcCode, putcAddr, icoutCode, icoutAddr,
    conslotCode, conslotAddr, conputCode, conputAddr, scrCode, scrAddr] at h1 h2 h3 h4 h5 h6
  simp at h1 h2 h3 h4 h5 h6
  obtain ⟨hk, hs, hpc, hrte, hret0, hret1, hsp, -⟩ := h
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (m.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < m.sp + 0#13) = False := by simp; bv_omega
  have q0c : (m.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (m.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (m.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < m.sp + 1#13) = False := by simp; bv_omega
  have q1c : (m.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (m.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (m.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < m.sp + 2#13) = False := by simp; bv_omega
  have q2c : (m.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (m.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (m.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < m.sp + 3#13) = False := by simp; bv_omega
  have q3c : (m.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (m.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (m.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < m.sp + 4#13) = False := by simp; bv_omega
  have q4c : (m.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (m.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (m.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < m.sp + 5#13) = False := by simp; bv_omega
  have q5c : (m.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (m.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (m.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < m.sp + 6#13) = False := by simp; bv_omega
  have q6c : (m.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (m.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (m.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < m.sp + 7#13) = False := by simp; bv_omega
  have q7c : (m.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (m.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (m.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < m.sp + 8#13) = False := by simp; bv_omega
  have q8c : (m.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (m.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (m.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < m.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (m.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < m.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (m.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (m.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < m.sp) = False := by simp; bv_omega
  have z2 : (m.sp = 0#13) = False := by simp; bv_omega
  have z3 : (m.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hrte hkcon hA hrow hcol hpend hlrow hlcol hesc hcap hc
  simp only [pcslotAddr] at hpc
  simp at hpc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hc
  have r4 : Room 4 m.dev := Room.down hroom
  have r3 : Room 3 m.dev := Room.down r4
  have r2 : Room 2 m.dev := Room.down r3
  have r1 : Room 1 m.dev := Room.down r2
  have r0 : Room 0 m.dev := Room.down r1
  have hr8' : row < 8#8 := hr8
  have hb1 : (row >>> 1 >>> 1) + 58#8 < 64#8 := by bv_omega
  have hb2 : (row >>> 2) + 58#8 < 64#8 := by bv_omega
  by_cases y1 : lrow = row
  · by_cases y2 : lcol = col
    · by_cases w : col = 31#8 <;> cases hsel : m.sel <;> cases hsm : m.smode <;>
        (try subst w) <;> putc_case 198
    · by_cases w : col = 31#8 <;> cases hsel : m.sel <;> cases hsm : m.smode <;>
        (try subst w) <;> putc_case 212
  · by_cases w : col = 31#8 <;> cases hsel : m.sel <;> cases hsm : m.smode <;>
      (try subst w) <;> putc_case 212

end Devices
