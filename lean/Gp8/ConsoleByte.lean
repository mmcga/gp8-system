import Gp8.ConsolePutc

/-!
# The console, call by call and path by path

`ConsolePutc.lean` follows one `k_putc` in a single run. Here the call is cut
where `con_put` calls `con_byte` (the console's handling of one byte):

* `ConEntry s`: `s` is at `con_byte` in kernel mode, in bank 57, with the
  return into `con_put` on the stack.
* `ConExit s t`: `t` is back in `con_put` with that return popped and
  everything `con_put` and the call's wrapper use as `s` had it.
* `putc_wrap`: `k_putc` from its slot reaches such an `s`, and from any `t`
  with `ConExit s t` returns to the program with the RAM as `t` left it.
* one lemma per path through `con_byte`, on any `s` with `ConEntry s`.
-/

namespace Devices

open Machine

/-- At `con_byte`, called from `con_put`. -/
structure ConEntry (s : Machine Devices) : Prop where
  kernel : s.mode = false
  fetch : s.state = .fetch
  pc : s.pc = 0x397E
  bank : s.bank = 57
  conput : CodeAt s.code conputAddr conputCode
  scr : CodeAt s.code scrAddr scrCode
  ret0 : s.stack.read (s.sp - 2) = 0x39
  ret1 : s.stack.read (s.sp - 1) = 0x73
  low : 2 ≤ s.sp.toNat
  room : s.sp.toNat ≤ 8178

/-- Back in `con_put` from `con_byte`, with what the rest of the call uses
as at `s`: the stack below the return, the code, the registers the `RTE`
uses, and `K_A`, `K_SAVBANK`, `con_sbank` and `con_ret`. -/
structure ConExit (s t : Machine Devices) : Prop where
  kernel : t.mode = false
  fetch : t.state = .fetch
  pc : t.pc = 0x3973
  sp : t.sp = s.sp - 2
  bank : t.bank = 57
  page : t.page = s.page
  sel : t.sel = s.sel
  code : t.code = s.code
  stack : ∀ i, i < s.sp - 2 → t.stack.read i = s.stack.read i
  epc : t.epc = s.epc
  smode : t.smode = s.smode
  osp : t.osp = s.osp
  ostack : t.ostack = s.ostack
  flash : t.dev.flash = s.dev.flash
  xram : t.dev.xram = s.dev.xram
  fb : t.dev.fb = s.dev.fb
  kA : t.dev.sram.read 112 = s.dev.sram.read 112
  ksav : t.dev.sram.read 118 = s.dev.sram.read 118
  sbank : t.dev.sram.read 7178 = s.dev.sram.read 7178
  ret0 : t.dev.sram.read 7179 = s.dev.sram.read 7179
  ret1 : t.dev.sram.read 7180 = s.dev.sram.read 7180

theorem conExit_iff (s t : Machine Devices) : ConExit s t ↔
    (t.mode = false ∧ t.state = .fetch ∧ t.pc = 0x3973 ∧ t.sp = s.sp - 2 ∧ t.bank = 57 ∧
      t.page = s.page ∧ t.sel = s.sel ∧ t.code = s.code ∧ t.epc = s.epc ∧ t.smode = s.smode ∧
      t.osp = s.osp ∧ t.ostack = s.ostack ∧ t.dev.flash = s.dev.flash ∧ t.dev.xram = s.dev.xram ∧
      t.dev.fb = s.dev.fb ∧ t.dev.sram.read 112 = s.dev.sram.read 112 ∧
      t.dev.sram.read 118 = s.dev.sram.read 118 ∧ t.dev.sram.read 7178 = s.dev.sram.read 7178 ∧
      t.dev.sram.read 7179 = s.dev.sram.read 7179 ∧ t.dev.sram.read 7180 = s.dev.sram.read 7180) ∧
    (∀ i, i < s.sp - 2 → t.stack.read i = s.stack.read i) :=
  ⟨fun h => ⟨⟨h.kernel, h.fetch, h.pc, h.sp, h.bank, h.page, h.sel, h.code, h.epc, h.smode, h.osp,
      h.ostack, h.flash, h.xram, h.fb, h.kA, h.ksav, h.sbank, h.ret0, h.ret1⟩, h.stack⟩,
   fun ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20⟩, st⟩ =>
     ⟨a1, a2, a3, a4, a5, a6, a7, a8, st, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **`k_putc`'s wrapper.** From the slot, with the OS console on, the call
reaches `con_byte` (`s`, after 45 instructions) having saved the caller's
bank in `K_SAVBANK`, the byte in `con_ch` and `K_LAST`, and the return into
`sys_putc` in `con_ret`; and from any `t` that `con_byte` returns as
(`ConExit s t`), the call returns to the program (14 more) with BANK as it
was, PAGE 0, and the SRAM as `t` has it. -/
theorem putc_wrap (m : Machine Devices) (c : Byte) (h : AtSlot m pcslotAddr)
    (h1 : CodeAt m.code pcslotAddr pcslotCode) (h2 : CodeAt m.code putcAddr putcCode)
    (h3 : CodeAt m.code icoutAddr icoutCode) (h4 : CodeAt m.code conslotAddr conslotCode)
    (h5 : CodeAt m.code conputAddr conputCode) (h6 : CodeAt m.code scrAddr scrCode)
    (hkcon : m.dev.sram.read 119 ≠ 0) (hA : m.dev.sram.read 112 = c)
    (hdeep : m.sp.toNat ≤ 8176) (hroom : Room 5 m.dev) :
    ConEntry (run quiet 45 m) ∧ (run quiet 45 m).sp = m.sp + 2 ∧
      (run quiet 45 m).dev.sram = (((((m.dev.sram.write 118 m.bank).write 7178 63).write 7179 204
        ).write 7180 6).write 7177 c).write 127 c ∧
      (run quiet 45 m).dev.flash = m.dev.flash ∧ (run quiet 45 m).dev.xram = m.dev.xram ∧
      (run quiet 45 m).dev.fb = m.dev.fb ∧
      Room 5 (run quiet 45 m).dev ∧
      ∀ t, ConExit (run quiet 45 m) t →
        Returned m (run quiet 14 t) ∧ (run quiet 14 t).bank = m.bank ∧
          (run quiet 14 t).page = 0 ∧ (run quiet 14 t).dev.sram = t.dev.sram := by
  have h5' := h5
  have h6' := h6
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
  simp at hret0 hret1 hrte hkcon hA
  simp only [pcslotAddr] at hpc
  simp at hpc
  cases hsel : m.sel
  all_goals
    have P : (run quiet 45 m).mode = false ∧ (run quiet 45 m).state = .fetch ∧
        (run quiet 45 m).pc = 0x397E ∧ (run quiet 45 m).bank = 57 ∧
        (run quiet 45 m).code = m.code ∧ (run quiet 45 m).sp = m.sp + 2 ∧
        (run quiet 45 m).stack.read m.sp = 0x39 ∧ (run quiet 45 m).stack.read (m.sp + 1) = 0x73 ∧
        (run quiet 45 m).stack.read (m.sp + 8190) = 0 ∧
        (run quiet 45 m).stack.read (m.sp + 8191) = 0xD3 ∧
        (run quiet 45 m).sel = m.sel ∧ (run quiet 45 m).page = 0 ∧ (run quiet 45 m).epc = m.epc ∧
        (run quiet 45 m).smode = m.smode ∧ (run quiet 45 m).osp = m.osp ∧
        (run quiet 45 m).ostack = m.ostack ∧
        (run quiet 45 m).dev.sram = (((((m.dev.sram.write 118 m.bank).write 7178 63).write 7179 204
          ).write 7180 6).write 7177 c).write 127 c ∧
        (run quiet 45 m).dev.flash = m.dev.flash ∧ (run quiet 45 m).dev.xram = m.dev.xram ∧
        (run quiet 45 m).dev.fb = m.dev.fb ∧ Room 5 (run quiet 45 m).dev := by con_run
    generalize run quiet 45 m = s at P ⊢
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, pg, p12, p13, p14, p15, p16, p17, p18,
      p19, p20⟩ := P
    have l1 : m.sp + 8190#13 < m.sp := by bv_omega
    have l2 : m.sp + 8191#13 < m.sp := by bv_omega
    refine ⟨⟨p1, p2, p3, p4, p5 ▸ h5', p5 ▸ h6', ?_, ?_, ?_, ?_⟩, p6, p16, p17, p18, p19, p20, ?_⟩
    · rw [p6, show m.sp + 2 - 2 = m.sp by bv_omega]; exact p7
    · rw [p6, show m.sp + 2 - 1 = m.sp + 1 by bv_omega]; exact p8
    · rw [p6]; bv_omega
    · rw [p6]; bv_omega
    · intro t ht
      obtain ⟨tk, tf, tpc, tsp, tb, tpg, tsel, tcode, tst, tepc, tsm, tosp, tost, tfl, txr, tfb,
        tA, tsav, tsb, tr0, tr1⟩ := ht
      rw [p6, show m.sp + 2 - 2 = m.sp by bv_omega] at tsp tst
      rw [p5] at tcode
      rw [p11, hsel] at tsel
      rw [pg] at tpg
      rw [p12] at tepc
      rw [p13] at tsm
      rw [p14] at tosp
      rw [p15] at tost
      rw [p17] at tfl
      rw [p18] at txr
      rw [p19] at tfb
      have s0 : t.stack.read (m.sp + 8190#13) = 0 := (tst _ l1).trans p9
      have s1 : t.stack.read (m.sp + 8191#13) = 211 := (tst _ l2).trans p10
      rw [p16] at tA tsav tsb tr0 tr1
      simp at tA tsav tsb tr0 tr1
      have qq0a : (m.sp = 8191#13) = False := by simp; bv_omega
      have qq1a : (m.sp + 1#13 = 8191#13) = False := by simp; bv_omega
      have qq1c : (m.sp + 1#13 = 0#13) = False := by simp; bv_omega
      have qq0c : (m.sp = 0#13) = False := by simp; bv_omega
      have qq2c : (m.sp + 8191#13 = 0#13) = False := by simp; bv_omega
      clear tst h1 h3 h4 h6 h5' h6' p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 pg p12 p13 p14 p15
        p17 p18 p19 p20
      cases hsm : m.smode <;> simp only [Returned] <;> con_run
/-- The frame of a `con_byte` path: the writes are to the screen cell and the
console's block. -/
macro "putc_frame'" : tactic => `(tactic|
  (intro i h1 h2
   repeat (rw [Mem.read_write_ne _ _ (by
     intro e; subst e
     first | exact h1 rfl | exact h2 (by decide))])))

/-- The stack below `con_byte`'s return: no push of a path reaches it. -/
macro "below_close" : tactic => `(tactic|
  (intro i hi
   repeat (rw [Mem.read_write_ne _ _ (by bv_omega)])))

macro "conb_case" n:num : tactic => `(tactic|
  (refine ⟨$n, ?_⟩
   rw [conExit_iff]
   con_run
   refine ⟨?_, ?_⟩
   · below_close
   · putc_frame'))

-- 12 cases (the LCD's cursor, column 31, SEL), each 139 or 153 instructions.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- **A printable character, in `con_byte`.** From `con_byte`, with the
console in its ordinary state (not capturing, no escape sequence, no wrap
pending, the cursor on the screen) and `con_ch` = `c` not a control code it
acts on, with room in the output queue: `c` goes into the screen copy at
the cursor, the cursor moves right (or at column 31 a wrap is left
pending), `con_byte` returns to `con_put` (`ConExit`), and no SRAM cell
changes outside the console's block but the screen cell. -/
theorem conbyte_plain (s : Machine Devices) (c row col lrow lcol : Byte) (h : ConEntry s)
    (hch : s.dev.sram.read 7177 = c)
    (hrow : s.dev.sram.read 7168 = row) (hcol : s.dev.sram.read 7169 = col)
    (hpend : s.dev.sram.read 7170 = 0) (hlrow : s.dev.sram.read 7171 = lrow)
    (hlcol : s.dev.sram.read 7172 = lcol) (hesc : s.dev.sram.read 7173 = 0)
    (hcap : s.dev.sram.read 7181 = 0) (hr8 : row < 8) (hc32 : col < 32)
    (hc : c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 8 ∧ c ≠ 9 ∧ c ≠ 12 ∧ c ≠ 27 ∧ c ≠ 7)
    (hroom : Room 5 s.dev) :
    ∃ n, ConExit s (run quiet n s) ∧
      (run quiet n s).dev.sram.read (scrIdx row col) = c ∧
      (run quiet n s).dev.sram.read 7168 = row ∧ (run quiet n s).dev.sram.read 7173 = 0 ∧
      (run quiet n s).dev.sram.read 7181 = 0 ∧
      (col ≠ 31 → (run quiet n s).dev.sram.read 7169 = col + 1 ∧
        (run quiet n s).dev.sram.read 7170 = 0) ∧
      (col = 31 → (run quiet n s).dev.sram.read 7169 = 31 ∧
        (run quiet n s).dev.sram.read 7170 = 1) ∧
      (∀ i : BitVec 13, i ≠ scrIdx row col → i >>> 7 ≠ 56 →
        (run quiet n s).dev.sram.read i = s.dev.sram.read i) := by
  obtain ⟨hk, hs, hpc, hbank, h5, h6, hret0, hret1, hsp, hdeep⟩ := h
  simp only [CodeAt, conputCode, conputAddr, scrCode, scrAddr] at h5 h6
  simp at h5 h6
  have hq : ∀ d, quiet.irqRequested d = false := quiet_irq
  have q0a : (s.sp + 0#13 = 8191#13) = False := by simp; bv_omega
  have q0b : (8189#13 < s.sp + 0#13) = False := by simp; bv_omega
  have q0c : (s.sp + 0#13 = 0#13) = False := by simp; bv_omega
  have q0d : (s.sp + 0#13 < 2#13) = False := by simp; bv_omega
  have q1a : (s.sp + 1#13 = 8191#13) = False := by simp; bv_omega
  have q1b : (8189#13 < s.sp + 1#13) = False := by simp; bv_omega
  have q1c : (s.sp + 1#13 = 0#13) = False := by simp; bv_omega
  have q1d : (s.sp + 1#13 < 2#13) = False := by simp; bv_omega
  have q2a : (s.sp + 2#13 = 8191#13) = False := by simp; bv_omega
  have q2b : (8189#13 < s.sp + 2#13) = False := by simp; bv_omega
  have q2c : (s.sp + 2#13 = 0#13) = False := by simp; bv_omega
  have q2d : (s.sp + 2#13 < 2#13) = False := by simp; bv_omega
  have q3a : (s.sp + 3#13 = 8191#13) = False := by simp; bv_omega
  have q3b : (8189#13 < s.sp + 3#13) = False := by simp; bv_omega
  have q3c : (s.sp + 3#13 = 0#13) = False := by simp; bv_omega
  have q3d : (s.sp + 3#13 < 2#13) = False := by simp; bv_omega
  have q4a : (s.sp + 4#13 = 8191#13) = False := by simp; bv_omega
  have q4b : (8189#13 < s.sp + 4#13) = False := by simp; bv_omega
  have q4c : (s.sp + 4#13 = 0#13) = False := by simp; bv_omega
  have q4d : (s.sp + 4#13 < 2#13) = False := by simp; bv_omega
  have q5a : (s.sp + 5#13 = 8191#13) = False := by simp; bv_omega
  have q5b : (8189#13 < s.sp + 5#13) = False := by simp; bv_omega
  have q5c : (s.sp + 5#13 = 0#13) = False := by simp; bv_omega
  have q5d : (s.sp + 5#13 < 2#13) = False := by simp; bv_omega
  have q6a : (s.sp + 6#13 = 8191#13) = False := by simp; bv_omega
  have q6b : (8189#13 < s.sp + 6#13) = False := by simp; bv_omega
  have q6c : (s.sp + 6#13 = 0#13) = False := by simp; bv_omega
  have q6d : (s.sp + 6#13 < 2#13) = False := by simp; bv_omega
  have q7a : (s.sp + 7#13 = 8191#13) = False := by simp; bv_omega
  have q7b : (8189#13 < s.sp + 7#13) = False := by simp; bv_omega
  have q7c : (s.sp + 7#13 = 0#13) = False := by simp; bv_omega
  have q7d : (s.sp + 7#13 < 2#13) = False := by simp; bv_omega
  have q8a : (s.sp + 8#13 = 8191#13) = False := by simp; bv_omega
  have q8b : (8189#13 < s.sp + 8#13) = False := by simp; bv_omega
  have q8c : (s.sp + 8#13 = 0#13) = False := by simp; bv_omega
  have q8d : (s.sp + 8#13 < 2#13) = False := by simp; bv_omega
  have q8190a : (s.sp + 8190#13 = 8191#13) = False := by simp; bv_omega
  have q8190b : (8189#13 < s.sp + 8190#13) = False := by simp; bv_omega
  have q8191a : (s.sp + 8191#13 = 8191#13) = False := by simp; bv_omega
  have q8191b : (8189#13 < s.sp + 8191#13) = False := by simp; bv_omega
  have q8191c : (s.sp + 8191#13 = 0#13) = False := by simp; bv_omega
  have z0 : (s.sp = 8191#13) = False := by simp; bv_omega
  have z1 : (8189#13 < s.sp) = False := by simp; bv_omega
  have z2 : (s.sp = 0#13) = False := by simp; bv_omega
  have z3 : (s.sp < 2#13) = False := by simp; bv_omega
  simp only [BitVec.sub_eq_add_neg] at hret0 hret1
  simp at hret0 hret1 hch hrow hcol hpend hlrow hlcol hesc hcap hc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hc
  have r4 : Room 4 s.dev := Room.down hroom
  have r3 : Room 3 s.dev := Room.down r4
  have r2 : Room 2 s.dev := Room.down r3
  have r1 : Room 1 s.dev := Room.down r2
  have r0 : Room 0 s.dev := Room.down r1
  have hr8' : row < 8#8 := hr8
  have hb1 : (row >>> 1 >>> 1) + 58#8 < 64#8 := by bv_omega
  have hb2 : (row >>> 2) + 58#8 < 64#8 := by bv_omega
  by_cases y1 : lrow = row
  · by_cases y2 : lcol = col
    · by_cases w : col = 31#8 <;> cases hsel : s.sel <;> (try subst w) <;>
        conb_case 139
    · by_cases w : col = 31#8 <;> cases hsel : s.sel <;> (try subst w) <;>
        conb_case 153
  · by_cases w : col = 31#8 <;> cases hsel : s.sel <;> (try subst w) <;>
      conb_case 153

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
`K_SAVBANK`. The flash, extended RAM, frame buffer and code do not change.
`putc_wrap` and `conbyte_plain` put together. -/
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
  obtain ⟨hE, -, hsram, -, -, -, hR, hexit⟩ :=
    putc_wrap m c h h1 h2 h3 h4 h5 h6 hkcon hA hdeep hroom
  generalize hs : run quiet 45 m = s at hE hsram hR hexit
  have rd : ∀ i : BitVec 13, i ≠ 118 → i ≠ 7178 → i ≠ 7179 → i ≠ 7180 → i ≠ 7177 → i ≠ 127 →
      s.dev.sram.read i = m.dev.sram.read i := by
    intro i a1 a2 a3 a4 a5 a6
    rw [hsram]
    repeat (rw [Mem.read_write_ne _ _ (by intro e; subst e; simp_all)])
  obtain ⟨nb, hX, r1, r2, r3, r4, r5, r6, r7⟩ := conbyte_plain s c row col lrow lcol hE
    (by rw [hsram]; simp) (by rw [rd _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hrow)
    (by rw [rd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcol)
    (by rw [rd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpend)
    (by rw [rd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlrow)
    (by rw [rd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlcol)
    (by rw [rd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hesc)
    (by rw [rd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hcap)
    hr8 hc32 hc hR
  obtain ⟨hRet, hb, hpg, hsr⟩ := hexit _ hX
  refine ⟨45 + nb + 14, ?_⟩
  show let m' := run quiet (45 + nb + 14) m; _
  rw [run_add' quiet (45 + nb) 14, run_add' quiet 45 nb, hs]
  generalize run quiet nb s = t at hX r1 r2 r3 r4 r5 r6 r7 hRet hb hpg hsr ⊢
  have n127 : (127 : BitVec 13) ≠ scrIdx row col :=
    fun e => scr_ne row col 127 hr8 (Or.inr (by decide)) e.symm
  refine ⟨hRet, hb, hpg, by rw [hsr]; exact r1, ?_, by rw [hsr]; exact r2, by rw [hsr]; exact r3,
    by rw [hsr]; exact r4, fun e => by rw [hsr]; exact r5 e,
    fun e => by rw [hsr]; exact r6 e, ?_⟩
  · rw [hsr, r7 127 n127 (by decide), hsram]; simp
  · intro i a1 a2 a3 a4
    rw [hsr, r7 i a1 a2]
    exact rd i a3 (fun e => a2 (by subst e; decide)) (fun e => a2 (by subst e; decide))
      (fun e => a2 (by subst e; decide)) (fun e => a2 (by subst e; decide)) a4

end Devices
