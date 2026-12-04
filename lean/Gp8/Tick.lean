import Gp8.Entry

/-!
# The tick handler, from `0x0008` to its `RTI`

A program enters the kernel through `0x0080` (`Entry.lean`) or through the
tick interrupt at `0x0008`. This file is about the second, when the tick
interrupts the kernel itself: the case the proofs of `Entry.lean` and
`Chkbuf.lean` set aside by assuming that no interrupt arrives.

Interrupt entry (spec/isa.md §8) pushes the PC, saves SEL and PAGE, selects
A and jumps to the vector, `PSH; SEL; PSH; JP irq`. The handler `irq`
(`kernel/kernel.asm`) saves BANK, counts the tick in bank 255 (`K_TICKS`,
hundredths 0-99, carrying into the 32-bit `K_SECS`), and, if the program
set a hook (`K_HOOK+1` ≠ 0), checks whether the program or the kernel was
interrupted: the return address's high byte is below `0x60` in the kernel.
The kernel is never handed to the hook, and it returns through
`irq_hookret` and `irq_regs`; without a hook it returns directly.

`tick`: from `0x0008`, just after interrupt entry from kernel mode, with a
hook or without, the kernel's code, as it is in the kernel image, executes
its `RTI` and returns to the interrupted instruction with A, B, SEL, PAGE,
MODE, BANK, the kernel stack, EPC, SMODE, CAUSE, FADDR, the code and the
user stack as they were. It writes only the tick's cells and its own
scratch cells in bank 255, and the counters advance by one hundredth.

`tick_kernel` states the same from the interrupted machine itself: run
from interrupt entry (`cycle_interrupt`), the handler leaves the registers
and stack cells it lists as they were, apart from those RAM cells. LAT,
IR, IMODE, SSEL, SPAGE and the stack cells above SP are not stated. The hook path when a program was interrupted is not covered.

The RAM is any bus whose bank-255 window is plain memory (`TickRam`); the
reference devices are one (`Devices.tickRam`). `make test` checks that
`vectorCode` and `irqCode` are the kernel's.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

/-- A bus whose bank-255 window (`0x80`-`0xFF` with BANK = 255) is plain
memory. `val d bank a` is the RAM cell that address `a` reaches with
BANK = `bank` in state `d`. Reading the window changes nothing and gives
`val`; writing a window cell changes that cell and no other cell, in any
bank; device cycles and the interrupt controller's acknowledge and return
leave every cell alone. -/
structure TickRam where
  val : σ → Byte → Byte → Byte
  read : ∀ d a, 0x80 ≤ a → bus.ramRead d 0xFF a = (val d 0xFF a, d)
  write_same : ∀ d a v, 0x80 ≤ a → val (bus.ramWrite d 0xFF a v) 0xFF a = v
  write_other : ∀ d a v a', 0x80 ≤ a → a' ≠ a →
    val (bus.ramWrite d 0xFF a v) 0xFF a' = val d 0xFF a'
  write_bank : ∀ d a v bank a', 0x80 ≤ a → bank ≠ 0xFF →
    val (bus.ramWrite d 0xFF a v) bank a' = val d bank a'
  cycle : ∀ d bank a, val (bus.cycle d) bank a = val d bank a
  irqReturn : ∀ d bank a, val (bus.irqReturn d) bank a = val d bank a
  irqAcknowledge : ∀ d bank a, val (bus.irqAcknowledge d) bank a = val d bank a

/-- The interrupt vector (`IRQ_VECTOR`). -/
def vectorAddr : Word := 0x0008

/-- The vector's bytes: `PSH; SEL; PSH; JP irq`. -/
def vectorCode : List Byte :=
  [Op.psh.byte, Op.sel.byte, Op.psh.byte, Op.ldy.byte, 0xEA, Op.ldx.byte, 0x05, Op.gto.byte]

/-- Where `irq` starts. -/
def irqAddr : Word := 0x05EA

/-- irq's bytes, `irqAddr` to the last `RTI` (through `irq_hookret` and
`irq_regs`). -/
def irqCode : List Byte :=
  [Op.gbk.byte, Op.psh.byte, Op.ldx.byte, 0xFF, Op.sbk.byte, Op.ldy.byte, 0xF8, Op.rea.byte,
   Op.inc.byte, Op.wri.byte, Op.ldy.byte, 0x64, Op.equ.byte, Op.ldy.byte, 0x22, Op.jz.byte,
   Op.ldx.byte, 0x00, Op.ldy.byte, 0xF8, Op.wri.byte, Op.ldy.byte, 0xF9, Op.rea.byte,
   Op.inc.byte, Op.wri.byte, Op.ldy.byte, 0x15, Op.jnz.byte, Op.ldy.byte, 0xFA, Op.rea.byte,
   Op.inc.byte, Op.wri.byte, Op.ldy.byte, 0x0D, Op.jnz.byte, Op.ldy.byte, 0xFB, Op.rea.byte,
   Op.inc.byte, Op.wri.byte, Op.ldy.byte, 0x05, Op.jnz.byte, Op.ldy.byte, 0xFC, Op.rea.byte,
   Op.inc.byte, Op.wri.byte, Op.ldr.byte, 0xFE, Op.ldy.byte, 0x61, Op.jz.byte, Op.pop.byte,
   Op.ldy.byte, 0xC2, Op.wri.byte, Op.pop.byte, Op.ldy.byte, 0xC1, Op.wri.byte, Op.pop.byte,
   Op.ldy.byte, 0xC0, Op.wri.byte, Op.pop.byte, Op.ldy.byte, 0xC3, Op.wri.byte, Op.pek.byte,
   Op.ldy.byte, 0x60, Op.ltu.byte, Op.ldy.byte, 0xFF, Op.wri.byte, Op.ldr.byte, 0xC3,
   Op.psh.byte, Op.ldr.byte, 0xFF, Op.ldy.byte, 0x28, Op.jnz.byte, Op.ldy.byte, 0x07,
   Op.gsr.byte, Op.ldy.byte, 0x1F, Op.ltu.byte, Op.ldy.byte, 0x1F, Op.jz.byte, Op.ldx.byte,
   0x01, Op.ldy.byte, 0xFF, Op.wri.byte, Op.clr.byte, Op.ldy.byte, 0x08, Op.ssr.byte,
   Op.ldx.byte, 0x08, Op.ssr.byte, Op.ldr.byte, 0xFD, Op.ldy.byte, 0x01, Op.ssr.byte,
   Op.ldr.byte, 0xFE, Op.ldy.byte, 0x02, Op.ssr.byte, Op.ldx.byte, 0x01, Op.ldy.byte, 0x05,
   Op.ssr.byte, Op.clr.byte, Op.sbk.byte, Op.sel.byte, Op.rte.byte, Op.ldx.byte, 0xFF,
   Op.sbk.byte, Op.ldx.byte, 0x00, Op.ldy.byte, 0xFF, Op.wri.byte, Op.clr.byte, Op.ldy.byte,
   0x01, Op.lda.byte, Op.skz.byte, Op.sel.byte, Op.sel.byte, Op.ldr.byte, 0xC1, Op.sel.byte,
   Op.ldr.byte, 0xC0, Op.psh.byte, Op.ldr.byte, 0xC2, Op.sbk.byte, Op.pop.byte, Op.rti.byte,
   Op.pop.byte, Op.sbk.byte, Op.pop.byte, Op.sel.byte, Op.pop.byte, Op.rti.byte]

/-- The bank-255 cells the handler may write: `tk_a`, `tk_b`, `tk_bank`,
`tk_pcl` (`0xC0`-`0xC3`), `K_TICKS` (`0xF8`), `K_SECS` (`0xF9`-`0xFC`) and
`tk_busy` (`0xFF`). -/
def tickCells : List Byte := [0xC0, 0xC1, 0xC2, 0xC3, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC, 0xFF]

/-- The seconds in `K_SECS`, 32 bits little-endian. -/
def TickRam.secs {bus : Bus σ} (tr : TickRam bus) (d : σ) : Nat :=
  (tr.val d 0xFF 0xF9).toNat + 256 * (tr.val d 0xFF 0xFA).toNat +
    65536 * (tr.val d 0xFF 0xFB).toNat + 16777216 * (tr.val d 0xFF 0xFC).toNat

section exec
variable (m : Machine σ)
theorem exec_gbk (h : m.ir = Op.gbk.byte) : execute bus m = m.setX m.bank := by
  simp [execute, h]
theorem exec_sbk (h : m.ir = Op.sbk.byte) : execute bus m = { m with bank := m.x } := by
  simp [execute, h]
theorem exec_inc (h : m.ir = Op.inc.byte) : execute bus m = m.setX (m.x + 1) := by
  simp [execute, h]
theorem exec_lda (h : m.ir = Op.lda.byte) : execute bus m = m.setX m.a := by
  simp [execute, h]
theorem exec_skz (h : m.ir = Op.skz.byte) :
    execute bus m = if m.x = 0 then { m with pc := m.pc + 1 } else m := by
  simp [execute, h]
theorem exec_rea (hk : m.mode = false) (h : m.ir = Op.rea.byte) :
    execute bus m = (m.ramRead bus m.y).2.setX (m.ramRead bus m.y).1 := by
  simp [execute, h, ramLoad, ramOk, hk]
theorem exec_pek (h : m.ir = Op.pek.byte) :
    execute bus m = if m.sp = 0 then m else m.setX (m.stack.read (m.sp - 1)) := by
  simp [execute, h]
theorem exec_rti (hk : m.mode = false) (h : m.ir = Op.rti.byte) :
    execute bus m = if m.sp < 2 then m.raise .popEmpty else
      { m with sp := m.sp - 2, lat := m.stack.read (m.sp - 1),
               pc := m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1),
               sel := m.ssel, page := m.spage, dev := bus.irqReturn m.dev }.switchMode m.imode := by
  simp [execute, h, hk]
end exec

/-- The steps every path needs. -/
macro "tick_run" : tactic => `(tactic|
  simp (config := { maxSteps := 4000000 }) [run, cycle_noirq, exec_sel, exec_ldx, exec_ldy,
    exec_psh, exec_pop, exec_gto, exec_gbk, exec_sbk, exec_inc, exec_lda, exec_skz, exec_rea,
    exec_wri, exec_ldr, exec_pek, exec_rti, exec_equ, exec_ltu, exec_jz, exec_jnz, exec_clr,
    ramRead, x, y, setX, setY, jumpBy, Byte.ofBool, switchMode, *] <;>
    (repeat' apply And.intro) <;> intros <;> simp_all <;> bv_omega)

-- The longest path (a hook set, a carry into K_SECS+3) runs 87 instructions
-- through `simp`.
set_option maxHeartbeats 8000000 in
/-- The tick handler, when it interrupted the kernel. The machine is at
`0x0008` just after interrupt entry from kernel mode (spec/isa.md §8):
kernel mode, SEL = 0, IMODE = kernel, and the return address on the kernel
stack (high byte at `sp - 2`, below `0x60`: kernel code), with room for the
three bytes the handler pushes. No further interrupt is requested
(`hirq`, as in `Entry.lean` and `Chkbuf.lean`; entry has cleared the
tick's enable, and only the `RTI` sets it again).

Then, with a hook set or not, the handler's code reaches its `RTI` and
returns to the interrupted instruction in kernel mode, with A, B, SEL
(`ssel`), PAGE (`spage`) and BANK restored, the return address popped and
the rest of the kernel stack unchanged, and EPC, SMODE, CAUSE, FADDR, the
code, the user stack, the fault state, WAIT, SPW and WRITE as they were.
`K_TICKS` counts hundredths, wrapping from 99 to 0 into `K_SECS`, which
counts modulo `2^32`; with a hook set, `tk_busy` ends 0 (the hook does not
run); every RAM cell outside `tickCells` of bank 255 is unchanged. -/
theorem tick (m : Machine σ) (tr : TickRam bus)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc = vectorAddr)
    (hsel : m.sel = false) (himode : m.imode = false)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hsp : 2 ≤ m.sp.toNat) (hroom : m.sp.toNat ≤ 8188)
    (hret : m.stack.read (m.sp - 2) < 0x60) :
    ∃ n, let m' := run bus n m
      m'.pc = m.stack.read (m.sp - 2) ++ m.stack.read (m.sp - 1) ∧ m'.state = .fetch ∧
      m'.mode = false ∧ m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.ssel ∧ m'.page = m.spage ∧
      m'.bank = m.bank ∧ m'.sp = m.sp - 2 ∧
      (∀ i, i < m.sp - 2 → m'.stack.read i = m.stack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.osp = m.osp ∧ m'.ostack = m.ostack ∧
      m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧ m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (tr.val m.dev 0xFF 0xFE ≠ 0 → tr.val m'.dev 0xFF 0xFF = 0) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) := by
  -- (in the form simp leaves the code's bytes in: 255#8 is bank 255)
  have r : ∀ d a, 128#8 ≤ a → bus.ramRead d 255#8 a = (tr.val d 255#8 a, d) := tr.read
  have ws : ∀ d a v, 128#8 ≤ a → tr.val (bus.ramWrite d 255#8 a v) 255#8 a = v := tr.write_same
  have wo : ∀ d a v a', 128#8 ≤ a → a' ≠ a →
      tr.val (bus.ramWrite d 255#8 a v) 255#8 a' = tr.val d 255#8 a' := tr.write_other
  have wb : ∀ d a v bank a', 128#8 ≤ a → bank ≠ 255#8 →
      tr.val (bus.ramWrite d 255#8 a v) bank a' = tr.val d bank a' := tr.write_bank
  have hcy := tr.cycle
  have hrt := tr.irqReturn
  simp only [CodeAt, vectorCode, irqCode, vectorAddr, irqAddr] at hvec hcode hpc
  simp at hvec hcode hpc
  have s1 : m.sp ≠ 8191 := by bv_omega
  have s2 : m.sp + 1 ≠ 8191 := by bv_omega
  have s3 : m.sp + 2 ≠ 8191 := by bv_omega
  have s4 : m.sp + 3 ≠ 0 := by bv_omega
  have s5 : m.sp + 2 ≠ 0 := by bv_omega
  have s6 : m.sp + 1 ≠ 0 := by bv_omega
  have s7 : m.sp ≠ 0 := by bv_omega
  have s8 : m.sp - 1 ≠ 0 := by bv_omega
  have s9 : m.sp - 1 ≠ 8191 := by bv_omega
  have e1 : m.sp + 3 - 1 = m.sp + 2 := by bv_omega
  have e2 : m.sp + 2 - 1 = m.sp + 1 := by bv_omega
  have e3 : m.sp + 1 - 1 = m.sp := by bv_omega
  have e4 : m.sp - 1 + 1 = m.sp := by bv_omega
  have e5 : m.sp - 1 - 1 = m.sp - 2 := by bv_omega
  have d1 : m.sp ≠ m.sp - 1 := by bv_omega
  have d2 : m.sp ≠ m.sp - 2 := by bv_omega
  have d3 : m.sp + 1 ≠ m.sp - 1 := by bv_omega
  have d4 : m.sp + 1 ≠ m.sp - 2 := by bv_omega
  have d5 : m.sp + 2 ≠ m.sp - 1 := by bv_omega
  have d6 : m.sp + 2 ≠ m.sp - 2 := by bv_omega
  have d7 : m.sp - 1 ≠ m.sp - 2 := by bv_omega
  have l2 : ¬ m.sp < 2 := by bv_omega
  have f2 : m.sp + 1 + 1 = m.sp + 2 := by bv_omega
  have f3 : m.sp + 2 + 1 = m.sp + 3 := by bv_omega
  have i0 : ∀ i, i < m.sp - 2 → m.sp ≠ i := by intros; bv_omega
  have i1 : ∀ i, i < m.sp - 2 → m.sp + 1 ≠ i := by intros; bv_omega
  have i2 : ∀ i, i < m.sp - 2 → m.sp + 2 ≠ i := by intros; bv_omega
  have i3 : ∀ i, i < m.sp - 2 → m.sp - 1 ≠ i := by intros; bv_omega
  simp only [ne_eq] at s1 s2 s3 s4 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 d7 i0 i1 i2 i3
  simp at s1 s2 s3 s4 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 d7 e1 e2 e3 e4 e5 l2 f2 f3 i0 i1 i2 i3
  have l2' : ¬ m.sp < 2#13 := by bv_omega
  have hret' : m.stack.read (m.sp - 2#13) < 96#8 := hret
  clear hsp hroom hret
  simp only [TickRam.secs, tickCells]
  generalize ht : tr.val m.dev 255#8 248#8 = t
  generalize hs0 : tr.val m.dev 255#8 249#8 = u0
  generalize hs1 : tr.val m.dev 255#8 250#8 = u1
  generalize hs2 : tr.val m.dev 255#8 251#8 = u2
  generalize hs3 : tr.val m.dev 255#8 252#8 = u3
  generalize hh : tr.val m.dev 255#8 254#8 = hook
  -- a whole second?  then how far the carry goes;  then the hook
  by_cases c0 : t + 1#8 = 100#8
  · have c0' : t = 99#8 := by bv_omega
    by_cases c1 : u0 + 1#8 = 0#8
    · by_cases c2 : u1 + 1#8 = 0#8
      · by_cases c3 : u2 + 1#8 = 0#8
        · by_cases h0 : hook = 0#8
          · exact ⟨52, by tick_run⟩
          · exact ⟨87, by tick_run⟩
        · by_cases h0 : hook = 0#8
          · exact ⟨48, by tick_run⟩
          · exact ⟨83, by tick_run⟩
      · by_cases h0 : hook = 0#8
        · exact ⟨42, by tick_run⟩
        · exact ⟨77, by tick_run⟩
    · by_cases h0 : hook = 0#8
      · exact ⟨36, by tick_run⟩
      · exact ⟨71, by tick_run⟩
  · have c0' : ¬ t = 99#8 := by bv_omega
    by_cases h0 : hook = 0#8
    · exact ⟨27, by tick_run⟩
    · exact ⟨62, by tick_run⟩

/-- `K_TICKS` stays a count of hundredths. -/
theorem tick_hundredths (t : Byte) (h : t < 100) : (if t = 99 then 0 else t + 1) < (100 : Byte) := by
  split <;> bv_omega

/-! ## From interrupt entry -/

/-- A cycle in which an interrupt is due is interrupt entry (§8). -/
theorem cycle_interrupt (m : Machine σ) (h : m.stopped = false)
    (hd : m.interruptDue bus = true) : m.cycle bus = finish bus (m.enterInterrupt bus) := by
  simp [cycle, h, hd]

/-- Interrupt entry from kernel mode, in state FETCH with room on the
kernel stack, is what `tick` assumes: at `0x0008` in kernel mode with
SEL = 0 and IMODE = kernel, PC pushed, SEL and PAGE in SSEL and SPAGE,
everything else as it was. -/
theorem enter_kernel (m : Machine σ) (hk : m.mode = false) (hs : m.state = .fetch)
    (hroom : m.sp.toNat ≤ 8189) :
    let m1 := finish bus (m.enterInterrupt bus)
    m1.mode = false ∧ m1.state = .fetch ∧ m1.pc = vectorAddr ∧ m1.sel = false ∧
      m1.imode = false ∧ m1.ssel = m.sel ∧ m1.spage = m.page ∧ m1.sp = m.sp + 2 ∧
      m1.stack = (m.stack.write m.sp ((m.pc >>> 8).setWidth 8)).write (m.sp + 1)
        (m.pc.setWidth 8) ∧
      m1.a = m.a ∧ m1.b = m.b ∧ m1.bank = m.bank ∧ m1.code = m.code ∧
      m1.epc = m.epc ∧ m1.smode = m.smode ∧ m1.cause = m.cause ∧ m1.faddr = m.faddr ∧
      m1.osp = m.osp ∧ m1.ostack = m.ostack ∧ m1.fault = m.fault ∧ m1.wait = m.wait ∧
      m1.spw = m.spw ∧ m1.write = m.write ∧ m1.dev = bus.cycle (bus.irqAcknowledge m.dev) := by
  have h1 : ¬ 8189#13 < m.sp := by bv_omega
  simp [enterInterrupt, hk, hs, h1, switchMode, vectorAddr]

-- `tick` again, with its states given by `enter_kernel`.
set_option maxHeartbeats 1000000 in
/-- The tick, from the kernel it interrupted. `m` is a machine in kernel
mode, in state FETCH, at an address below `0x6000`, with room for the five
bytes entry and the handler push. Interrupt entry (`cycle_interrupt`)
gives `finish bus (m.enterInterrupt bus)`; with no further interrupt
requested (`hirq`, as in `Entry.lean` and `Chkbuf.lean`), the handler
returns to `m.pc` in kernel mode with these as they were in `m`
(not LAT, IR, IMODE, SSEL, SPAGE or the cells above SP): A, B, SEL, PAGE, BANK, SP and the
kernel stack below it, EPC, SMODE, CAUSE, FADDR, the code, the user stack,
the fault state, WAIT, SPW and WRITE. RAM is as it was in `m` apart from
the tick's cells (`tickCells` of bank 255): the counters advance by one
hundredth, and the hook does not run. -/
theorem tick_kernel (m : Machine σ) (tr : TickRam bus)
    (hirq : ∀ d, bus.irqRequested d = false)
    (hk : m.mode = false) (hs : m.state = .fetch) (hpc : m.pc < 0x6000)
    (hvec : CodeAt m.code vectorAddr vectorCode) (hcode : CodeAt m.code irqAddr irqCode)
    (hroom : m.sp.toNat ≤ 8186) :
    ∃ n, let m' := run bus n (finish bus (m.enterInterrupt bus))
      m'.pc = m.pc ∧ m'.state = .fetch ∧ m'.mode = false ∧
      m'.a = m.a ∧ m'.b = m.b ∧ m'.sel = m.sel ∧ m'.page = m.page ∧ m'.bank = m.bank ∧
      m'.sp = m.sp ∧ (∀ i, i < m.sp → m'.stack.read i = m.stack.read i) ∧
      m'.epc = m.epc ∧ m'.smode = m.smode ∧ m'.cause = m.cause ∧ m'.faddr = m.faddr ∧
      m'.code = m.code ∧ m'.osp = m.osp ∧ m'.ostack = m.ostack ∧
      m'.fault = m.fault ∧ m'.wait = m.wait ∧ m'.spw = m.spw ∧ m'.write = m.write ∧
      tr.val m'.dev 0xFF 0xF8 =
        (if tr.val m.dev 0xFF 0xF8 = 99 then 0 else tr.val m.dev 0xFF 0xF8 + 1) ∧
      tr.secs m'.dev =
        (if tr.val m.dev 0xFF 0xF8 = 99 then (tr.secs m.dev + 1) % 2 ^ 32 else tr.secs m.dev) ∧
      (∀ bank a, bank ≠ 0xFF → tr.val m'.dev bank a = tr.val m.dev bank a) ∧
      (∀ a, a ∉ tickCells → tr.val m'.dev 0xFF a = tr.val m.dev 0xFF a) := by
  obtain ⟨k1, s1, pc1, sel1, im1, ssel1, spage1, sp1, st1, a1, b1, bank1, code1, epc1, smode1,
    cause1, faddr1, osp1, ostack1, fault1, wait1, spw1, write1, dev1⟩ :=
    enter_kernel bus m hk hs (by omega)
  generalize finish bus (m.enterInterrupt bus) = m1 at *
  have d0 : m.sp + 1 ≠ m.sp := by bv_omega
  have e2 : m.sp + 2 - 2 = m.sp := by bv_omega
  have e1 : m.sp + 2 - 1 = m.sp + 1 := by bv_omega
  have hret : m1.stack.read (m1.sp - 2) < 0x60 := by
    rw [st1, sp1, e2, Mem.read_write_ne _ _ d0, Mem.read_write_self]
    bv_omega
  have hv : ∀ d bank a, tr.val (bus.cycle (bus.irqAcknowledge d)) bank a = tr.val d bank a := by
    intro d bank a; rw [tr.cycle, tr.irqAcknowledge]
  obtain ⟨n, h⟩ := tick bus m1 tr hirq k1 s1 pc1 sel1 im1 (code1 ▸ hvec) (code1 ▸ hcode)
    (by rw [sp1]; bv_omega) (by rw [sp1]; bv_omega) hret
  refine ⟨n, ?_⟩
  simp only [st1, sp1, e1, e2, Mem.read_write_self, Mem.read_write_ne _ _ d0, word_halves,
    a1, b1, ssel1, spage1, bank1, epc1, smode1, cause1, faddr1, code1, osp1, ostack1, fault1,
    wait1, spw1, write1, dev1, hv, TickRam.secs] at h ⊢
  obtain ⟨hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', hstk', hepc', hsmode',
    hcause', hfaddr', hcode', hosp', hostack', hfault', hwait', hspw', hwrite', ht', hsecs', -,
    hbk', hcl'⟩ := h
  refine ⟨hpc', hst', hmode', ha', hb', hsel', hpage', hbank', hsp', ?_, hepc', hsmode',
    hcause', hfaddr', hcode', hosp', hostack', hfault', hwait', hspw', hwrite', ht', hsecs',
    hbk', hcl'⟩
  intro i hi
  rw [hstk' i hi]
  have n0 : m.sp ≠ i := by bv_omega
  have n1 : m.sp + 1 ≠ i := by bv_omega
  rw [Mem.read_write_ne _ _ n1, Mem.read_write_ne _ _ n0]

end Machine

/-! ## The reference devices' bank 255 is plain memory -/

namespace Devices

/-- The memory cell that address `a` reaches with BANK = `bank` (§3.3):
SRAM, extended RAM or the frame buffer. Device registers (bank 127) and
unmapped banks are not RAM; they read as 0 here. -/
def cell (d : Devices) (bank a : Byte) : Byte :=
  let off : BitVec 7 := a.setWidth 7
  if a < 0x80 then d.sram.read (0#6 ++ off)
  else if bank < 64 then d.sram.read ((bank ^^^ 1).setWidth 6 ++ off)
  else if 128 ≤ bank then d.xram.read ((bank ^^^ 1).setWidth 7 ++ off)
  else if bank < 72 then d.fb.read ((bank - 64).setWidth 3 ++ off)
  else 0

/-- Below `0x80` a cell is the common one `Entry.lean` reads, in every
bank: `tick_kernel`'s RAM clauses compose with `Devices.commonRam`. -/
theorem cell_common (d : Devices) (bank a : Byte) (ha : a < 0x80) :
    cell d bank a = common d a := by
  have h : a < 128#8 := ha
  simp [cell, common, h]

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

/-- The high banks' windows are separate blocks of extended RAM. -/
theorem xblock_ne : ∀ bank : Byte, 128 ≤ bank → bank ≠ 255 →
    (bank ^^^ 1).setWidth 7 ≠ ((255 : Byte) ^^^ 1).setWidth 7 := by
  decide +kernel

/-- The reference devices satisfy `TickRam`, so `tick` and `tick_kernel`
hold for them. -/
def tickRam : Machine.TickRam bus where
  val := cell
  read d a ha := by
    have h : ¬ a < 128#8 := by bv_omega
    simp [bus, ramRead, cell, h]
  write_same d a v ha := by
    have h : ¬ a < 128#8 := by bv_omega
    simp [bus, ramWrite, cell, h]
  write_other d a v a' ha hne := by
    have h : ¬ a < 128#8 := by bv_omega
    by_cases h' : a' < 128#8
    · simp [bus, ramWrite, cell, h, h']
    · have hoff : a.setWidth 7 ≠ a'.setWidth 7 := by
        intro e; apply hne
        have := congrArg BitVec.toNat e
        simp [BitVec.toNat_setWidth] at this
        apply BitVec.eq_of_toNat_eq
        bv_omega
      simp [bus, ramWrite, cell, h, h', Mem.read_write_ne _ _ (append_ne_low hoff)]
  write_bank d a v bank a' ha hb := by
    have h : ¬ a < 128#8 := by bv_omega
    have hb' : bank ≠ 255#8 := hb
    by_cases h1 : a' < 128#8
    · simp [bus, ramWrite, cell, h, h1]
    by_cases h2 : bank < 64#8
    · simp [bus, ramWrite, cell, h, h1, h2]
    by_cases h3 : 128#8 ≤ bank
    · have hne := append_ne_high (q := a.setWidth 7) (q' := a'.setWidth 7)
        (Ne.symm (xblock_ne bank h3 hb))
      simp at hne
      simp [bus, ramWrite, cell, h, h1, h2, h3, Mem.read_write_ne _ _ hne]
    · simp [bus, ramWrite, cell, h, h1, h2, h3]
  cycle d bank a := by simp [bus, cell, cycle_sram, cycle_xram, cycle_fb]
  irqReturn d bank a := by simp [bus, cell]
  irqAcknowledge d bank a := by simp [bus, cell]

end Devices
