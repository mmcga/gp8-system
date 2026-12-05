import Gp8.Theorems
import Gp8.Protection
import Gp8.Chkbuf
import Gp8.Entry
import Gp8.Ustart
import Gp8.Tick
import Gp8.TickUser
import Gp8.Hook
import Gp8.Isolation
import Gp8.Ticks
import Gp8.Checksum
import Gp8.Fs
import Gp8.EntryTicks
import Gp8.ConsoleNewline
import Gp8.ConsoleLoop
import Gp8.ConsoleFF

/-!
# The axioms the headline theorems rest on

Each `#guard_msgs` below fails the build (`lake build`) if a theorem's
axioms differ from the list written above it. Every list holds only Lean's
standard `propext`, `Classical.choice` and `Quot.sound`. A `sorry`
anywhere beneath one of these theorems would add `sorryAx`, and
`native_decide` would add `Lean.ofReduceBool`, so either fails the build
here.
-/

/-- info: 'Machine.user_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.user_code

/-- info: 'Machine.user_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.user_entry

/-- info: 'Machine.user_kstack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.user_kstack

/-- info: 'Devices.user_kernel_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.user_kernel_ram

/-- info: 'Machine.u_chkbuf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.u_chkbuf

/-- info: 'Machine.u_chkbuf_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.u_chkbuf_safe

/-- info: 'Machine.chkbuf_no_kernel_bank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Machine.chkbuf_no_kernel_bank

/-- info: 'Machine.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.entry

/-- info: 'Machine.u_rte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.u_rte

/-- info: 'Machine.u_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.u_start

/-- info: 'Machine.u_start_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.u_start_user

/-- info: 'Machine.tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.tick

/-- info: 'Machine.tick_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.tick_kernel

/-- info: 'Machine.tick_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.tick_user

/-- info: 'Machine.tick_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.tick_hook

/-- info: 'Machine.hook_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.hook_return

/-- info: 'Machine.entry_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.entry_fault

/-- info: 'Devices.isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.isolation

/-- info: 'Devices.isolation_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.isolation_ticks

/-- info: 'Checksum.csum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Checksum.csum_one

/-- info: 'Checksum.csum_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Checksum.csum_two_iff

/-- info: 'Checksum.csum_swap_odd_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Checksum.csum_swap_odd_dist

/-- info: 'GpFs.replace_crash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GpFs.replace_crash

/-- info: 'GpFs.create_crash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GpFs.create_crash

/-- info: 'GpFs.delete_crash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GpFs.delete_crash

/-- info: 'GpFs.rename_crash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GpFs.rename_crash

/-- info: 'GpFs.compact_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GpFs.compact_atomic

/-- info: 'GpFs.repair_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GpFs.repair_ok

/-- info: 'Devices.sim_execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.sim_execute

/-- info: 'Devices.tick_kernel_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.tick_kernel_dev

/-- info: 'Devices.kernel_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.kernel_ticks

/-- info: 'Devices.ustart_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ustart_ticks

/-- info: 'Devices.ustart_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ustart_program

/-- info: 'Devices.entry_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.entry_ready

/-- info: 'Devices.entry_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.entry_ticks

/-- info: 'Devices.entry_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.entry_end

/-- info: 'Devices.fwrite_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.fwrite_call

/-- info: 'Devices.ferase_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ferase_call

/-- info: 'Devices.fread_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.fread_call

/-- info: 'Devices.version_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.version_call

/-- info: 'Devices.kbhit_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.kbhit_call

/-- info: 'Devices.getc_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.getc_call

/-- info: 'Devices.putc_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.putc_plain

/-- info: 'Devices.conbyte_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_plain

/-- info: 'Devices.putc_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.putc_wrap

/-- info: 'Devices.conbyte_nul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_nul

/-- info: 'Devices.conbyte_esc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc

/-- info: 'Devices.conbyte_bel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_bel

/-- info: 'Devices.conbyte_esc_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_y

/-- info: 'Devices.conbyte_esc_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_c

/-- info: 'Devices.conbyte_esc_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_d

/-- info: 'Devices.conbyte_esc_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_row

/-- info: 'Devices.conbyte_esc_glyph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_glyph

/-- info: 'Devices.conbyte_esc_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_flags

/-- info: 'Devices.conbyte_cr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_cr

/-- info: 'Devices.conbyte_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_bs

/-- info: 'Devices.conbyte_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_tab

/-- info: 'Devices.conbyte_esc_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_col

/-- info: 'Devices.conbyte_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_lf

/-- info: 'Devices.conbyte_tab_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_tab_wrap

/-- info: 'Devices.conbyte_plain_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_plain_wrap

/-- info: 'Devices.clreol_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.clreol_step

/-- info: 'Devices.ClrInv.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ClrInv.loop

/-- info: 'Devices.esck_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.esck_finish

/-- info: 'Devices.conbyte_esc_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_esc_k

/-- info: 'Devices.clear_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.clear_step

/-- info: 'Devices.clear_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.clear_last

/-- info: 'Devices.ClearRows.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ClearRows.loop

/-- info: 'Devices.ff_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ff_head

/-- info: 'Devices.ff_head_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ff_head_room

/-- info: 'Devices.ff_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.ff_tail

/-- info: 'Devices.conbyte_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Devices.conbyte_ff
