import Gp8.Fs.Flash
import Gp8.Fs.Mount
import Gp8.Fs.Inv
import Gp8.Fs.Ops
import Gp8.Fs.Repair
import Gp8.Fs.Replace

/-!
# GPFS crash safety

A model of the GP8K flash file system (`kernel/fs.asm`, spec/kernel.md §6)
and proofs that a RESET at any moment leaves what mounting reads in one of
the states the update is allowed to leave.

| Module | Contents |
|---|---|
| `Fs.Flash` | The flash, field by field; the kernel's writes (`Prim`); `run` |
| `Fs.Mount` | What mounting and reading see: `winner`, `walk`, `view` |
| `Fs.Inv` | A well-formed file system (`Inv`), and `view_frame` |
| `Fs.Ops` | The writes of an update, in the kernel's order; a written chain |
| `Fs.Repair` | The repair after a RESET; `repair_ok` |
| `Fs.Replace` | `replace_atomic`, `replace_repair`: replacing a file, and the repair after a RESET in it |

The model is hand-transcribed from the assembly: the theorems are about the
order of writes the kernel makes, not about its machine code.
-/
