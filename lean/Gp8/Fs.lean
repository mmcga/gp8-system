import Gp8.Fs.Flash
import Gp8.Fs.Mount
import Gp8.Fs.Inv
import Gp8.Fs.Ops
import Gp8.Fs.Repair
import Gp8.Fs.Replace
import Gp8.Fs.Delete
import Gp8.Fs.Rename
import Gp8.Fs.Create
import Gp8.Fs.Compact
import Gp8.Fs.Trace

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
| `Fs.Replace` | `replace_atomic`, `replace_repair`, `replace_crash`: replacing a file |
| `Fs.Delete` | `delete_atomic`, `delete_repair`, `delete_crash`: deleting a file |
| `Fs.Rename` | `rename_atomic`, `rename_repair`, `rename_crash`: renaming or moving a file |
| `Fs.Create` | `create_atomic`, `create_done`, `create_repair`, `create_crash`: writing a new file |
| `Fs.Compact` | The two table sectors (`Disk`); `runD_active`: updates go through the active table; `compact_atomic`, `compact_done`: compaction |
| `Fs.Trace` | The model's writes for five operations, proved to be the lines `make test` checks the kernel's writes against |

Each `*_crash` theorem has the same shape: from a well-formed file system
(`Inv`), a RESET after any number of the update's writes, followed by the
repair, leaves a well-formed file system in which every file reads as
before the update or as after it, and nothing else. A new file is the one
update that is not atomic, as in the kernel: its entry is written at
`f_open`, so a RESET leaves it reading as a prefix of what was written.

The model is hand-transcribed from the assembly: the theorems are about the
order of writes the kernel makes, not about its machine code. `Fs.Trace`
checks that order against the kernel's on five runs.
-/
