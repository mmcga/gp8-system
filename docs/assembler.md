# GP-8 assembler sources

The assembler sources in `asm/` are split by responsibility, following
[spec/asm.md](../spec/asm.md). Behavior is
frozen: a refactor may move code but must not change any output. The public
API is in `asm.h`; `asm_internal.h` holds the interfaces shared between the
modules below.

| File | Responsibility | spec/asm.md |
|---|---|---|
| `gp8asm.c` | Command line, options and the summary line. | 5, 13 |
| `asm.c` | Lifecycle and the multi-pass driver. | 13, 14 |
| `lexer.c` | Scanning helpers, line splitting, diagnostics. | 1, 14 |
| `symbols.c` | Symbols, scope, references and definition checks. | 2 |
| `statement.c` | Labels, assignments, instructions and dispatch. | 1, 2, 4 |
| `process.c` | The statement loop, conditionals and repetition. | 1, 8, 14 |
| `macros.c` | Macro definition/expansion and structured words. | 7, 9 |
| `directives.c` | All directives. | 6 |
| `alloc.c` | Function blocks, liveness, scratch RAM and banks. | 10, 11 |
| `files.c` | Include search and the per-pass file cache. | 13 |
| `output.c` | Flash image, listing, binary and Intel HEX. | 5 |
| `expr.c` | Expressions and literals. | 3 |
| `util.c` | Arenas, buffers, string maps, paths and UTF-8. | - |

`sim/opcodes.h` remains the single opcode table; `statement.c` and
`gp8dis.c` both derive their mnemonic and length tables from it.

Run the tests from the repository root with `make test`; see
[testing.md](testing.md).
