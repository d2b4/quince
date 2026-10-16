# Coding standards

These rules keep the library portable (it builds the same way on any
machine from a clean checkout) and scalable (adding a thousand files
should not make the existing ones harder to build, read, or trust).
`scripts/check_standards.sh` enforces the mechanical ones; `make verify`
runs it.

| Rule set | Document | Checked by script |
| --- | --- | --- |
| One foundation, one namespace, one build | [foundation-and-build.md](foundation-and-build.md) | Partly (toolchain pins) |
| What goes in a file and how it starts | [file-layout.md](file-layout.md) | Yes (header, size) |
| What a file may import, and the layer order | [imports-and-layers.md](imports-and-layers.md) | Yes (Stdlib allow-list, layer order) |
| How things are named | [naming.md](naming.md) | No |
| How proofs are written and what may be assumed | [proofs.md](proofs.md) | Yes (Admitted, Axiom) |
| What makes the repository portable | [portability.md](portability.md) | Partly (pins) |
| Which licenses apply where, and the gate for new sources | [licensing.md](licensing.md) | Yes (header line, share-alike directories, notices) |

When a rule and a ported source conflict, the rule wins inside
`theories/`; the source's original form is recorded in
`docs/sources/ledger.md`, not preserved in the code.

Adopted from the design principles of the experiment that preceded
Quince, trimmed to what applies to a
proof library with no code generation.
