# Coding standards

These rules serve the [vision](../vision.md): one hierarchy, audited
assumptions, recorded provenance, computing definitions. They keep the library portable (it builds the same way on any
machine from a clean checkout) and scalable (adding a thousand files
should not make the existing ones harder to build, read, or trust).
`scripts/check_standards.py` enforces the mechanical ones; `make verify`
runs it, after `scripts/test_check_standards.py` has run it on one
fixture per rule in `scripts/tests/standards/`.

| Rule set | Document | Checked by script |
| --- | --- | --- |
| One foundation, one namespace, one build | [foundation-and-build.md](foundation-and-build.md) | Partly (toolchain pins) |
| What goes in a file and how it starts | [file-layout.md](file-layout.md) | Yes (header, size) |
| What a file may import, and the layer order | [imports-and-layers.md](imports-and-layers.md) | Yes (Stdlib allow-list, layer order) |
| How things are named | [naming.md](naming.md) | Partly (one name in one file) |
| How proofs are written and what may be assumed | [proofs.md](proofs.md) | Yes (Admitted, Axiom, a comment on every Defined) |
| How structures are defined: one tower, unbundled classes | [hierarchy.md](hierarchy.md) | Not yet (checks on the backlog) |
| What is imported from Coq-HoTT and what is re-proved | [kernel.md](kernel.md) | Yes (kernel-line check) |
| What makes the repository portable | [portability.md](portability.md) | Partly (pins) |
| Which licenses apply where, and the gate for new sources | [licensing.md](licensing.md) | Yes (header line, share-alike directories, notices) |

When a rule and a ported source conflict, the rule wins inside
`theories/`; the source's original form is recorded in
`docs/sources/ledger.md`, not preserved in the code.

Adopted from the design principles of the experiment that preceded
Quince, trimmed to what applies to a
proof library with no code generation.
