# Portability

**The repository builds from a clean checkout with three commands:**
`make setup`, `make`, `make verify`. Nothing in the build reads a path
outside the repository except the opam root, and `make setup` creates
that if it is missing.

**Versions are pinned in two places and nowhere else.** `quince.opam`
names the exact versions and the Coq-HoTT git commit;
`quince.opam.locked` is generated from it by `make lock` and is what
`make setup` installs. `scripts/verify_toolchain.sh` fails if the
installed switch differs. Updating a dependency means: edit
`quince.opam`, run `make setup` in a fresh switch, run `make verify`,
run `make lock`, commit both files together.

**The switch is local.** `./_opam` is created by `make setup` and
ignored by git. The `Makefile` finds it automatically; set
`OPAM_SWITCH=/path/to/dir` to use another directory's `_opam` after
checking it passes `make toolchain-check`.

**No machine-specific flags.** `theories/dune` holds every compiler
flag, mirrored in `_CoqProject` for editors.
No file depends on an environment variable, an absolute path, or an
editor setting to compile.

**Source, not binaries.** Coq-HoTT and Rocq are built from the pinned
sources by opam; no prebuilt `.vo` files are committed.

**Scalability follows from the same rules.** One qualified theory with
subject directories, an acyclic layer table, and dune's
dependency graph let the build scale with core count, and let a new
subject land as one directory, one table row, and one ledger section.
