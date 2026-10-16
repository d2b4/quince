# Foundation and build

**One foundation.** Every file is homotopy type theory as implemented by
Coq-HoTT. The compiler flags are `-noinit -indices-matter`, set once in
`_CoqProject` and nowhere else. Coq-HoTT's global settings (universe
polymorphism, primitive projections, and the rest set by
`HoTT.Basics.Settings`) apply to every file through `From HoTT Require
Import Basics`; a file must not reset them.

**One namespace.** The logical root is `Quince`, mapped from `theories/`
by the single `-Q theories Quince` line in `_CoqProject`. A file at
`theories/A/B.v` is `Quince.A.B`. No other `-Q` or `-R` lines.

**One build.** `rocq makefile` generates `Makefile.rocq` from
`_CoqProject`; the top-level `Makefile` wraps it and the scripts. Every
`.v` file is listed in `_CoqProject` so editors, coq-lsp, and the build
agree on the file set. Adding a file means adding its line.

**Equality is a path.** Theorems state `x = y` as Coq-HoTT's path type,
never Stdlib's `eq`. Where a Stdlib tactic needs a `Prop`-valued
relation, the bridge is `Req` in `theories/Reals/Ring.v`, and the result
is carried back to a path with `Req_paths`.

**Why:** two foundations in one tree (the experiment that preceded
Quince kept one tree on Stdlib and one on HoTT) doubled the build rules,
the import rules, and the tooling configuration, and the two halves could
not share a lemma. Quince exists to have exactly one.
