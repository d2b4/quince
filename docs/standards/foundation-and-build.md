# Foundation and build

**One foundation.** Every file is homotopy type theory as implemented by
Coq-HoTT. The compiler flags are `-noinit -indices-matter`, set in
`theories/dune` for the build and in `_CoqProject` for editors, and
nowhere else. Coq-HoTT's global settings (universe
polymorphism, primitive projections, and the rest set by
`HoTT.Basics.Settings`) apply to every file through `From HoTT Require
Import Basics`; a file must not reset them, with one exception: the
files of a concrete number type and its ring or field registration set
`Local Set Universe Minimization ToSet.` (Coq-HoTT unsets it), so that
each declaration there is universe-free at `Set` (`Numbers/Int`,
`IntOrder`, `IntSign`, and `Rationals`, `RationalsRing`,
`RationalsField`, `RationalsOrder`, `RationalsOrderedField`,
`RationalsTactic` for `Q`) instead of fixing a universe of its own when
a tactic uses it. Minimization does not lower a `Type` written
in a declared type, so such a file writes `Type0` there (`int_pos`,
`Frac`, `Q`), and names `Set` explicitly where a universe survives in
a body (until 2026-11-17, Stdlib's `Add Ring Q_ring :
Q_ring_theory@{Set Set Set}`).
Minimization fixes a class instance at `Set`, and a structure record
such as `IsAbGroup` is not cumulative, so an instance needed in every
universe names its own: `isabgroup_plus_int@{u}` in `Numbers/Int`, for
`Algebra/AbIntHom`'s `ab_int@{u}`, without which `Ext(Z, A)` is defined
only for `A` in `Set` (found 2026-10-22).

**One namespace.** The logical root is `Quince`: the `rocq.theory`
named `Quince` in `theories/dune`, with `(include_subdirs qualified)`.
A file at `theories/A/B.v` is `Quince.A.B`. `_CoqProject` maps the same
root onto dune's output with its single `-R _build/default/theories
Quince` line; no other `-Q` or `-R` lines.

**One build.** dune builds the theory (`dune-project`, `theories/dune`);
the top-level `Makefile` wraps it (`dune build -j8`) and the scripts.
dune takes every `.v` file under `theories/`, so adding a file needs no
list entry. It removes a deleted module's output, rebuilds by content
hash and stops early when an interface does not change, so `make verify`
needs no `make clean` first. No `.vo` file may sit next to a source:
build single files with `dune build theories/<path>.vo`.

**Equality is a path.** Theorems state `x = y` as Coq-HoTT's path type,
never Stdlib's `eq`, and no proof goes through a `Prop`-valued
relation: `cring_paths` and `cfield_paths` (`Hierarchy/CRingTactic`,
`Hierarchy/CFieldTactic`) prove ring and field identities as paths, for
any commutative ring or decidable field. Until 2026-11-17 the bridge
for Stdlib's `ring` and `field` was `Req` in `theories/Reals/Ring.v`.

**No fixed universe in a generic section.** A monomorphic section's
universe bounds every type its lemmas are used at, so a generic section
stays polymorphic (`Numbers/OfQ`'s `FractionIdentities`); Stdlib's `Add
Ring` and `Add Field`, used until 2026-11-17, worked only in a
monomorphic one. A concrete type the library means to be one type, such
as the axiom `R`, is declared `Monomorphic`: a polymorphic axiom is a
different type at each universe.

**A hypothesis that names a large polymorphic definition belongs to
the theorem, not the section.** Every Quince declaration is universe
polymorphic (Coq-HoTT's global setting), and a definition built on many
others can carry hundreds of universe variables (`MDP/LinearTDChainSets`'
`td_chain_beta` carries 894). A section `Context` hypothesis that names
such a definition fixes its universes to the section's, while a theorem
statement that names it elaborates its own; relating the two, by
`set`, `change`, `exact` or an application, unfolds the definition. In
`MDP/LinearTDChainShift` one `set` took 149 seconds and in
`LinearTDChainConverge` one `pose proof` took 120; with the hypothesis
`hβ` made the theorem's first argument, each file builds in a few
seconds (2026-10-21, defect S6-15). Inside a proof, name such a term
once (`set (b := β k) in *` at the start) and give later facts its
name by ascription (`pose proof (lemma ... : ... b ...)`). To find a
slow sentence, compile a copy outside the tree with `rocq compile
-time` and sort the times.

**Why:** two foundations in one tree (the experiment that preceded
Quince kept one tree on Stdlib and one on HoTT) doubled the build rules,
the import rules, and the tooling configuration, and the two halves could
not share a lemma. Quince exists to have exactly one.
