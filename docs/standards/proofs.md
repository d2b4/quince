# Proofs

**Prove it interactively, then write it down.** Develop proofs by
stepping through goals with coq-lsp (or an MCP client over it), not by
editing and recompiling. Write the final script to the file once it
closes the goal.

**Keep scripts short.** A proof over about fifteen tactics gets a helper
lemma. One step per lemma makes the next port of the same result cheap.

**`Defined` for data, `Qed` for propositions.** A definition or
equivalence that later code computes with ends in `Defined`. A proof of
an `hProp` ends in `Qed` unless something must reduce through it.
Every `Defined.` carries a comment on the same line saying why the
proof stays transparent: `Defined. (* computes: the Example in Foo
reduces through it *)` for a proof something reduces through, `Defined.
(* data: ... *)` for a definition of data. `scripts/check_standards.py`
fails on a `Defined.` with no comment after it on its line, for
propositions and data alike (since 2026-10-20, at Dan Blick's request:
`Defined` on a proposition was a finding in 9 of the first 18 reviews).
A proof of an inequality or of a path in `nat` can be one something
reduces through: a recursion by `nat_ind_strong` (or any recursion on
a bound) computes through the `<` proofs it is given, and a `rewrite`
in a definition of data transports along its path. Before turning such
a `Defined` into `Qed`, build the Examples downstream that compute; the
re-proof of Coq-HoTT's `Spaces/Nat/Division` (2026-10-23, ledger
[329]) kept eleven of them transparent for that reason.

**Equality goals over the reals** use `cring_paths` and `cfield_paths`
from `theories/Hierarchy/CRingTactic.v` and `CFieldTactic.v` (Stdlib's
`ring` and `field`, through a `Prop`-valued equality, until 2026-11-17);
inequalities use the lemmas in
`theories/Reals/Order.v` and `theories/Reals/Inequalities.v`. Do not
call Stdlib's `lra`; it cannot see the axiomatic `R`.

**Linear chains of inequalities** are proved by `linarith` (in
`Analysis/` and the layers above it), not written by hand as
`Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat ...))`; replace a
hand-written chain when you rewrite the proof that holds it. `Reals/`
may not import `Numbers/`, so `Reals/Inequalities` keeps its proofs
(owner decision, 2026-10-21). Its pitfalls are in
[pitfalls.md](../process/pitfalls.md).

**Sign goals** `0 < e`, `0 ≤ e` and `e <> 0` over `R` are proved by
`positivity` (`Reals/Positivity`; import `Analysis/PositivityFunctions`
wherever `linarith` can be imported, for `exp`, `sqrt`, `Rpower`, the
finite sums and `linarith` as its last resort), not written by hand as
chains of `Rmult_lt_0_compat`, `Rinv_pos` and `Rmult_le_pos`; replace a
hand-built sign fact when you rewrite the proof that holds it. A
function whose sign lemma `positivity` does not find gets a hint beside
that lemma, in the lemma's file: `#[export] Hint Resolve exp_pos :
positivity.` for a lemma without premises, a `Hint Extern` that applies
the lemma and calls `positivity` again for one with sign premises. It
fails on a goal with an unresolved term (`assert` the fact first), and
unfolds a `set` variable but no other definition (owner request,
2026-11-17, [decisions.md](../process/decisions.md)).

**Write no new generic `Add Ring` section.** A section that registers a
ring or field theory must be monomorphic, and its fixed universe
reaches every type its lemmas are used at; prove a generic identity by
hand, as a chain of the hierarchy's laws in a polymorphic section, as
`OfQ`'s `FractionIdentities` does (owner decision, 2026-10-21).

**`linarith` in a section** adds every order hypothesis of the context
to its proof, so a lemma it proves takes each order section variable as
an argument once the section closes, whether the statement needs it or
not. `clear` the ones it should not take before calling the tactic, as
`MDP/SoftmaxTrail`'s `score_fall_le` clears `hμ` (noted 2026-10-21).

**Axioms** are allowed only in files named in the allow-list in
`scripts/check_standards.py`, which is empty since 2026-11-18. Until
then `Reals/Axioms.v` declared the type of reals, its seven operations
and the structure axiom `R_archimedean_field : IsArchimedeanField R`,
and `Reals/Completeness.v` the least-upper-bound axiom `completeness`,
ten axioms in all (since 2026-10-17); `Analysis/Exp.v` and
`Analysis/Ln.v` held six more until 2026-10-21, when `exp` and `ln`
became the series models of `Analysis/ExpModel` and `LnModel` (known
defect S5-8). Since the foundation gap "The Dedekind cuts as the reals"
switched on 2026-11-18, both files re-export `Reals/Dedekind`, where
`R` is the type of Dedekind cuts and every name they gave is defined.
Adding an axiom anywhere means editing that list and saying why in the
file. Excluded middle is never an axiom, never a global instance, and
never bound across a whole file: a theorem that needs it takes the
kernel's `ExcludedMiddle` as its own hypothesis, and one that does not,
does not (`docs/process/decisions.md`, 2026-11-18). Today the reals'
inverse, their structure `R_archimedean_field` (decidable trichotomy,
which implies LPO) and `completeness` take it, so nearly every theorem
over `R` does; the split of `Reals/Dedekind` into a constructive and a
classical layer is the next step of that gap.

**The assumption audit.** `make verify` runs
`scripts/check_assumptions.py`, which prints the assumptions of every
`Theorem` of `theories/` (`audit/dune` generates the audit file in the
build, so it is never committed) and fails when one rests on a name
that `audit/allowed-axioms.txt` does not list: an `Admitted` reached,
or an axiom outside the trust base. The allowlist holds the kernel's
axioms (the reals' ten left it on 2026-11-18). Adding or retiring an axiom means
editing the allowlist as well as the list above. Each run also prints
how many theorems rest on each axiom group and how many on none. It
also fails a theorem that takes `ExcludedMiddle` without using it (its
assumptions name `ExcludedMiddle.ExcludedMiddle` but not
`ExcludedMiddle.LEM`): drop the binder, or list the theorem in
`audit/lem-exceptions.txt` with the reason, usually a statement naming a
definition that uses excluded middle, since `Print Assumptions` follows
the proof, not the statement. A headline result is stated as a `Theorem`
so the audit covers it.

**`Admitted`** does not ship on `main` unless the proof carries the
comment `(* TODO: stuck — <what was tried> *)`, which the script looks
for. The marker makes the gap searchable and the handoff honest.

**Numerals and the letter `o`.** Under `hierarchy_scope` a bare
numeral reads as a number of whatever carrier the context gives, and
under the HoTT notations alone as a `trunc_index` (or `1` as `idpath`
inside `p @ q`), so a `nat` in an `Example`, a pattern or an argument
is written `3%nat`, or `O` and `S O` in patterns. `o` is the composition notation, so a bound
variable cannot be named `o`. An `Example` comparing terms whose
constructors take function arguments compares those functions by
conversion, which fails under a binder; read such terms back into a
first-order type and compare that, as `TypeTheory/Binding`'s
`lam_tree` does (noted 2026-10-21). A rational literal `frac 1 2 tt`
needs `Numbers/Int` imported, even in a file that imports
`Rationals`: without it the `2` does not read as an `Int` literal,
`int_pos 2` does not reduce to `Unit`, and `tt` is rejected (noted
2026-10-22).

**Test before proving.** For a new definition, add an `Example` or
`Compute` that pins a concrete value before stating the general lemma.

**When stuck after several attempts,** mark the proof, record what was
tried in the file, and move on. The process document on review says who
picks it up.
