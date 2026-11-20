# Proofs

## Writing a proof

**Prove it interactively, then write it down.** Develop proofs by
stepping through goals with coq-lsp (or an MCP client over it), not by
editing and recompiling. Write the final script to the file once it
closes the goal.

**Keep scripts short.** A proof over about fifteen tactics gets a helper
lemma. One step per lemma makes the next port of the same result cheap.
This is a guideline for reviews to raise; no script counts tactics.

**Test before proving.** For a new definition, add an `Example` or
`Compute` that pins a concrete value before stating the general lemma.

**`Defined` for data, `Qed` for propositions.** A definition or
equivalence that later code computes with ends in `Defined`. A proof of
an `hProp` ends in `Qed` unless something must reduce through it.
Every `Defined.` carries a comment on the same line saying why the
proof stays transparent: `Defined. (* computes: the Example in Foo
reduces through it *)` for a proof something reduces through, `Defined.
(* data: ... *)` for a definition of data. `scripts/check_standards.py`
fails on a `Defined.` with no comment after it on its line (owner,
2026-10-20: a `Defined` on a proposition was the commonest finding of
the early reviews).
A proof of an inequality or of a path in `nat` can be one something
reduces through: a recursion by `nat_ind_strong` (or any recursion on
a bound) computes through the `<` proofs it is given, and a `rewrite`
in a definition of data transports along its path. Before turning such
a `Defined` into `Qed`, build the Examples downstream that compute.

**When stuck after several attempts,** mark the proof `Admitted` with
the comment `(* TODO: stuck — <what was tried> *)`, add a backlog line
naming what was tried, and move on, so the next session starts from
the stuck point. `Admitted` without the marker fails the script, and at
most one file per batch has one (the standing goal).

## Tactics over the reals

**Equality goals** use `cring_paths` and `cfield_paths`
(`Hierarchy/CRingTactic`, `Hierarchy/CFieldTactic`), which prove ring
and field identities as paths. Stdlib's `ring`, `field` and `lra` are
not available, since no file imports Stdlib.

**Linear chains of inequalities** are proved by `linarith` (in
`Analysis/` and the layers above it), not written by hand as
`Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat ...))`; replace a
hand-written chain when you rewrite the proof that holds it. Where
`linarith` does not reach, use the lemmas of `Reals/Order` and
`Reals/Inequalities`. `Reals/Inequalities` itself was kept by hand
while `Reals/` could not import `Numbers/` (owner, 2026-10-21); a batch
that rewrites one of its proofs now chooses between the hand proof and
`linarith`, and no batch is spent on converting them (owner,
2026-11-20).

**`linarith` in a section** adds every order hypothesis of the context
to its proof, so a lemma it proves takes each order section variable as
an argument once the section closes, whether the statement needs it or
not. `clear` the ones it should not take before calling the tactic, as
`MDP/SoftmaxTrail`'s `score_fall_le` clears `hμ`.

**Sign goals** `0 < e`, `0 ≤ e` and `e <> 0` over `R` are proved by
`positivity` (`Reals/Positivity`; import `Analysis/PositivityFunctions`
wherever `linarith` can be imported, for `exp`, `sqrt`, `Rpower`, the
finite sums and `linarith` as its last resort), not written by hand as
chains of `Rmult_lt_0_compat`, `Rinv_pos` and `Rmult_le_pos` (owner,
2026-11-17). New proofs use it; replace a hand-built sign fact when you
rewrite the proof that holds it.

- A function whose sign lemma `positivity` does not find gets a hint
  beside that lemma, in the lemma's file: `#[export] Hint Resolve
  exp_pos : positivity.` for a lemma without premises, and a `Hint
  Extern` that applies the lemma and calls `positivity` again for one
  with sign premises.
- A hint for a finite sum uses `apply`, not `simple apply`: a goal's
  sum may reach its monoid by another chain of instances than the
  lemma's, and `simple apply` then fails on a true goal.
- Its limits: it fails on a goal with an unresolved term, so `assert`
  the fact first and do not write `ltac:(positivity)` inside `refine`;
  it unfolds a `set` variable and no other definition; and its
  `linarith` does not instantiate hypotheses.

## Numerals and the letter `o`

Under `hierarchy_scope` a bare numeral reads as a number of whatever
carrier the context gives, and under the HoTT notations alone as a
`trunc_index` (or `1` as `idpath` inside `p @ q`), so a `nat` in an
`Example`, a pattern or an argument is written `3%nat`, or `O` and `S
O` in patterns. `o` is the composition notation, so a bound variable
cannot be named `o`. An `Example` comparing terms whose constructors
take function arguments compares those functions by conversion, which
fails under a binder; read such terms back into a first-order type and
compare that, as `TypeTheory/Binding`'s `lam_tree` does. A rational
literal `frac 1 2 tt` needs `Numbers/Int` imported, even in a file that
imports `Rationals`: without it the `2` does not read as an `Int`
literal, `int_pos 2` does not reduce to `Unit`, and `tt` is rejected.

## What a theorem may assume

**No axioms.** No file under `theories/` declares an `Axiom`: the
allow-list `AXIOM_FILES` in `scripts/check_standards.py` is empty.
Adding an axiom is the owner's decision; it means editing that list and
`audit/allowed-axioms.txt`, and saying why in the file.

**Excluded middle, univalence and function extensionality are
hypotheses, bound where they are used** (owner, 2026-11-18 and
2026-11-19). The owner's reason: "What I didn't want was hiding the
assumptions behind axioms", and a theorem should take them "only on
theorems that needed them". So a reader sees what a theorem assumes in
its statement or in the `Context` of its section.

- None of them is ever an axiom or a global instance, and no opaque
  constant or path depends on excluded middle.
- No block binds them across a file's statements: there is no `Section
  Classical` around a file, and no file-level `Context` or `Hypothesis`
  for them.
- A declaration outside any inner section binds
  `` `{lem : ExcludedMiddle} `` and `` `{ua : Univalence} `` itself, and
  only those it needs. A theorem that needs only `Univalence` takes
  only that.
- An inner section whose `Context` needs them binds them at the start
  of that `Context`, again only those it needs. Rocq gives a section
  variable only to the declarations that use it, so this adds no
  hypothesis to a theorem that does not need one. The section's other
  binders stay where they are; no binder of an inner `Context` is moved
  onto its declarations. Files where earlier batches moved them are
  left as they are.
- `Funext`, or `Univalence` without excluded middle, is bound the same
  way: in the `Context` of the section that uses it, or on the
  declaration. A declaration that takes `Univalence` does not also take
  `Funext`, which Coq-HoTT's instance `Univalence_implies_Funext` gives,
  so a caller need not supply both.
- `scripts/check_assumptions.py` guards the rule: it fails a `Theorem`
  that takes `ExcludedMiddle` without using it (below).

**The reals are the Dedekind cuts** (owner, 2026-11-16 to 2026-11-19).
`R` is `Cut`, a definition, with no axiom and no module sealing it
behind a signature. `Reals/Structure` has two layers over it. The
constructive layer (the commutative ring, the strict order, the ordered
ring, apartness, the Archimedean property) takes at most `Univalence`.
The classical layer (deciding the order, the total `Rinv` with
`Rinv 0 = 0`, the decidable and Archimedean field, `completeness`) takes
`ExcludedMiddle` too, and is built over the constructive instances so
that the ring instances stay convertible. The operations other than
`Rinv` are opaque constants, each with a path to the cut operation it
stands for: an opaque constant with a path hides no assumption, declares
no axiom, and keeps excluded middle explicit as a hypothesis; a file
that needs the definition rewrites along the path, and says so. `Rinv`
stays transparent because `Rinv 0 = 0` decides the order, so an opaque
`Rinv` would be an opaque constant depending on excluded middle. `Rle`
is "`<` or `=`". Through `Rabs`, `Rinv`, `Rle` and `linarith`, nearly
every theorem of analysis takes excluded middle.

**Analysis over the reals is classical by design, with constructive
islands** (owner, 2026-11-20; its sources are classical). Analysis,
measure and probability are stated at the one type `R`, under the
Stdlib's names, never over `RealsModel` or another abstract type of
reals. `Rle` stays "`<` or `=`". Excluded middle and choice stay
hypotheses of the theorems that need them, and no class is added for
LPO, WLPO, LLPO or Markov's principle. `Univalence` stays on the reals,
and automation stays classical. The constructive results are the
"Reals, constructive" rows of `Numbers/`; the audit's excluded-middle
count is a report, not a goal. So no batch changes the definition of
`Rle`, `Rabs`, `Rmax`, `Rmin`, `Rinv`, `Rpower` or `power`, re-proves a
classical theorem to lower the count, adds a constructive `linarith`,
or narrows `Univalence`. The constructive route is closed
([the plan](../plans/reals-constructive-route.md) keeps its
measurements and says what would reopen it).

**Total operations keep their values off the domain** (owner,
2026-11-20), and a statement relies on these only on purpose:

- `/ 0 = 0` (`Rinv`), so `x / 0 = 0`;
- `sqrt x = 0` for `x ≤ 0` (`Analysis/Sqrt`);
- `ln x = 0` for `x ≤ 0` (`Analysis/LnModel`, `lns_nonpos`);
- `tan x = 0` where `cos x = 0`, `tan` being `sin x / cos x`;
- `Rpower x y = 1` for `x ≤ 0` (the Stdlib's `Rpower`, `exp (y ln x)`);
- `power b e = 0` for `b ≤ 0` (FormalML's `power`, `Analysis/RealPower`);
- in `ennreal`, `0 · ∞ = ∞ · 0 = 0`; in `ereal`, `ediff ∞ ∞ = 0`
  (`Measure/ExtendedReal`, `ExtendedRealLine`).

A statement whose base may be zero uses `power`, not `Rpower`. Where the
source has a side condition, the statement has it too, or the header
says the convention is meant.

**The assumption audit.** `make verify` runs
`scripts/check_assumptions.py`, which prints the assumptions of every
`Theorem`, `Corollary` and `Proposition` of `theories/` (the build
generates the audit files, one per directory, so they are never
committed) and fails when one rests on a name
that `audit/allowed-axioms.txt` does not list: an `Admitted` reached,
or an axiom outside the trust base. The allow-list holds the kernel's
axioms; a change to it is a change to the trust base, and the commit
says why. It also fails a theorem that takes `ExcludedMiddle` without
using it (its assumptions name `ExcludedMiddle.ExcludedMiddle` but not
`ExcludedMiddle.LEM`): drop the binder, or list the theorem in
`audit/lem-exceptions.txt` with the reason, usually a statement naming
a definition that uses excluded middle, since `Print Assumptions`
follows the proof, not the statement. A headline result is stated as a
`Theorem` (or `Corollary` or `Proposition`) so the audit covers it; a
`Lemma` is not audited. Each run also prints how many
theorems rest on each axiom group and how many on none, splits the
`univalence` count into theorems over the reals (whose type names `R`)
and the rest, and counts the theorems whose type binds a choice class
(`HasOChoice`, which `HasTrChoice` is, or `HasDependentChoice`). These
counts are a report, not a goal (owner, 2026-11-20).
