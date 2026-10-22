# Pitfalls

Traps met while proving, grouped by tool, each with the way around it
and the date it was met. The backlog keeps work, blocked items and
decisions; a pitfall goes here (owner decision, 2026-10-21). Remove an
entry when the tool is fixed so that the trap is gone.

## linarith

- It uses order hypotheses only and ignores equalities: `D - G = E`,
  or `eps = e + ... + e` from `Rhalf_sum`, must first become an
  inequality (rewrite it into one, or `clearbody` and `destruct` the
  path `a + a = eps` as `Probability/WeakConverse` does) (2026-10-20,
  2026-10-21).
- A product with no constant factor is one atom, not distributed:
  `g * c ≤ d` does not give `g * (c - 1) + g ≤ d`, though it gives
  `g * c - g + g ≤ d`, and `2 * B1 * t` is not twice `B1 * t`. Rewrite
  products into matching shape with `ring_paths` equations first
  (`Optimization/StochasticGradient`, `StochasticStep`) (2026-10-20).
  The same holds for `c * (l - e / 2 / c)` beside `c * (e / 2 / c) =
  e / 2`: rewrite it to `c * l - e / 2` by `field_paths` (2026-10-21,
  `Analysis/GammaNat`).
- Atoms are compared syntactically: `fsum` elaborated along two
  convertible instance paths, or a beta-redex `(fun i => _) j` beside
  its reduct, are two atoms; `set ... in *` or `cbv beta` first. A
  hypothesis destructed after `set (t := ...)` still names the unfolded
  term, so `set` after the `destruct`, `in *` (2026-10-20).
- A goal that is an order fact only up to unfolding needs `change`
  first: `lower cut_zero q` as `change (q < 0)`; `Build_HProp (0 < x)`
  by `cbn; linarith` (fails with "No matching clauses for match")
  (2026-10-20, 2026-10-21).
- After `exfalso` the goal is `Logic.False`, which it does not match;
  leave the goal `Empty`, or refute an inequality, as `destruct
  (Rlt_not_le _ _ h ltac:(linarith))` (2026-10-21).
- `ltac:(linarith)` inside a `refine` or `exact` term fails ("Not
  convertible", or the hypotheses of the surrounding goal unseen) when
  its goal still has evars, as in `Rmin_pos _ _ ltac:(linarith)`;
  `assert` the fact first, or give the goal by a cast,
  `(ltac:(linarith) : 0 < 1 - v)` (2026-10-21).
- Failures say "Unable to unify true with false" or "No matching
  clauses for match", never "no certificate".
- Its instances need imports: over `R`, `Hierarchy/OrderedRing`; over
  `Q`, `RationalsRing` and `RationalsField` beside
  `RationalsOrderedField`, or it fails with "No matching clauses for
  match" or unresolved `Plus` ... `IsOrderedField` instances
  (2026-10-20, 2026-10-21; the backlog's instances item removes this).

## ring_paths and field_paths

- `ring_paths` fails with "not a valid ring equation" on a goal holding
  `pow x (S n)` for a variable `n`; rewrite `pow_S` first (2026-10-21).
  It fails the same way when the equation needs `2 * / 2 = 1`, as
  `3 * e / 2 = e / 2 + e`; use `field_paths` (2026-10-21).
- `field_paths` leaves its side conditions as `Logic.not (Req x 0)` in
  its own normal form (`2` as `Rplus R1 R1`, `3` as `Rplus R1 (Rplus R1
  R1)`, `2 * 3 * 4` as `2 * (2 * (2 * 3))`, in any order inside nested
  `Logic.and`s); give `Rlt_Req_neq'` a positivity fact in that shape,
  `change (0 < (3 : R)); linarith` for `3`. A path `x <> 0` converts by
  `Reciprocal.neq_not_Req` (2026-10-21).

## Notations

- Every numeral reads in `hierarchy_scope` (known defect S1-5, fixed
  2026-10-21): `n` is the term `1 + (1 + ... 1)` and `- n` is `neg n`,
  so `6` is not `2 * 3` up to syntax; relate them with `ring_paths`.
  Inside a `path_scope` notation such as `p @ q`, the operands of the
  operations and the arguments and casts of type `R`, `Q` or `C` read
  in `hierarchy_scope`, but a numeral that is a whole side of `=`, or
  cast to a carrier that is a variable, still reads as `idpath`: write
  `x = (1 : R)` or `(x = 1)%hierarchy` there (2026-10-21).
- `o` is the composition notation, so `fun o => ...` does not parse,
  and a variable cannot be named `o` (2026-10-21).
- `a - b` is notation for `a + - b`, and `/` for `x * / y`; a rewrite
  of one into the other changes nothing (2026-10-21).

## Universes

- A measurability proof of a map `R → R` must be built where it is
  used, by `borel_continuous_R` (target a universe above the source),
  not `measurable_real_continuous` and not one hypothesis shared
  between an independence and an integrability: either fixes universes
  the two cannot both meet ("Cannot enforce u <= v because v < ... <
  u"). `Probability/IndependentLeaveOut`'s `leave_out_moments`,
  `CentralLimit`'s `stein_term_bound` and `LindebergBound`'s
  `row_term_bound` do this; a section lemma whose universes the section
  fixes, such as `measurable_leave_out_normalized`, cannot be used next
  to them. A lemma turning gen-measurability into `X`-measurability at
  a chosen universe would remove the trap (2026-10-21).
- A hypothesis whose type mentions `Q` (as `IsCofArchimedean F`) put in
  a section `Context` fixes that `Q`'s universes rigidly, and a lemma
  of `Q`'s order (`Q_trichotomy`, `Q_ltb_iff`, anything through
  `int_ring`) then fails with "Cannot enforce Set = …"; as a lemma
  argument it stays flexible (2026-10-21, `Numbers/ConstructiveReals`).
- `Probability/Filtration`'s `stop_le` and `stop_gt` take their
  propositions in a universe above `Set`. A `~ (tau x <= n)` from `dec`
  or a lemma of `nat`'s order (`gt_iff_not_leq`) is `not@{Set}`; given to
  `rind_out` or another lemma about the event it fails in place, with
  "no subterm matching `rind@{_ Set}`". Decide the event instead,
  `dec (stop_le tau n x)`. Before the events were pinned (2026-10-21) the
  same step silently lowered a lemma's events to `Set`, and the lemma
  failed only where a filtration used it (2026-10-19).
- Composing a random variable with a map `R → R` moves its independence
  a universe up: `independent_seq_compose` gives `h k ∘ g k` independence
  at Borel sets one universe above `g`'s. So an induction cannot apply
  its hypothesis to a new sequence `h k ∘ g k`; fix the sequence and
  induct over the maps `h` (`Probability/IndependentBlock`'s
  `expectation_prod_from`). Likewise a hypothesis `IsMeasurableMap q`
  for `q : R → R` in an `assert` fixes source and target universes
  equal, which no proof built from `measurable_real_max` or
  `borel_continuous_R` meets; state what the proof uses instead, or
  build the measurability of `x ↦ q (h x)` by `measurable_real_max (h k)`
  at `h`'s own universes (2026-10-21).
- A section `Let` whose body mentions `lintegral` (about forty universe
  parameters) made each lemma using it take tens of seconds to check; a
  `Local Notation` costs nothing (2026-10-19).
- A section registering a ring or field theory (`Add Ring`, `Add
  Field`) must be monomorphic (Rocq 9.1 refuses it in a polymorphic
  section), and its fixed universe reaches every type its lemmas are
  used at; Coq-HoTT's reflective `ring` ran out of memory on `1 * e + 0
  = e`. `R` is a `Monomorphic Axiom` for the same reason: polymorphic,
  each `R@{u}` was a different type (2026-10-21; `proofs.md` forbids
  new generic `Add Ring` sections).

## Instance search

- A class binder whose class has class parameters of its own, as
  `` `{Recip A} `` (`Recip` takes `Zero A` and `Apart A`), generalizes
  fresh copies of them, so the class gains two hidden arguments and
  positional uses break. Write `` `{!Recip A} `` to reuse the ones
  already bound (2026-10-21).
- The group lemmas' instances (`IsGroup plus zero neg` through a ring
  or a module) are the `::` fields of `Monoid`, `Ring` and `Module`,
  found only when those files are imported, not merely required; a
  file citing `Hierarchy/Group` at `R` or `Int` imports `Monoid` (and
  `Ring` at `R`) beside it (2026-10-21).
- `IsCommutativeRing R` is found only when the file imports Hierarchy
  `Field`, `OrderedRing` and `OrderedField` (`Reals/Axioms` names it
  `R_cring` but declares no instance); without them a statement over
  `Algebra/` ring structures at `R` fails with unresolved `Plus R`
  (2026-10-21; the backlog's instances item removes this).
- A class field used with its structure left to search, as
  `measure_nonneg _ mU` with nothing fixing the measure, takes the first
  instance search finds: a section's own hypothesis, else whatever
  matches an unknown argument. An instance with no premises, or one
  whose premises are of its own class, matches every such goal; declare
  constructions like `FiniteMeasure`'s sum and zero measures as
  definitions, or give the field its structure (`(mu := P)`,
  `probability_nonneg P`) (2026-10-21, defect S6-15).
- `generated_rec` needs `(op := plus) (e := zero) (inv := neg)` given,
  or the subgroup instance is left as a goal (2026-10-20).
- `ismodulehom_qr_rec _ _ _` against a recursor defined as `qr_rec`
  (`Tensor/TensorAlgebraRec`'s `talg_rec`) runs for minutes: the holes
  for the ideal and the map are solved by unfolding through instance
  search. Give the ideal, the map and the vanishing proof explicitly;
  it then checks at once (2026-10-21, defect S16-4).
- A quotient of an algebra by an ideal carries two module structures
  that are not convertible: `Algebra/QuotientModule`'s (`plus_qm`,
  `scalar_qm`, with the ideal's submodule instance) and
  `QuotientRing`/`QuotientAlgebra`'s (`plus_qr`, `scalar_qa`), whose
  subgroup proofs differ. `qm_rec` on an ideal gives the right map, but
  `ismodulehom_qm_rec` does not type at the algebra's structure; prove
  that instance by `Quotient_ind_hprop`, as `Tensor/ExteriorLift` does,
  or use `ismodulehom_qr_rec` when the map is a ring homomorphism
  (2026-10-21, defect S16-4).

## rocq-mcp

- A state returned as `last_valid_state_id` after a failed
  `rocq_check` may sit inside a `{` the body opened; branching from it
  proves inside that focus. Restart from the state before the body
  (2026-10-21).
- The proof server's memory runs on the tensor files and its missing
  goals in `Measure/Integral` are investigated on the runner side
  (owner decision, 2026-10-21).

## Other tactics

- `strip_truncations` also destructs elements of a free module or a
  quotient (both are truncations); revert them, or the quotient
  induction after it, before stripping a `merely` hypothesis
  (2026-10-20).
- `refine (lemma _ _ a idpath)` for a transport lemma whose path is a
  large term (from `path_codepsh` or `path_nattrans`) fails to unify,
  while `match goal with |- (transport _ ?p ?N).1 a = _ => exact (lemma
  p N a idpath) end` succeeds (2026-10-21, `TypeTheory/PresheafTerms`).
- `From Stdlib Require Import Setoid` shadows HoTT's `transitivity` and
  `irreflexivity`; write `HoTT.Basics.Overture.transitivity p q`, or
  `pseudo_order_antisym _ _ (r, r)` for irreflexivity (2026-10-21).
- In `Numbers/ApproxIVT` a lemma `d / Q_two < d` and a direct
  `transport` of `Q_mid_lt_r` failed on two instances of `Q_two`;
  `pose proof (Q_mid_lt_r 0 d p)` then `unfold Q_mid` worked, as did
  leaving a `Qpos` a variable rather than writing `(1; idpath)`
  (2026-10-21).
