# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: Next UniMath batch candidates, by what they unlock:
  `OrderTheory.DCPOs.Examples.IdealCompletion` (745), the last DCPO
  module apart from AlternativeDefinitions, which needs a treatment of
  the universe of ideals (upstream uses propositional resizing). The
  `Combinatorics.Lists`, `Vectors`, `MoreLists`, `CGraph` and
  `WellFoundedRelations` candidates this line once listed were dropped
  by the review of section 4 (2026-10-20): work is chosen by the map,
  whose lists row follows the kernel's lists and records that UniMath's
  vector-encoded lists are not followed.
- 2026-10-17: The `PartialOrder` and `DCPO` records of `OrderTheory/`
  were refounded on `Hierarchy/Orders` the same day; the remaining
  restatements of hierarchy laws in `OrderTheory/` are the explicit
  `PreOrder`/`IsHProp` contexts of `DirectedSets`, `Preorders` and
  the `Lub` sections of `DCPOs`, which quantify over the kernel's
  classes rather than `IsPreOrder` and are not duplicates.
- 2026-10-16: `scripts/check_standards.sh` lacks the checks the new
  standards name: duplicate structure definitions, packed carriers in
  records, and a generated `Print Assumptions` table for the
  audited-assumptions measure. (Its kernel-line check, added as a
  warning on 2026-10-17, became an error the same day.)
- 2026-10-18: `Analysis/ExpModel.v` proves that the exponential series
  `exps` satisfies the four axioms of `Analysis/Exp` (`exp_series_model`).
  Retiring those axioms, by defining `exp` as `exps` and the stated
  lemmas from the model, is a separate decision not taken here: it
  changes the trust base of every file that imports `Analysis/Exp` and
  should be made together with the logarithm row of section 5.
- 2026-10-18: `Analysis/LnModel.v` gives the matching model of the two
  `Analysis/Ln` axioms over `exp_series_model` (`ln_series_model`), so
  both stubs now have a model; retiring them remains the decision above.
- 2026-10-18: `linarith` now runs in `Analysis/` and the layers above
  it, and nineteen small inequality lemmas of `Analysis/` use it. The
  inequality chains inside larger proofs there (`Rle_rewrite_l _
  (Rle_rewrite_r _ (Rplus_le_compat ...))` and the like) are still
  written by hand; replace them when a file is next touched. `Reals/`
  may not import `Numbers/`, so `Reals/Inequalities` keeps its proofs.
- 2026-10-18: `Topology/NearestExists` takes countable choice for
  families of sets (the kernel's `HasTrChoice 0 nat`) as a section
  hypothesis, to choose a minimising sequence; `IsComplete` speaks of
  sequences, so some choice is needed with it. Since the nearest point
  is unique, a completeness notion for Cauchy filters or nested closed
  sets of shrinking diameter would give it without choice.
  `Measure/LpSpaceComplete` (2026-10-19) takes the same hypothesis to
  pick representatives of a Cauchy sequence in `Lp` and `Linf`, and
  `Measure/L2Hilbert` inherits it for `L²` complete; `Measure/L2Sub` and
  `Measure/CondExpL2` (2026-10-19) pick representatives the same way for
  the closedness of the sub-σ-algebra's classes, so a choice-free
  completeness would have to replace both uses. Since conditional
  expectation landed, every file built on `CondExpL2` inherits the
  hypothesis (2026-10-20 count): the `CondExp*` files of `Measure/` but
  `CondExpPosFactor` and `CondExpRealFactor`; `Probability/Martingale`,
  `MartingaleDifference`, `Azuma` and `CondExpIndependent`; and 29 files
  of `MDP/` (stochastic approximation, Q-learning, TD). The Lebesgue and
  product-measure files of `Measure/` take it on their own account.
- 2026-10-19: `Probability/Filtration`'s `stop_le` and `stop_gt` are
  universe polymorphic, and a lemma whose statement mentions them
  without the filtration has its universes minimised to `Set`; using it
  where the measure-theory universe is needed then fails with "no
  subterm matching" or "Unable to unify" (and `~ (tau x <= n)` from `dec`
  is `not@{Set}`, so it must be eta-expanded to `~ stop_le tau n x`).
  `Probability/OptionalStopping` proves its complement identity inline
  for this reason. Pinning the two families to the universe of the
  filtration would let the identity live in `StoppedProcess`.
- 2026-10-19: the product σ-algebra is generated, so its measurable
  subsets quantify over the universe below, and `swap_pair` measurable
  from `Y × X` to `X × Y` puts the source's σ-algebra a universe above
  the target's. A proof that swaps and swaps back (a pushforward along
  the swap and `f ∘ swap`) states `∫ f d(μ × ν)` at a universe instance
  that does not unify with the unswapped one, so its results cannot be
  chained with the unswapped ones. `Measure/Tonelli` therefore takes
  both orders from `Measure/IteratedIntegral` along a pairing
  `g : X -> Y -> Z`, with no swap, and `Measure/Fubini` does the same.
  Separately, a section-level `Let` whose body mentions `lintegral`
  (about forty universe parameters) made each lemma using it take tens
  of seconds to check; a `Local Notation` costs nothing.
- 2026-10-19: `Probability/IndependentBlock` takes `HasTrChoice 0 nat`,
  and `Probability/Hoeffding` inherits it, only to read the σ-algebra
  generated by `f 0, ..., f (n-1)` below the σ-algebra of `X`:
  `independent_product` takes independence at a universe of Borel sets
  below `X`'s, while measurability for the generated σ-algebra extends
  from rays to Borel sets only above it, so `measure_unique_pi` gives a
  universe inconsistency and `measure_unique_choice` does not. A
  choice-free route would prove `E Π h k ∘ f k = Π E (h k ∘ f k)` for
  simple `h k` by induction, peeling the last factor against
  intersections of later events with mutual independence, then pass to
  bounded and integrable `h k` by approximation.
- 2026-10-19: Concentration (b2), McDiarmid's inequality, is blocked on
  the bounded increments of the Doob martingale
  `E (g (f 0, ..., f (n-1)) | f 0, ..., f (k-1))`. They need the
  freezing lemma: for independent blocks, the conditional expectation of
  `g` given the first block is the integral of `g` over the law of the
  second with the first fixed. That needs the joint law of independent
  blocks as a product measure (`Measure/Fubini` over the laws) and the
  σ-algebra generated by a block, which meets the universe obstruction
  of `Probability/IndependentBlock` above. `Probability/Azuma` gives the
  inequality once the increments are bounded.
- 2026-10-20: `linarith` (section 2's linear arithmetic (d)) reads a
  product with no constant factor as one atom without distributing it,
  so `g * c ≤ d` does not give `g * (c - 1) + g ≤ d`, though it gives
  `g * c - g + g ≤ d` and `2 * (c - 1) + 2 ≤ d`. Callers first rewrite
  products into matching shape by `ring_paths` equations
  (`Optimization/StochasticGradient` has two, `StochasticStep` two
  more). Distributing products over sums before reifying atoms, a
  monomial normal form for the atoms, would remove these rewrites.
- 2026-10-20: two more `linarith` limits, met in `MDP/ChainPoissonBounds`
  and `ChainPoissonFinite`: it ignores equality
  hypotheses, so `D - G = E` must be rewritten into an inequality first;
  and it compares atoms syntactically, so `fsum` elaborated with two
  different (convertible) instance paths, or a beta-redex `(fun i => _) j`
  beside its reduct, are two atoms (`set ... in *` or `cbv beta` first).
  Both fail with an unhelpful message rather than "no certificate".
- 2026-10-20: two more `linarith` pitfalls, met fixing `S2-5` in the cut
  files. Over `Q` it needs `RationalsRing` and `RationalsField` imported
  beside `RationalsOrderedField`, or it fails with "No matching clauses
  for match" or unresolved `Plus Q` ... `IsOrderedField Q` instances. A
  goal that is an order fact only up to unfolding, such as `lower
  cut_zero q` or `upper cut_zero q`, needs `change (q < 0)` first; and a
  hypothesis destructed after `set (t := ...)` still names the unfolded
  term, so `t` and it are two atoms: `set` after the `destruct`, `in *`.

- 2026-10-20: importing `Measure/FiniteMeasure` into what is now `MDP/LinearTDNoise`
  (beside `Measure/MeasurableReal`, `Integrable` and `CondExpRealFactor`)
  made the file's first sections, which compiled in three seconds without
  it, run past two minutes, presumably in typeclass search for
  `IsMeasurableMap` or `IsIntegrable` through `exact _`. The file requires
  it without importing and names `FiniteMeasure.measure_nonneg`. A
  `0 ≤ P U` lemma in `Probability/ProbabilityMeasure` would remove the
  qualified name.
- 2026-10-20: Sample complexity (b), the minimax bound of Azar, Munos
  and Kappen, is blocked on Bernstein's inequality, which section 6's
  concentration rows do not have (Hoeffding gives only the
  `1 / (1 - γ)²`-worse bound of (a)), and on the total-variance lemma
  for the variance of the discounted return. A concentration row for
  Bernstein's inequality, through the sub-exponential moment bound,
  would unblock it.
- 2026-10-20: Policy gradient (b2a) proves the first bound of Mei et
  al.'s theorem 3 (arXiv 2005.06392v3), not its bound on the sum of
  the gaps, `min {K √(5T), 5K² log T + 1}`; the logarithmic half needs
  a harmonic-sum bound by `ln`. The hierarchy's numerals stop at 4, so
  its statement writes 5 as `4 + 1`.
- 2026-10-20: Policy gradient (b2c2c) (`MDP/SoftmaxRuleWeight`) bounds
  the optimal action's weight below only when it is the one listed
  action attaining the optimal value, as Mei et al.'s lemma 9 assumes.
  With ties the actions of limit advantage 0 still carry weight tending
  to 1, but SoftmaxRate's pseudo-rate is stated for one rule's action;
  restating it for the summed weight of the optimal actions, as Mei et
  al. remark for bandits (arXiv 2005.06392v3, page 5), would drop the
  uniqueness hypothesis.
- 2026-10-20: the rocq MCP server's `rocq_start` and `rocq_query` on
  `Tensor/ExteriorLift` (and so presumably on any file over the tensor
  and exterior algebras) ran its proof server past its 4 GB cap and
  aborted; the file's proofs were developed by compiling truncated
  copies with `Show` outside the repository. On 2026-10-20 the same
  happened on `Tensor/JacobianArray`, which imports `Tensor/Contraction`
  (and through it the tensor product of modules) beside `Analysis/`. Two pitfalls met there:
  `generated_rec` needs `(op := plus) (e := zero) (inv := neg)` given,
  or the subgroup instance is left as a goal; and `strip_truncations`
  also destructs elements of a free module or a quotient (both are
  truncations), so revert them, or the quotient induction after it,
  before stripping a `merely` hypothesis.
- 2026-10-20: two planning notes for section 17's universe row ("Glue
  types and a univalent universe"), kept until it is split into
  sub-nodes (owner request). Licata, Orton, Pitts and Spitters show
  that a universe of fibrations cannot be built in the internal
  language of the presheaf topos alone; it needs a step about global
  elements. So the universe row builds the universe on presheaves
  directly, as Hofmann and Streicher's lifting does, rather than from
  Orton and Pitts's axioms. And in the Coq-HoTT foundation the type of
  small sets is a groupoid, not a set, so the lifted universe is not
  directly a presheaf of sets; the universe row's first sub-node
  decides how to handle this, and records the choice.
- 2026-10-20: `Tensor/IteratedPartials` takes the iterated partials and
  their continuity at every point of `Rⁿ`, not on an open set as Spivak
  does. Under a prefix the proof uses that two maps equal everywhere
  have equal partials; on an open set it needs maps equal near a point
  to have equal derivatives there, a congruence `Analysis/Derivatives`
  lacks (it has `derivable_pt_lim_ext` for maps equal everywhere).
- 2026-10-20: `Probability/IndependentProduct` keeps `Rabs_Rmax_pos_le`
  and `Rabs_Rmax_neg_le`, which are `Reals/Parts`' `pos_part_abs` and
  `neg_part_abs` read through `pos_part y = Rmax y 0`. Citing the
  `Parts` lemmas there (against the file's `Rmax` terms, by conversion)
  built the file but made `independent_product`'s universe constraints
  stricter, so `VarianceSum` and `IndependentBlock` failed with a
  universe inconsistency at their calls of it. Removing the copies
  needs the file's parts written as `pos_part`/`neg_part` throughout,
  or the cause of the constraint found.
- 2026-10-21: `Categories/SkewMonoidal` is a record beside `Monoidal`,
  tied to it by `monoidal_skew`, which sends a monoidal structure to the
  skew-monoidal one with `ρ` the inverse right unitor. `Monoidal` could
  instead be refounded as a skew-monoidal structure with inverses,
  sharing the whiskered tensor fields; a review of section 7 should
  judge whether that is worth the change to `MonoidalFunctor`,
  `MonoidalCoherence` and `CartesianMonoidal`.
- 2026-10-21: `scripts/check_standards.py` does not check a header's
  `Layer:` line (item 3 of `docs/standards/file-layout.md`). Besides
  `Experiments/SpecEquiv` (S8-1), 63 files lack one: 60 in `StatsBook/`,
  `Reals/Order`, `Reals/Ring` and `Smoke.v`. Their sections' next reviews
  find them; a check in the script would stop new ones.
- 2026-10-21: `TypeTheory/ComprehensionCat` and `ComprehensionTypeCat`
  cite Jacobs, "Categorical Logic and Type Theory" (1999), Definition
  10.4.2 and section 10.4, from memory; no copy was at hand. Check the
  definition number and the remark on split type-categories against the
  book, and correct the two headers and the ledger notes.
- 2026-10-21: instance search finds `IsCommutativeRing R` for the reals
  only when the file imports Hierarchy `Field`, `OrderedRing` and
  `OrderedField` (`Reals/Axioms` names it `R_cring` but declares no
  instance); without them a statement over `Algebra/` ring structures at
  `R`, such as `eval (pclass p)`, fails with unresolved `Plus R` and the
  other operations. `Analysis/PolyFun` imports them; an exported instance
  in `Reals/Axioms` would remove the need.
- 2026-10-21: Models of dependent type theory (d4) (`TypeTheory/CwFUniverse`)
  gives universes codes for the unit type and for the universes below,
  not for Π- or Σ-types: Hofmann's rule U-Π (section 2.1.6) needs a code
  over `Γ.El a` and its stability along `cwf_weaken`, as `CwFPi` has for
  types. The concrete codes of `CwFFamiliesUniverse` cannot carry Π
  without induction-recursion; a universe closed under Π there would be
  given as hypotheses, as `CwFFamiliesPi` takes its codes.
- 2026-10-21: Pitfalls met in `TypeTheory/PresheafTerms` and `PresheafCwF`:
  `o` is the composition notation, so `fun o => ...` does not parse; and
  `refine (lemma _ _ a idpath)` for a transport lemma whose path is a large
  term (from `path_codepsh` or `path_nattrans`) fails to unify, while
  `match goal with |- (transport _ ?p ?N).1 a = _ => exact (lemma p N a idpath) end`
  succeeds. A tactic packaging that match would shorten such proofs.
- 2026-10-21: sections 22 to 30 of the concept map, their reading lists
  under `docs/literature/` and seven layers (`Complex/`, `Functional/`,
  `Differential/`, `Fourier/`, `PDE/`, `Synthetic/`,
  `AnalyticCombinatorics/`) were added at the owner's request, with
  rows appended to sections 5, 6, 7, 11, 12 and 13. Their chapter and
  section numbers not marked † in `docs/literature/` are from memory:
  check each against the work before a file header cites it.
- 2026-10-21: section 5's Heine–Borel row in `R`ⁿ (compactness by open
  covers, `Topology/Compact`) is blocked on section 12: closed bounded
  boxes are compact once either finite products of compact spaces are
  (Tychonoff (a)) or sequentially compact metric spaces are compact
  (the compact metric spaces row), and the box's Euclidean metric is
  compared with the product. Both are absent; take one, then this row,
  which may then land in `Topology/`.
- 2026-10-21: pitfalls met writing `Analysis/Reciprocal`, `CosZero`, `Tan`
  and `Arctan`. Over `R`, `linarith` needs `Hierarchy/OrderedRing`
  imported, or it fails with unresolved `Plus R` ... `IsOrderedField R`
  instances. A `ltac:(linarith)` inside a `refine` term did not see the
  hypotheses of the surrounding goal; `assert` the fact first. The
  hierarchy notations have numerals up to `4` only, so `6` and `24` are
  written `2 * 3` and `2 * 3 * 4`. `field_paths` leaves its side
  conditions as `Logic.not (Req x 0)` in its own normal form (`2` as
  `Rplus R1 R1`, `2 * 3 * 4` as `2 * (2 * (2 * 3))`, in any order inside
  the `Logic.and`), so give `Rlt_Req_neq'` a positivity fact stated in
  that shape; a path `x <> 0` converts by `Reciprocal.neq_not_Req`, and
  ParamDerivative's `Rh_neq` proves the same inside its section. A
  lemma `neq_not_Req` in `Reals/Order` would serve every caller.
- 2026-10-21: pitfalls met writing `Analysis/GammaNat`. `ring_paths`
  fails with "not a valid ring equation" on a goal holding
  `pow x (S n)` for a variable `n`; rewrite `pow_S` first. `linarith`
  did not use `c * (l - e / 2 / c) < c * I` with `c * (e / 2 / c) =
  e / 2` beside it; rewrite the product to `c * l - e / 2` by
  `field_paths` first.
- 2026-10-21: inside a term built with the path concatenation `@`
  (as in `refine (_ @ ap (fun y => Rpower x (s - 1) * y) _)`), `1` was
  read as `idpath` and `s - 1` failed to typecheck ("- 1%path"). State
  the real equation with `assert` and `rewrite` it, as
  `ImproperPower.Rpower_pred` does.
- 2026-10-21: universes fixed by the tactic layer reach lemma statements.
  A section that registers a ring or field theory (`Add Ring`, `Add
  Field`) must be monomorphic: Rocq 9.1 refuses the registration in a
  polymorphic section ("Cannot add monomorphic constraints which refer
  to section polymorphic universes"), and Coq-HoTT's reflective `ring`
  ran out of memory on `1 * e + 0 = e`. Its fixed universe then reaches
  every type the section's lemmas are used at. Fixed 2026-10-21 for
  `OfQ`'s `FractionIdentities` and `LinearForm`'s `RingIdentities`,
  whose identities are now chains of the hierarchy's laws in
  polymorphic sections; the three per-lemma `#[local] Unset Private
  Polymorphic Universes` workarounds (`closed_of_lim`, `closed_l2_sub`,
  `ishilbert_l2`) went with them. The same day `R` became a
  `Monomorphic Axiom`: polymorphic, each instance `R@{u}` was a
  different type, and only the fixed universe had kept them one (with
  it gone, `Analysis/PowerSeries` failed to unify `R@{PowerSeries.33}`
  with `R_complete`'s `R@{Ring.1949}`). Still fixed: the example section of `DecFieldTactic`, which nothing uses. Write no new
  generic `Add Ring` section; prove a generic identity by hand.
- 2026-10-21: fixing `S13-6`, `rocq_start` by theorem and by position
  returned no goals in
  `Measure/Integral` (a section-local definition, `frac`, reported as
  not found), so its proofs were developed by building the file.
- 2026-10-21: the Gamma function (c1) cites E. Artin, *The Gamma
  Function* (1964), chapter 1, from memory: no copy was in reach. Check
  the statement and the chapter against the book, or cite another text
  that is. (c2)'s files, `Analysis/LogConvexUnique` and `BohrMollerup`,
  cite no text for the same reason; add the citation when one is
  checked.
- 2026-10-21: pitfalls met writing `Numbers/ConstructiveReals`. A
  hypothesis whose type mentions `Q` (there `IsCofArchimedean F`) put
  in a section `Context` fixes the universes of that `Q` rigidly, and a
  lemma of `Q`'s order (`Q_trichotomy`, `Q_ltb_iff`, any lemma proved
  through `int_ring`) then fails with "Cannot enforce Set = …"; as a
  lemma argument the same hypothesis's universes stay flexible and the
  proof goes through. `From Stdlib Require Import Setoid` shadows
  HoTT's `transitivity` and `irreflexivity`; write
  `HoTT.Basics.Overture.transitivity p q`, or use
  `pseudo_order_antisym _ _ (r, r)` for irreflexivity. In
  `Numbers/ApproxIVT` a standalone lemma `d / Q_two < d` and a direct
  `transport` of `Q_mid_lt_r` both failed on two instances of `Q_two`;
  `pose proof (Q_mid_lt_r 0 d p)` then `unfold Q_mid` inside the
  proof worked, as did leaving a `Qpos` a variable rather than writing
  `(1; idpath)`.
- 2026-10-21: section 2's "Reals, constructive (b)" and (c) are
  blocked. `IsField` has a total `Inv` constrained on elements apart
  from zero, and no total inverse on the Dedekind cuts can be defined
  without `ExcludedMiddle`: in sheaf models of the reals every map from
  the reals to the reals is continuous, and none agrees with `1 / x`
  away from zero (the value at zero cannot be chosen, the cut being
  inhabited only when its sign is known). So the cuts are not an
  `IsConstructiveOrderedField` constructively, and (c), stated over
  (b)'s instance, waits too. What is constructive: apartness, the
  pseudo-order, the pseudo-ordered ring (its multiplicative strong
  extensionality is the hard step) and the inverse of a positive cut
  (`Numbers/CutsInv`). Unblocking needs a decision: an inverse on the
  elements apart from zero (Coq-HoTT's `Recip` on a subtype) in
  `Hierarchy/Field` and `ConstructiveField`, or (b) restated as the
  pseudo-ordered ring alone.
- 2026-10-21: `linarith` fails with "No matching clauses for match" on
  a goal `Build_HProp (0 < x)`, as when an `IsConvexOn` over the
  half-line `fun x => Build_HProp (0 < x)` is applied and its subset
  hypotheses are left to `ltac:(linarith)`; `cbn; linarith` reads it
  (fixing S14-3 in `Analysis/LogConvexUnique`).
- 2026-10-21: in a statement whose type is not fixed by its other side,
  `- 1` reads as the truncation index `-1` (`Ci * Ci = - 1` in
  `Analysis/Complex` failed with "-1 has type trunc_index"); write
  `- (1 : C)`. Inside `@`, `(1 : R)` is still read as `idpath`; name the
  constant (`R1`), as `ComplexSeries.Cmod_1` does.
- 2026-10-21: pitfalls met writing section 6's convergence in
  distribution (b). (1) `Global Instance measurable_dist (f h : X -> R)
  `{!IsMeasurableMap f} `{!IsMeasurableMap h} : IsMeasurableMap (fun x
  => Rdist (f x) (h x))` in a section over `{IsSigmaAlgebra X}` never
  got past `Proof.` (a capped compile ran out of memory before the first
  tactic); the same statement as a `Lemma` with explicit arguments
  compiles at once (`Probability/ConvergenceInProbability`). (2) Only
  the numerals 0 to 4 have notations in `hierarchy_scope`; `7 * u`
  reads `7` as a truncation index, so `Analysis/MonotoneContinuity`
  writes its eighths as quarters of halves. (3) `ltac:(linarith)` as an
  argument of `refine` or `exact` fails with "Not convertible" when the
  goal it is given still has evars (`Rmin_pos _ _ ltac:(linarith) ...`);
  state the fact with `assert` first. (4) `linarith`'s ignoring of
  equalities (2026-10-20 above) extends to `eps = e + ... + e` from
  `Rhalf_sum`; with `clearbody` and `destruct` on the paths `a + a =
  eps` the variable is replaced, as `Probability/WeakConverse` does.
- 2026-10-21: after `exfalso` the goal is `Logic.False`, which
  `linarith` does not match ("No matching clauses for match"), met
  fixing `S15-6` in `MDP/SoftmaxUnbounded`; leave the goal `Empty`, or
  refute an inequality (`destruct (Rlt_not_le _ _ h ltac:(linarith))`).
  Matching `Logic.False` in `Numbers/Linarith` would remove the trap.
- 2026-10-21: a function of a sum of independent variables, against
  `independent_product`, needs each measurability proof of a map
  `R → R` built where it is used, by `borel_continuous_R` (target a
  universe above the source), not `measurable_real_continuous` and not
  one hypothesis shared between the independence and an integrability:
  either fixes universes the two cannot both meet ("Cannot enforce
  u <= v because v < ... < u"). `Probability/IndependentLeaveOut`'s
  `leave_out_moments`, `CentralLimit`'s `stein_term_bound` and
  `LindebergBound`'s `row_term_bound` follow this; a section lemma
  such as `measurable_leave_out_normalized`, whose universes the
  section fixes, cannot be used next to them. A lemma
  turning gen-measurability into `X`-measurability at a chosen universe
  would remove the trap.
- 2026-10-21: `Probability/SteinBound` (521 lines), `CentralLimit`
  (473), `LindebergBound` (440) and `IndependentLeaveOut` (314) pass
  the 250-line guideline. Split by subject: SteinBound's existence and
  second derivative (section 4) into a file of its own; CentralLimit's
  and LindebergBound's one-term bounds, whose proofs are most of each
  file, apart from the sums and the bounds. The two one-term bounds
  share their integrability and leave-out setup, which a lemma could
  hold once its universes allow it (the line above).
