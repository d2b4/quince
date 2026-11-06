# Pitfalls

Traps met while proving, grouped by tool, each with the way around it
and the date it was met. The backlog keeps work, blocked items and
decisions; a pitfall goes here (owner decision, 2026-10-21). Remove an
entry when the tool is fixed so that the trap is gone.

## linarith

- 2026-11-01: `linarith` took `expect (sign_space n) (fun s :
  fp_outcome (sign_space n) => g s)` and the same term with binder type
  `Fin n -> Bool` for two atoms, though they are convertible, and found
  no certificate. `set (x := ...) in *` on one spelling, then `change`
  on the hypothesis written with the other, made them one atom.
- `linarith` reads every hypothesis in the context, and a proof that has
  gathered fifty or so order facts and products can make one call run
  out of memory: `dune build` was killed and coq-lsp passed its 4 GB cap
  on `Complexity/AkraBazziCorrection.ab_phi_step`, while the same steps
  closed in 8 s after `clear - h1 h2 ...` kept the dozen they need.
  Before the closing steps of a long proof, clear what they do not use;
  inside a large context, prefer `Rle_trans` chains to `ltac:(linarith)`,
  which timed out there for `φ ≤ c ≤ 1/2` (2026-10-30).
- When a file has such a proof, coq-lsp cannot open any state in it
  (`rocq_start` reports `memory_exhausted`, since it checks the whole
  file). Copy the file to the repository root under a scratch name with
  that proof `Admitted`, start there, and delete the copy (2026-10-30).
- In `exact (lemma _ _ ltac:(linarith))`, `ltac:` runs before the
  holes are unified, so a side goal over an evar (`0 ≤ ?y`) fails with
  "no certificate". Give the arguments, or `apply lemma; [.. | linarith]`
  (2026-10-24, `MDP/SampleBudgetBound`).
- Products are distributed over sums (since 2026-10-22), but an
  inverse of a term with atoms is one atom: `/ (x * y)` is not
  `/ x * / y`, and `x * / x` is not `1`. Give such facts as
  hypotheses, `field_paths` equations proved first.
- Atoms are compared up to beta and conversion only when their heads
  are the same: the variable `t` of `set (t := ...)` and the term it
  names are two atoms. A hypothesis destructed after `set (t := ...)`
  still names the unfolded term, so `set` after the `destruct`, `in *`
  (2026-10-20).
- A goal that is an order fact only up to unfolding a definition
  needs `change` first: `lower cut_zero q` as `change (q < 0)`;
  otherwise it is read as a goal to prove by refuting the hypotheses,
  and fails with "no certificate" (2026-10-20).
- `ltac:(linarith)` inside a `refine` or `exact` term fails ("Not
  convertible", or the hypotheses of the surrounding goal unseen) when
  its goal still has evars, as in `Rmin_pos _ _ ltac:(linarith)`;
  `assert` the fact first, or give the goal by a cast,
  `(ltac:(linarith) : 0 < 1 - v)` (2026-10-21).
- After `generalize t h`, `h` stays in the context with `t` in its
  type; `linarith` then builds a term that `Qed` rejects ("Illegal
  application"). `revert h. generalize t.` instead (2026-10-22).
- `cbn` on a hypothesis about a `dot` or `sum_fin` over `Fin n`
  unfolds `Fin` in the binder of its function, `fun j : (fix Fin ...) n
  => ...`, and `linarith` (and `cring_paths`) then take it for an atom
  other than the same term with `fun j : Fin n`: "no certificate".
  `change` the hypothesis to the stated form instead of `cbn`, or
  `transport` it along the equation you have (2026-10-23).
- `pose proof t.2` for `t : Qpos` states `(fun e => 0 < e) t.1`, a
  beta-redex `linarith` does not read ("no certificate from the order
  hypotheses"); cast it, `pose proof (t.2 : 0 < t.1)` (2026-10-23).
- A function written inside `refine (tr (fun x => 2 * (c / 3 * phi x) - c / 3; ...))`
  keeps its `Plus`, `Mult` and `One` instances as shelved evars, which
  print as the usual operations, so `linarith` sees atoms other than the
  hypotheses' and finds "no certificate". `pose (h := (fun x => ...) :
  X -> R)` first, then `refine (tr (h; ...)); unfold h` (2026-10-24).
- A `destruct` of a pair with no `as` names its parts `fst` and `snd`,
  which then shadow the projections in later terms ("Illegal
  application ... The expression fst of type ..."); name them
  (2026-10-24).
- `linarith` finds "no certificate" from `c.2 : 0 ≤ c.1` for
  `c : nonneg_real`; use it in a term, as `Rplus_le_0_compat _ _ c.2 IH`
  or `Rmult_le_pos _ _ c.2 _` (2026-10-24, `Measure/SimpleStep`).
- After `set (y := e)`, a hypothesis proved later still names `e`, and
  `linarith` takes `y` and `e` for different atoms ("no certificate");
  `fold y in h` can miss it too. Restate it, `change (... y ...) in h`
  (2026-11-01, `DeepLearning/StageGradLarge`).

## ring_paths and field_paths

- 2026-11-05: `ring_paths` failed on `1 * X.1 f + 1 * X.1 g = X.1 f +
  X.1 g`, where the products came from `fst X.2 f g 1 1` (a derivation's
  linearity, Differential/Tangent), though it proves `1 * a + 1 * b =
  a + b` for variables; `rewrite !Rmult_1_l` closed it
  (`Differential/Tangent.derivation_plus`). A proof term made by
  `pose proof` is opaque, so a smooth function `(F; h)` built from it is
  not convertible to the one in the statement; bind such proofs with
  `set` (`derivation_chart_expand`).
- 2026-11-05: `ring_paths` fails with "not a valid ring equation" on a
  side that is `sum_fin 0 _`, though it reduces to `0`: `change` that side
  to `0` first (`Differential/Cotangent.covector_combination`).
- 2026-11-05: `ring_paths` fails with "not a valid ring equation" on
  `y j + t = (y + scalar t (fbasis 1 i)) j`, and `cbn` does not unfold
  the module operations on `fvec`; `change (y j + t = y j + t * 1)`
  converts it, after which `ring_paths` closes it
  (`Differential/SmoothOne`).
- 2026-11-05: `ring_paths` fails with "not a valid ring equation" on
  an identity that holds when two factors are convertible but not
  syntactically equal, such as `a (fun i => v (s (inr i)))` whose hidden
  `inr` type argument is `Fin (nat_add l k)` on one side and
  `Fin (l + k)` (the hierarchy's `+`) on the other, or a `set` variable
  against its body. State the regrouping as a lemma over variables,
  proved by `ring_paths`, and close the goal with `exact (lemma _ _ _ _ _)`,
  which unifies up to conversion (`Tensor/WedgeAssoc.mult_regroup_r`).
- `field_paths` leaves its side conditions in the Stdlib form
  `Logic.not (Req (Rplus R1 R1) 0)`; after `apply Rlt_Req_neq'` the goal
  `0 < Rplus R1 R1` defeated `linarith` with `Rlt_0_1` in context, while
  `exact (Rlt_Req_neq' _ Rlt_0_2)` closes it (2026-10-31,
  `Learning/FiniteAgnostic`).
- `ring_paths` reported "not a valid ring equation" for
  `b i - U i k * t - (a i - U i k * t) = b i - a i` with `U` a
  `matrix (R := R)`, while `linarith` proved it (2026-10-24,
  `Measure/LinearUpper`).
- `ring_paths` fails with "not a valid ring equation" on a goal holding
  `pow x (S n)` for a variable `n`; rewrite `pow_S` first (2026-10-21).
  It fails the same way when the equation needs `2 * / 2 = 1`, as
  `3 * e / 2 = e / 2 + e`; use `field_paths` (2026-10-21).
- `field_paths` leaves its side conditions as `Logic.not (Req x 0)` in
  its own normal form (`2` as `Rplus R1 R1`, `3` as `Rplus R1 (Rplus R1
  R1)`, `2 * 3 * 4` as `2 * (2 * (2 * 3))`, in any order inside nested
  `Logic.and`s); give `Rlt_Req_neq'` a positivity fact in that shape,
  `change (0 < (3 : R)); linarith` for `3` and `change (0 < 2 * 3);
  linarith` for `6`, while `linarith` proves `0 ≤ 6` as written
  (2026-10-24). A path `x <> 0` converts by
  `Reciprocal.neq_not_Req` (2026-10-21).
- A proof copied from one at `100` and `10` (`OptimalSampleBudget`'s
  `plugin_opt_value_eps`) did not finish at `1600` and `40` within 60
  seconds; restated with `100` and `ε/4` it took under a second. Keep
  numerals in ring and field steps small and scale afterwards
  (2026-10-24, `MDP/RuleSampleBudget`'s `loss_radius_le`).
- A sum written in a lemma's statement and the same sum in a goal can
  carry different commutative-monoid instance terms (one through
  `iscommutativemonoid_isabgroup` of the ordered field, one through
  `R_plus_commonoid`). They are convertible, but `ring_paths` and
  `field_paths` then see two atoms and fail with "not a valid ring
  equation", and `rewrite` finds no subterm. `set (s := fsum x)` folds
  both, since `set` matches up to conversion; in place of `rewrite`,
  chain with `Rle_trans _ _ _ (Rle_of_eq _ _ (lemma …)) _` (2026-10-28,
  `MDP/HardChainBound`, `Probability/PairAverage`).
- `Tensor/MultilinearExpand.multilinear_expand` over `N := R` states its
  `fsum` with `iscommutativemonoid_abgroup` of the module, which is not
  convertible to the `iscommutativemonoid_isabgroup` that the `Hint
  Extern` of `Differential/ExtDeriv` and its neighbours supplies;
  `reflexivity` and `fsum_ext` fail with "Unable to unify". The
  instance is a proposition: match both `@fsum _ _ _ ?i _ _ _` and
  `destruct (path_ishprop i j)`, as `Differential/PullbackExtDeriv`'s
  `fsum_instance` does (2026-11-05).

- `field_paths` states its nonzero side goals with `R1` for `1`
  (`Logic.not (Req (R1 + G x0) 0)`), and `solve_nonzero`, so
  `field_lra`, leaves them when the term is not a hypothesis's: `R1`
  itself, `1 + G x0`, `Rmax 1 y`. Close each with
  `apply Rlt_Req_neq'` and a positivity proof; `linarith` does not read
  `R1` as `1`, so give it the converted goal,
  `exact (ltac:(linarith) : 0 < 1 + G x0)`, and `R1 ≠ 0` is
  `Req_1_neq_0` (2026-10-30).
- 2026-11-05: `ring_paths` does not see through `scalar r x` at `Scalar R R`,
  and `cbn` and `unfold scalar` leave it failing with "not a valid ring
  equation". `change` the goal to `r * x` first, as in
  `Differential/ManifoldForm`.

## Notations

- 2026-11-05: `assert (oD : ...)` was a syntax error at `oD` in
  `Differential/BoundaryAtlas` (`[term level 200] expected`), so some imported
  notation makes it a token; the source of the token was not looked for. Renaming
  the hypothesis (`oDm`) cleared it.
- 2026-11-05: `o` is a token, HoTT's composition, so `fun o => ...` is a syntax error: "[open_binders]
  expected after 'fun'". Name the variable something else.
- 2026-11-05: `oD` is a token, HoTT's `g oD f` for `composeD`, so `as oD` is
  a syntax error ("[simple_intropattern] expected after 'as'"), though it reads
  as "open domain". `oR` fails the same way: `HoTT/Basics/Notations.v` reserves
  it (`Reserved Infix`), so `Locate "oR"` finds nothing. Use a name like `odom`.
- 2026-11-05: the list notations `[j]` and `[l, j]` are in
  `list_scope`; a file that opens only `hierarchy_scope` fails with
  "Unknown interpretation for notation "[ _ ]"". Add
  `Local Open Scope list_scope.` (`Differential/ExtDeriv`).
- 2026-11-04: `(matrix_rank (fun u v => c * (q u * q v)) <= 1)%nat`
  reads the real product `c * …` as `nat` multiplication ("c has type R
  while it is expected to have type nat"); write
  `leq (matrix_rank (fun u v => c * (q u * q v))) 1`
  (`LinearAlgebra/RankConj`).
- 2026-11-01: inside `{x : A & P * Q}` over `R`, `*` parses as the
  ring's multiplication unless the statement ends in `%type`. When `P`
  or `Q` itself contains a product of reals, such as `alpha i * a i j`,
  then `%type` breaks that product instead. Write `prod P Q` there.
  The identifier `o` is HoTT's composition, so `pose proof ... as o`
  is a syntax error.
- 2026-10-30: a file importing only HoTT's `Basics` and `Types` has no
  `+` on `nat`: `(k + n)%nat` fails with "The term k has type nat while
  it is expected to have type Type", since `+` is then only the sum of
  types. `Fin (k + m)` still parses, through `Fin`'s argument scope.
  Import `Spaces.Nat.Core` for `nat_scope`'s `+`.
- 2026-10-30: with `Truncations.Core` imported, a bare `0` as the first
  component of a dependent pair whose type is not yet known, as in
  `exact (0; (nil; ...))` against `{N : nat & ...}`, is read as a
  `trunc_index` ("cannot unify trunc_index and nat"). Write `0%nat`
  (`Logic/HenkinExtension`).
- 2026-10-30: under `hierarchy_scope`, `n / b` and `n.+1` in a tactic
  or in a statement over `R` read as the field's division and as
  `trunc_index`'s successor ("Could not find an instance ... Inv nat",
  "has type trunc_index"). Write `(n.+1 / b)%nat` in `set` and
  `assert`, and `S n` in a hypothesis such as `T (S n) = a * T (S n /
  b)%nat + g (S n)` (`Complexity/DivideConquer`).
- 2026-10-29: an abbreviation `Local Notation f := (M.f U0 El0)`, used
  to call a split-off file's declarations without their section
  arguments, works applied (`f x xn ...`, implicit arguments still
  inserted) but not under `@`: `@f n` read `n` as the next explicit
  argument. Write `@M.f _ U0 El0 n` there (`TypeTheory/FibDecode`).
- 2026-10-29: `*)` ends a comment wherever it appears, so a header
  writing a point as `[(ρ, *)]` closes the comment early and the build
  fails with "Syntax error: illegal begin of vernac" at that line.
  Write the point some other way (`TypeTheory/PresheafGlueTop`).
- 2026-10-28: a notation must stand for one term. `Local Notation
  W e := (M N1 I P S ob V (w e).1 (w e).2)`, meant as the arguments of
  several lemmas, failed with "Illegal application": it parses as
  `M` applied to the rest. Write the arguments out
  (`TypeTheory/CwFSoundness`).
- 2026-10-24: a section variable or binder named `S` hides the
  constructor `S` of `nat`, so `ap S e` or `tr (S n; u)` then fails
  with a type error about the family, not about the name. Name a family
  of subsets `C` (as `SetSemiring` does) or `A`.
- Every numeral reads in `hierarchy_scope` (known defect S1-5, fixed
  2026-10-21): `n` is the term `1 + (1 + ... 1)` and `- n` is `neg n`,
  so `6` is not `2 * 3` up to syntax; relate them with `ring_paths`.
  Inside a `path_scope` notation such as `p @ q`, the operands of the
  operations and the arguments and casts of type `R`, `Q` or `C` read
  in `hierarchy_scope`, but a numeral that is a whole side of `=`, or
  cast to a carrier that is a variable, still reads as `idpath`: write
  `x = (1 : R)` or `(x = 1)%hierarchy` there (2026-10-21).
- With `Analysis/Complex` imported, an equation between numerals
  alone, such as `assert (z : 2 * 1 = 2) by ring_paths`, can elaborate
  in `C` and fail to unify with the goal in `R`; cast one numeral,
  `(2 : R) * 1 = 2` (`Statistics/CharFnContinuity`, 2026-11-01).
- `o` is the composition notation, so `fun o => ...` does not parse,
  and a variable cannot be named `o` (2026-10-21).
- `a - b` is notation for `a + - b`, and `/` for `x * / y`; a rewrite
  of one into the other changes nothing (2026-10-21).
- A numeral in a `nat` or `Int` position also reads in
  `hierarchy_scope` and then asks for `Plus nat` or `One nat`: write
  `(7%nat; isprime_7) : Prime`, `p <> 2%nat` and `legendre p 2%int`,
  and keep `*` between ring elements out of a `%type` scope (write
  `prod A B` there) (2026-10-22, `NumberTheory/Legendre`).
- In `{x : A & (B * C)%type}`, a `+` between naturals inside `B` or
  `C` reads as a sum type ("has type nat while it is expected to have
  type Type"), as `length P + i` did in a run's end label: write
  `(length P + i)%nat` (2026-10-31, `Logic/MuCompileComp`).
- A product over `Fin n` is `@sum_fin A mult one n f`; give
  `sum_fin_plus` and `sum_fin_ext` their `A`, `mult`, `one` and both
  integrands explicitly, since unifying `?f k * ?g k` with a class of
  `zmod` unfolds the quotient (2026-10-22, `NumberTheory/GaussLemma`).

- With `Measure/Borel` imported, the unqualified `measurable_bot` and
  `measurable_join` are Borel's lemmas about the generated σ-algebra, not
  SigmaAlgebra's; write `SigmaAlgebra.measurable_join _ _ mU mV` and
  `@SigmaAlgebra.measurable_bot R _ _` (2026-10-24,
  `Measure/StepFunction`).
- Under `Local Open Scope nat_scope`, `(n = h + h) + (n = S (h + h))`
  parses the outer `+` as `nat_add` ("has type Type while it is
  expected to have type nat"); write `sum (...) (...)`, and `prod`
  for `*` (2026-10-30, `Complexity/SortingBound`).
- A file that writes `Tm Sg (sig_bind c i + n)` (or any `+` on `nat`
  inside a type argument) must import HoTT's `Spaces.Nat.Core`
  itself: without it `+` is the sum type even under `%nat`, and the
  error is "has type nat while it is expected to have type Type"
  (2026-10-31, `Logic/FormDec`).
- 2026-11-05: `oD` is HoTT's dependent composition notation
  (`g oD f`), so `assert (oD : IsOpenVec D)` is a syntax error,
  "[term level 200] expected after '('"; name it `oDk`
  (`Differential/SmoothMap`).
- `o` is HoTT's composition notation, so a binder named `o`, as in
  `(o : option A)`, is a syntax error, "[name] expected after '('"
  (2026-10-31, `Logic/NdEnum`).
- 2026-11-05: `o` is a notation, so `pose proof ... as o` is a syntax error,
  "[simple_intropattern] expected after 'as'". Use another name.

## Universes

- 2026-11-05: `refine (stokes_half_reading ...)` and `exact (chart_integral_boundary ...)^`
  failed with two `integral (lebesgue_vec n)` that print alike ("Unable to unify"), with no
  "Universe inconsistency". The instances were incompatible: `integral_diffeo` has `integral`'s level below a level of
  `lebesgue_vec`, and `integral_lebesgue_vec_permute`, through `measurable_into_vec`, had it
  above. To find such a thing: put the attempt in a scratch file with
  `Set Printing Universes`, `Print` the two lemmas, match the printed instance's positions and search
  the constraints after `|=` for a cycle. A map on `Fin n -> R` that a measure is pushed along
  goes through `measurable_vec_map_change` (`Measure/LebesgueVecInvariant`). Keeping the
  universes flexible with `Definition ... := ltac:(...)` did not help.
- 2026-11-05: `IsCompact` cannot take a cover whose index holds `vec -> HProp` when the compactness
  hypothesis sits at a lower universe, so a cover indexed by the sets themselves is refused. Index by
  data (`vec * R`) and put `LEM (merely (BallData a d))` in the set
  (`Differential/StokesHalfReading`, `ball_set`), or resize the sets with `lower_subset`
  (`Topology/Subspace.compact_sub_closed`).
- 2026-11-05: a section `Context` holding `hDa : IsHalfExtDeriv Vc a Da`
  made `refine (ext_deriv_basis_zero ...)` fail with two `ext_deriv` terms
  that print alike and differ in universe instance, one with a section
  level such as `StokesHalfChart.236`, the other with `Set`s. Taking `hDa`
  out of the `Context` and giving it to each lemma as an argument fixed it
  (`Differential/StokesHalfChart`).
- 2026-11-05: `IsCompact` quantifies over the cover's index type, so one compactness
  hypothesis has one index universe. `heine_borel_euclid` fixes it at `R`'s, and a cover
  indexed by open sets of `M` asks for more: "universe inconsistency: Cannot enforce X = R.u0".
  Index the cover by `nat` where a countable family will do
  (`Differential/PartitionExists`, `exists_partition_on`, through `interior`).
- 2026-11-05: a hypothesis in a section `Context` fixes its universes, so
  `ho : IsOrientedAtlas ...` there gave a `det (jac i j x)` that printed the same
  as `chart_form_top_transition`'s but would not unify ("Unable to unify `det ...`
  with `det ...`"), and `ring_paths` reported "typing error while applying ring".
  Taking `ho` as an argument of each lemma instead cured it
  (`Differential/ChartIntegral`). Filter such errors through a regex removing
  `@{...}` before reading them: they ran to 60,000 characters.

- 2026-11-05: in `Learning/SymmetrisationBlock`'s and
  `SymmetrisationGhost`'s sections over the first
  block's σ-algebra `G = measurable_generated (block_event z m)`, a
  fact derived through a map measurable for `G` puts the events of `R`
  above `G`'s universe, and a later use at `X`'s σ-algebra then fails
  with "Universe inconsistency": `rind C` made `G`-measurable and fed
  into an `IndependentRV` that `IndependentProduct.independent_product`
  rejects, and `IsMeasurableMap (d i)` derived from
  `@IsMeasurableMap X R G _ (d i)` by `measurable_of_block`. Show that
  a preimage is in `G` set by set (`ec_point` reads each preimage of
  `rind C` as `⊤`, `C`, its complement or `⊥`), and take
  `X`-measurability as its own hypothesis (`expectation_sup_block`'s
  `md'`). In `Learning/RepresentativenessGhost`, whose header registers
  `issigmaalgebra_R`, `exact _` for `IsMeasurableMap (fun x => Rmax 0
  (r - emp x))` gave an instance at the wrong universe; the explicit
  `measurable_real_max _ _ (IsMeasurableMap1 := measurable_real_plus _ _)`
  was accepted.

- 2026-11-05: in a chain of paths through `MeasureAgree.lintegral_agree`
  with `DiffeoMeasurableEq.det_measure`, the step
  `lintegral_with_density` on `det_measure` fails with a type that
  prints the same as the goal (universes), and an `IsMeasurableMap f`
  hypothesis on `fvec n` is rejected for "the same" instance ("Could
  not find an instance", or "cannot unify is_measurable@{..}"). State
  the `det_measure` step as a lemma of its own, pass the agreement as
  `fun E mE => ... (measurable_vec_change n E mE)`, and pass every
  measurability of a map on `fvec n` as
  `fun B mB => measurable_vec_change n _ (m B mB)`
  (`Differential/DiffeoIntegral.lintegral_diffeo_compose`).
- 2026-11-05: `SigmaFiniteUnique.restrict_unique` on two measures built
  from `lebesgue_vec` (`DiffeoMeasurableEq.image_measure V h` and
  `det_measure U Dg`) fails with "Could not find an instance for
  IsMeasure" when the equation it proves is stated by a lemma or an
  `assert`, and when the measures' `IsMeasure` proofs pass sets through
  `measurable_diffeo_image` or `measurable_det_real_on` unchanged. Pass
  every such measurability through `VecSigma.measurable_vec_change`,
  apply `restrict_unique` to the two measures first in the proof, and
  compose the remaining steps as one path. Its `hgen` must come through
  closed boxes (`VecOpenSigma.generated_isopenvec`): through Borel
  cylinders the open sets' σ-algebra must sit above the Borel sets of
  `R`, which the π-λ step forbids ("Cannot enforce u <= v")
  (`Differential/DiffeoMeasurableEq.lebesgue_vec_diffeo`).
- 2026-11-04: `MeasurableSelect.measurable_select` rejects the levels
  `measurable_fin_argmax` proves for the same map ("Unable to unify" on
  two `Build_HProp (... = d)` that print alike): the levels' `HProp`
  sits at other universes. Pass `measurable_iff _ _ (measurable_fin_argmax
  ...) (fun x => (idmap, idmap))` (`Learning/ETCEntry.measurable_etc_gt`).
- 2026-11-04: measurability for a generated σ-algebra
  (`measurable_generated (select_event Z s N)`) proved inside a proof,
  by `assert` or after `set (G := measurable_generated ...)`, fails with
  "universe inconsistency" at `measurable_real_const`; so does
  `independent_product` on an independence proved with
  `measurable_idmap` for the identity on the entry's side. State the
  generated measurability as lemmas of their own, prove the constant
  `0` by `measurable_iff` with `measurable_top`/`measurable_bot`, and
  give the identity's measurability as `borel_continuous_R (fun y => y)`
  in a `simple refine` hole (`Learning/UCBDecomposition.expect_gt_reward`).
- 2026-11-04: one hypothesis `IsMeasurableMap fX` on `R` cannot serve
  both a dilation of Lebesgue measure on `R` (`lintegral_undilate`,
  through `IntegralDilate`) and Tonelli over `lebesgue × lebesgue` with
  the integrand `(v, w) ↦ fX (v * w)`: `measurable_compose` with
  `measurable_real_mult fst snd` puts `fX`'s source σ-algebra a universe
  above the product's, which Tonelli puts at Lebesgue measure's, so the
  dilation's use closes a cycle ("Could not find an instance for
  IsMeasurableMap fX" with it in context, or "Cannot enforce u <= v
  because v < u"). The same holds for a Borel `B` read as
  `fun p => B (snd p)` through `measurable_snd`, and for lemmas of one
  `Section` whose `Context` fixes the universes for all of them. Take
  `(v, w) ↦ fX (v * w)` measurable as a hypothesis of its own, read `B`
  through `x ↦ 1 * x` (`measurable_real_mult (fun _ => 1) snd`, then
  transport), and state the dilation and Tonelli steps as lemmas outside
  the section (`Probability/QuotientDensity`).
- 2026-11-04: `QuotientDensity.quotient_density`'s law hypothesis for
  the denominator `Y` cannot take the law `Statistics/FDensity.gamma_law_div`
  proves for `Y/c` (it built through `section_quotient`): the instance
  is rejected ("Unable to unify" on `with_density` and `gamma_dens`
  instances) in a proof, in a lemma outside any section, and in a
  `Definition` with no stated type, so the clash is in the two lemmas'
  constraints, not in the statement. The numerator's slot takes it.
  Rescale only the numerator: `(Y₁/m)/(Y₂/n) = (Y₁/(m/n))/Y₂` holds
  everywhere since `/0 = 0` (`FDensity.f_law`).
- 2026-11-02: an induction on `n` whose hypothesis mentions
  `lebesgue_vec n` (`Statistics/ProductDensity.with_density_vec_box`)
  cannot step through `IteratedVec.lintegral_lebesgue_vec_S`, nor
  through a separately stated lemma relating `lebesgue_vec n.+1` and
  `lebesgue_vec n`: the `lebesgue_vec n` they produce sits at universe
  instances that neither the hypothesis nor a measurability proof built
  with `measurable_real_mult` on `Fin n -> R` can meet ("The term X has
  type T while it is expected to have type T", or "Could not find an
  instance" with the instance in context). Unfold `λⁿ⁺¹` instead:
  `lintegral_pushforward (H1 := measurable_prod) vec_snoc
  (prod_measure (lebesgue_vec n) lebesgue)`, rewrite the integrand as a
  function of `fst p` and `snd p`, and apply `tonelli_l`, whose
  `lebesgue_vec n` is then the hypothesis's own; build the product-space
  measurability from `measurable_fst`, `measurable_snd`,
  `measurable_compose` and `measurable_real_mult`, not through
  `vec_snoc`. Prove the successor case before the base case (`2:{ … }`
  first): the base case's lemmas fixed the statement's universes so
  that the successor case then failed.
- 2026-11-02: a map `y ↦ Π_{i<n} fᵢ(yᵢ)` on `Fin n -> R` proved
  measurable by induction through `vec_init` fixes the vector
  σ-algebra's universes apart from `lebesgue_vec`'s. Prove it as a
  product over `Fin n` of maps on the one space `Fin n -> R`, each a map
  on `R` composed with `measurable_vec_coord`
  (`Statistics/ProductDensity.measurable_prod_fin_real`, as
  `Measure/LinearChange.measurable_linear_form` does for sums).
- 2026-11-02: `Probability/Lindeberg.lindeberg_clt`, and so
  `LindebergLevy.lindeberg_clt_weak`, refuses a proof of
  `forall m k, IsMeasurableMap (F m k)` built by `measurable_real_mult`
  (or `exact _`) from the ambient σ-algebra: "Universe inconsistency",
  or "Unable to satisfy ?H1 (preimage ...) <= H1 (preimage ...)". The
  same measurability built by `measurable_compose (f k) g` from the
  given `hm k` is accepted (`LindebergLevy.lindeberg_levy`,
  `Statistics/ScoreNormal.score_clt`).
- 2026-11-02: in `Statistics/WaldConsistency.wald_separation`,
  `pose (Q := fun (i : Unit + WaldBall) w n => match i with ... end)`
  and then `eventually_as_list P Q hQ l`, with `l` the finite subcover
  that `IsCompact` returned, fails with "l has type list@{u} (Unit +
  WaldBall@{...}) while it is expected to have type list@{v} (...)": the
  `pose` fixes `WaldBall`'s instance (some universes to `Set`) apart
  from `l`'s. Giving the family and its proofs inline in the
  `eventually_as_list` call works.
- 2026-11-01: `WeakConvergence.continuous_mapping` applied to
  `w : weak_conv (fun n => law P (f n)) Q0`, with `Q0` an arbitrary law
  on `R` bound by the theorem, fails with "The term w has type T while
  it is expected to have type T": the instances of `weak_conv` differ
  (the predicates of `law P (f n)` sit at `X`'s universe, those of `Q0`
  at `R`'s). Explicit instances and an eta-expanded `w` do not help.
  Proving the step inline by `expectation_law` on each side works
  (`Probability/DeltaMethod.delta_method`). `continuous_mapping_rv`,
  whose limit is `law P f0`, is not affected.

- 2026-11-01: a lemma `IsCompact (⊤ : box -> HProp)` on a subtype
  `box`, proved by `CompactSubspace.compact_subspace`, did not unify
  with `stone_weierstrass`'s compactness argument (the universes of
  `merely` and `box` differed), while the same proof term given inline
  did (`DeepLearning/ExpSpan.exp_span_dense`).
- In a section, a `Context` mentioning `glue_ty w` (section 17) in a
  command after the one declaring `w` took about 106 seconds to
  elaborate, each time; in the same `Context` command as `w`, or with `w`
  as a binder of the definition, it took 0.04 seconds. Declare `w` and
  every variable whose type mentions `glue_ty w` in one `Context`
  command, as `GlueFamPartial` and `GlueWeakBase` do; then a `KanStr A`
  declared there also stops fixing `kan_comp`'s universes against a later
  definition's (2026-10-29, `TypeTheory/GlueWeakBase`).
  The statement of a lemma about `psh_ty_mor (incl Γ φ) (glue_ty w)`
  under such a `Context` did not elaborate in 120 s; with `w` a binder it
  took 0.5 s (2026-10-29, `TypeTheory/GlueRestrict`).
  The same holds for a term: with `A B w` a section `Context`, `Check
  (line_ty A B w)` took 75 s; as binders of the declaration, 0.03 s
  (2026-10-30, `TypeTheory/UaCoerce`).
  So does a statement: `EquivStr (ungl w)` with `w`, `K`, `E` a section
  `Context` took 78 s, and over 120 s with `ungl w` ascribed its type;
  as binders, 0.04 s. A build that hangs on a `Definition` line is this
  case (2026-10-30, `TypeTheory/UnglueEquiv`).
- A statement naming both `UnivCompType.ucomp_tm` of a problem (`t`,
  `b`, `a` in the universe `fib_univ_ty U0 El0 U El uf e_uf Γ`) and of
  its restriction along `h` failed with a universe inconsistency on `b`
  when `U`, `El`, `uf`, `e_uf` and the problem were a section `Context`;
  as binders of the theorem it elaborated (2026-10-29,
  `TypeTheory/UnivCompTypeSubst`).
  A statement about `wg_base (partial_map_subst σ w) (kan_subst σ A K)`
  under one `Context` declaring `σ`, `w`, `K` and the inputs did not
  elaborate in 300 s; with every variable a binder it took well under a
  second (2026-10-29, `TypeTheory/GlueWeakSubst`).
- `exact` of a lemma about `PresheafGlueFibre.unglue` on a goal stated
  with `(unglue_map w).1` (as `pfam_map (ungl w)` reduces to) timed out
  at 30 s even with every argument given; the same lemma restated with
  `(ungl w).1` and proved by `exact` of the first closes the goal at once
  (2026-10-29, `TypeTheory/GlueKanSubst.elv_ungl_subst`).
- `KanCapRead.cap_read`'s argument is a `PFam` with two universes
  identified, and `kan_comp`'s `Cap` over section variables does not fit
  it. Pass the composite through `pfam_mono (fun _ _ p => p)`, which
  retypes it (2026-10-29, `GlueWeakBase.wg_base`).
- A measurability proof of a map `R → R` must be built where it is
  used, by `borel_continuous_R` (target a universe above the source),
  not `measurable_real_continuous` and not one hypothesis shared
  between an independence and an integrability: either fixes universes
  the two cannot both meet ("Cannot enforce u <= v because v < ... <
  u"). `Probability/IndependentLeaveOut`'s `leave_out_moments`,
  and `SteinRow`'s `stein_row_term` do this; a section lemma whose
  universes the section fixes, such as `CentralLimit`'s former
  `measurable_leave_out_normalized`, cannot be used next to them. A lemma turning gen-measurability into `X`-measurability at
  a chosen universe would remove the trap (2026-10-21).
- A map `R → R` measurable by `borel_continuous_R` has its source a
  universe above its target, so `f ∘ g` lands a universe above `f`, and
  `f` and `f ∘ g` cannot be added or compared in one `Lᵖ`. For a
  homeomorphism such as `x ↦ x - t`, prove the Borel sets closed under
  it directly: pull back each σ-algebra `M` in `borel`'s quantifier
  (`measurable_image g M`, at `M`'s universe) and check the open sets,
  as `Measure/IntegralTranslate`'s `measurable_R_translate` does
  (2026-10-24, Density in `Lᵖ` (d)).
- "Could not find an instance for `IsMeasurableMap (fun x => f x - g x)`"
  can mean only that `Measure/MeasurableReal`, which declares
  `measurable_real_plus` and `measurable_real_opp`, is not imported, or
  that `Measure/IntegralTranslate` (for `x ↦ x - t`) is not
  (2026-10-24).
- A hypothesis whose type mentions `Q` (as `IsCofArchimedean F`) put in
  a section `Context` fixes that `Q`'s universes rigidly, and a lemma
  of `Q`'s order (`Q_trichotomy`, `Q_ltb_iff`, anything through
  `int_ring`) then fails with "Cannot enforce Set = …"; as a lemma
  argument it stays flexible (2026-10-21, `Numbers/ConstructiveReals`).
- A class that quantifies over rings, as `Algebra/Integers`'s
  `IsIntegers Z` (a map into every ring `A`), fixes `A`'s universe as
  one of its own. `IsRing` is not cumulative and `Int`'s ring instances
  live in `Set`, so mapping a model into `Int` forces that universe to
  `Set`, and mapping it into itself forces it to the model's: a lemma
  doing both fails ("Cannot enforce Set = …") unless the model is
  `Z : Set`, given as a lemma argument, since a section `Context`
  makes its universes rigid (2026-10-22, `Algebra/IntegersOrder`).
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
- A theorem inside a `Section` whose statement drops a section variable
  (as `{k & fcard S = 1 + k * p}` drops the Sylow subgroup `P`) has the
  universes of that statement minimised, some to `Set`, while the
  section's lemmas about `P` keep the section's rigid universes; using
  them fails with a long "cannot unify" between two instances of the
  same term (`fixed@{…} pact sb`), and an instance declared in the
  section is not found for the same reason. State the theorem after
  `End`, taking `P` as an argument, so each lemma gets a fresh universe
  instance (2026-10-22, `Algebra/SylowCount`'s
  `sylow_count_congruence_at`).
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
- A section variable's universes are fixed for the whole section, but
  each lemma's constraints on them stay with that lemma, so two lemmas
  can each check and a third that uses both fail with a universe
  inconsistency or a hang in instance search. In
  `Probability/DoobProcess` a measurable `g` on sequences, composed
  with a map from `X`, set its σ-algebra's universe equal to `X`'s, and
  composed with a map from a product set it above; a lemma using both
  hung. Route every composite through one shape (there, the product) and
  give instances by name to see the inconsistency instead of a timeout
  (2026-10-23).
- A σ-algebra generated and then used by induction (`measurable_into_seq`,
  `measurable_pair` from a generated source) sits one universe above the
  σ-algebra the induction lands in. A lemma that needs its `Y` below the
  ambient σ-algebra of `X` (as `Freezing.freeze` did, through
  `prod_measure_unique`'s choice universe) cannot take a `Y` reached that
  way from a sub-σ-algebra of `X` (known defect S6-22, 2026-10-23).
  Records such as `IsSigmaAlgebra` are not cumulative, so an induction
  into `X`'s σ-algebra (`measurable_into_generated`, `generated_least`)
  pins the generated σ-algebra's universe to `X`'s; `fubini_r` and
  `prod_measure_unique` (choice) pin it below the choice universe. To
  free it, run the uniqueness on a σ-algebra that is the intersection of
  the two (`Freezing.law_measurable`, through
  `prod_measure_unique_sub`) and integrate with `fubini_l` only
  (S6-22's fix, 2026-10-23).
- A measure used only to run Fubini still sets universes. Measuring
  `y ↦ ∫ F (y, w) dμ(w)` with `measurable_param_integral` and the law of
  a map from `X` as the first factor's measure ties that factor's
  σ-algebra to `X`'s; in `Probability/DoobProcess` it kept the past
  σ-algebra below `X`'s, so `IsMartingale` could not also take a step
  that needs the past inside `X`'s σ-algebra. The lemma's conclusion
  does not mention the measure: pass a point mass,
  `pmeasure (dirac y0)` (2026-10-23).
- Beside `Freezing.freeze` on a past `W` measured for a generated
  σ-algebra, measuring `φ ∘ (W, f j)` or `x ↦ ∫ φ (W x, f j w)` for
  `X`'s own σ-algebra fails with a universe inconsistency
  (`McDiarmidIncrement.mgf_step`). Take integrability from an equal function
  measured another way (moved along the pointwise equation), and to
  compare two integrals freeze their nonnegative difference and use
  `expectation_nonneg`, which needs no measurability (2026-10-23).
- `Base.continuous_base` and `open_base_least` form the union of the
  base's members, so the base's index must sit in the universe of the
  subsets (`u0 <= u1` in `continuous_base`'s constraints). A base
  indexed by opens, as `ProductTopology.rectangle` is, fails there with
  "cannot ensure that Type@{..} is a subtype of Type@{..}". Prove
  continuity point by point and close with
  `Interior.open_of_neighborhood` under `PropResizing`, as
  `ProductTopology.continuous_pair` does. `IsCompact` takes covers
  indexed by such a type without trouble (2026-10-24).

- A σ-algebra generated over a family that mentions another generated
  σ-algebra sits a universe above it, and a measurable map into a
  generated σ-algebra forces its source below it. So a σ-algebra on
  `Fin n -> R` defined by generation for every `n` cannot be used by an
  induction on `n` that passes through the product with `R`: the
  hypothesis and the step need different universe instances ("Cannot
  enforce u = v because v <= ... < u"). Resize it with
  `DistSet.resize_hprop` under `ExcludedMiddle`, as
  `Measure/VecSigma`'s `measurable_vec` does (2026-10-24, Integration
  on `R`ⁿ (a1)).
- `MeasurableMap.measurable_compose f g` takes the measurability of `f`
  and `g` as implicit instances, not explicit arguments; with a lemma
  such as `measurable_fst` that is not an instance, `pose proof` it
  first. Unifying `g o f` against a lambda can otherwise run until the
  memory cap stops the build (2026-10-24).
- `IsSigmaAlgebra` is not cumulative, so a σ-algebra eliminated into
  from a generated one must have its values in exactly the universe the
  generated one quantifies over. At the instance where
  `LebesgueVec.ismeasure_lebesgue_vec` holds, `vec_generated` and the
  Borel sets of `R` quantify over different universes, so one σ-algebra
  cannot be the target of both eliminations; the failure shows only as
  "Could not find an instance for IsMeasure (lebesgue_vec n)" or a
  type mismatch with equal printed terms. Resize the target and read it
  at two instances, converting through the proposition it resizes, as
  `Measure/VecBoxUnique.generated_vec_box` does. Lemmas proved through
  MeasurableReal on `Fin n -> R` (`measurable_real_plus` and the like)
  fix `measurable_vec`'s universes the same way; for a coordinate map
  compose `measurable_vec_coord` with a map on `R` instead. To find the
  culprit, abstract one argument at a time as a `fun` binder in a
  `pose proof` and see which abstraction makes it typecheck
  (2026-10-24, Integration on `R`ⁿ (a3)).
- A polymorphic lemma's statement fixes its universes: the proof can
  order them but cannot make one equal to another, or to a global one
  such as that of `R`. A statement with `lebesgue_vec` on both sides has
  two instances, and a lemma proved at universes minimised to those of
  `R` (stated with `inl c` for a non-negative real `c`, say) cannot be
  applied inside it. Errors show as "Unable to unify" or a type mismatch
  between terms that print the same. State constants as `c : ennreal`
  (`MeasureScale.ismeasure_scale`), give each instance as a term at its
  use (`(IsMeasure0 := ismeasure_epushforward ... (IsMeasure0 :=
  ismeasure_lebesgue_vec n) (IsMeasurableMap0 := ...))`) rather than by
  `pose proof` before it, and pass `rho` to `measure_vec_unique`
  explicitly: instance search otherwise takes `rho := lebesgue_vec n`.
  To find the clash, print both types with `Set Printing Universes` and
  compare the instances position by position (2026-10-24, Integration
  on `R`ⁿ (a4b)).
- A hypothesis `forall E, is_measurable E -> ...` that a lemma passes
  on (`MeasureAgree.lintegral_agree`'s agreement of two
  measures) gives `is_measurable` at the σ-algebra instance of that
  lemma's own `lintegral`. Feeding it to a lemma on `lebesgue_vec`
  directly fails with a type mismatch between terms that print the
  same, and every instance printed differs only by fresh universes, so
  the search for a pinned universe finds nothing. Convert the hypothesis
  with `VecSigma.measurable_vec_change` (2026-10-24, Integration on
  `R`ⁿ (a4c)).
- A map into `Fin n -> R` proved measurable by `measurable_into_vec`
  has its source σ-algebra above its target, so an invariance theorem
  proved by pushing `lebesgue_vec` along it, as `LebesgueVecInvariant`'s
  were until 2026-10-29, relates two strictly ordered instances and cannot be used with
  both sides at one instance; an induction that chains such theorems
  then fails. Read the map's measurability through
  `VecSigma.measurable_vec_map_change`, as
  `LebesgueVecInvariant.lebesgue_vec_permute` does. A map proved
  measurable through the product σ-algebra on `(Fin n -> R) * R` also
  fixes the Borel universe of its preimages to that of `R`; sum
  coordinates over one source instead (`measurable_sum_fin_real`)
  (2026-10-24, Integration on `R`ⁿ (a4b)).
- The measures of the sections, `t ↦ λⁿ(E_t)`, are measurable
  (`measurable_section_measure_r`) only at a universe below the product
  σ-algebra's, so `lintegral_pushforward` and `lintegral_scale` cannot
  take them in a proof that also uses `lebesgue_vec_sections`. Compute
  the sections pointwise instead, as `LinearUpper.upper_box` does
  (2026-10-24, Integration on `R`ⁿ (a4b)).
- `matrix_apply A x` has type `fvec n`, and a σ-algebra or measure on
  `fvec n` is not found for one on `Fin n -> R`: annotate the map,
  `(fun x : Fin n -> R => (matrix_apply A x : Fin n -> R))`
  (2026-10-24).
- In a section over `cart_cube`, hypotheses written out as
  `pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj
  cart_cube I) -> U` (and `El_pshpic`) give `cart_cube` universe
  instances of their own; `psh_pi_ty ... A B` at a `Γ : Functor
  (opposite cart_cube) hset_precategory` declared separately then never
  finishes elaborating (`Check` times out; `A` alone is fine). Declare
  `Γ`, `A`, `B` first and read the hypotheses' types off the Π-type by
  `ltac`, as `TypeTheory/KanPiApp` and `KanPiValue` do with `pi_at`
  (2026-10-29, Kan fibrations (d2b1)).
- In the same files, generic lemmas over a `Θ : Psh` (`elv_pfam`,
  `elv_cpsh_mor`) may fail to unify with `refine (lemma C ...)` at `B`
  over the comprehension; give the presheaf explicitly,
  `@elv_pfam _ U El Ext B ...`, `@elv_cpsh_mor _ U El Ext B (cube k)
  (cube j) ...`, and they apply (2026-10-29).
- Over the Cartesian cubes, a type `T : Ty (Restr Γ φ)` declared by a
  section `Context` makes every use of `psh_partial_ty ... φ T` slow:
  `Check` of a term mentioning it took 50 s, and one `Definition` 69 s,
  so a file of them hangs. The same statements with `{Γ} {φ} {T}` as
  binders of each declaration take 0.02 s. Declare `T` per declaration
  (`PresheafGlueFibre`, 2026-10-29). The cause was not found.
  The same held for maps `w1 : CpshMap (sub_l T) (sub_l Y)` over `y c,
  S ∨ S'` declared in one `Context` with `T`, `Y`: `join_at` took 56 s
  there and 4 s with `T Y w1 w2` as binders (2026-10-29,
  `TypeTheory/CpshMapJoin`).
  The sieves themselves count: with `{c} {S S'}` in a section
  `Context`, any type mentioning both `restr_l` and `restr_r` (such as
  `EquivStr (subw rl w) * EquivStr (subw rr w)`) took 7 s to elaborate,
  each one alone 0.01 s, and with `c S S'` as binders 0.02 s
  (`rocq compile -time`; 2026-10-29, `TypeTheory/EquivStrSides`).
- Where a sieve is bound as `S`, `cube (S n)` applies the sieve, not
  the successor; write `cube n.+1` (2026-10-29,
  `TypeTheory/EquivStrJoin`).
- `PresheafGlueFibre`'s declarations carry 36 universe variables. A
  composite path given whole by `exact (p @ ap _ q @ r^)` failed in
  `glue_mor_at` on universe instances of `cpsh_mor` and `gp_t`; the same
  path built by `refine (p @ _)`, `refine (ap _ q @ _)`, `exact r^`
  checks. Likewise `refine (_ @ (ap elv (psh_pi_restr_value ...))^)`
  failed to match the point `(L; g; x)`, while rewriting with
  `psh_pi_restr_value` before `apply elv_inj` works (`pi_map_restr`,
  2026-10-29).
- `ap elv q` for `q` a path in `El (cpsh_ob T _)` can elaborate `elv`
  at a `default_TruncType` universe of the type itself, not at the codes
  `U`, and then fails to compose with the other `elv` paths. Write
  `ap (elv (U := U) (El := El) (u := cpsh_ob T _)) q` (`GlueEquivFam`,
  2026-10-29).
- `elv_cpsh_mor C P Q f f' idpath ey` fails when `f` is a `restr_lift`
  or an arrow of a precomposed presheaf and `f'` a pair `(g0; e)`, though
  their first components are both `g0`: pass `_` for the arrow equation
  and close the goal with `1: reflexivity` after the `refine`
  (`GlueEquivFam`, `GlueEquivLift`, 2026-10-29).
- `GlueIcom`'s `ic_wg`, a `weak_glue` applied to `GlueEquivFam`'s
  `ge_t` and `ge_tube` at the end of a line, takes 31 s to elaborate
  (`rocq compile -time`); defining `ge_t` and `ge_tube` there first as
  constants of their own took 47 s and 54 s more. Keep such an
  application in one definition and refer to the constant afterwards
  (2026-10-29).

- Two presheaves declared in a section by `Context {Γ Δ : Psh}` (one
  command or two) took about 5 s to compare: `Check Γ = Δ` and `Check
  NatTrans Γ Δ` each took 4.8 s, and a file of six declarations using
  both did not build in 120 s. With `Γ Δ` binders of each declaration
  the same file built in under a second (2026-10-29,
  `TypeTheory/LineEnds`).
- A transport lemma stated by a local `assert` inside a proof fixes
  its universe instances there, and `refine (gen _ _ @ _)` then failed
  to unify with a goal mentioning `fib_univ_ty_subst`. State it as a
  top-level lemma and pass the path explicitly (2026-10-29,
  `TypeTheory/UnivCompTypeVal.pfam_transport_value`).
- 2026-10-31: two laws on a generated σ-algebra (such as
  `measurable_seq`) proved equal with `measure_unique_pi` cannot then be
  fed to `integral_agree`: the build fails with "universe inconsistency"
  on `is_measurable`, since `measure_unique_pi` reads the generated
  σ-algebra a universe above the one the change of variables asks for.
  Use `measure_unique_choice` under `HasTrChoice 0 nat`
  (`Probability/SampleExchange.law_permuted`).
- 2026-10-31: `cond_exp mu G sG sub` (Measure/CondExpL2) cannot take as
  `G` a generated σ-algebra shown inside `X`'s by `generated_least`
  (for instance `measurable_generated (block_event z m)` with
  `generated_least _ (measurable_block_event z mz m)`): the `Lp` space it
  works in is then at a lifted instance `@is_measurable X H1`, and
  `lp_class` of an `LpFun` on `X` does not typecheck against it
  ("Cannot enforce u = v"). Stating the lemmas for an abstract `G` in a
  section and instantiating later fails the same way once they have
  proofs: the proofs fix `G` at or below `X`'s universe. A further
  trap: one `Qed` of this kind inside a section leaves constraints on
  the section's universes, and a later lemma of the section then fails
  where the same term typechecks in a fresh section. For a statement
  about expectations on `X`, condition by hand on the sets of the
  generated σ-algebra, by independence
  (`Learning/SymmetrisationBlock.ec_ghost`, `SymmetrisationGhost.ec_adev`).
- 2026-11-05: the two forms of a dilation of the `[0, ∞]` Lebesgue
  integral carry different universe constraints. `∫ g(c x) dx =
  |c⁻¹| ∫ g`, by `lintegral_pushforward` along `x ↦ c x` applied to `g`,
  puts the σ-algebra universe of the left integral strictly below the
  right's; proving `QuotientDensity.section_quotient` with it made
  `Statistics/FDensity` fail at a use of `gamma_law_div`, with expected
  and given types printed identically (`Set Printing Universes` shows
  the levels). `IntegralDilate.lintegral_undilate`, `∫ g = |c| ∫ g(c x) dx`
  by the pushforward along `x ↦ c⁻¹ x` of `g(c ·)`, is the form the
  density files accept.
- 2026-11-05: a hypothesis `cK : IsCompact K` has one universe instance, so using
  it both for a lemma such as `compact_in_box` and at a cover indexed by a type that
  quantifies over `vec -> HProp` fails with a universe inconsistency. Index the cover
  by a small type instead: `compact_bound_local` covers by `R`, its open sets naming
  a centre and a radius rather than an open set (`Differential/HalfInterior`).

## Instance search

- 2026-11-05: a `#[local] Instance : IsTopology space := istopology_sub A` has `open_sub A` as its
  `Open`, not the global `open_boundary_space`, which is that by definition. Terms then mix the two
  and print alike. State the instance as `@IsTopology space (open_boundary_space Uc phi)`
  (`Differential/StokesManifold`).
- 2026-11-05: `Proof. unfold IsOrientationPreserving. exact _. Qed.` never returned, though the
  same proof of `ishprop_isorientedatlas` is instant; the difference is the two atlases in
  `read_jacobian`. The instance was unused and is gone. Do not state an `IsHProp` for
  `forall i j y, read_dom ... i j y -> 0 < det (read_jacobian ...)` by search.
- 2026-11-05: when a lemma over the reals is generalised to a type `Z`
  with `` `{IsSigmaAlgebra Z} `` (IndependentSelection's
  `measurable_select_term`), a caller over `R` that registers only
  `#[local] Existing Instance measurable_R` fails with "Could not find
  an instance for IsSigmaAlgebra R". Register `issigmaalgebra_R` beside
  it (`Learning/UCBEntry`, `ETCEntry`).
- 2026-11-05: in a file importing `Algebra/Module`, `fsum` over `R`
  finds its `IsCommutativeMonoid` through `R` as a module over itself
  (`lmodule_group`), while `FiniteSumRing.fsum_mult_l` states its sums
  through `ring_plus_group`; `rewrite fsum_mult_l` then finds no
  subterm, `ring_paths` calls the two sums different atoms, and a
  `refine` with both fails to unify. A local
  `#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) => exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.`
  before the definitions makes every sum use the ring's (`Tensor/Wedge`).
- 2026-11-05: for `a` with `IsMultilinear (M := fun _ => V) a`,
  `rewrite multilinear_plus` (or `multilinear_scalar`) finds no subterm
  `a (update _ _ (_ + _))`, because the goal's `+` on `V` is the
  section's instance and the lemma's is the family's at `i`. State it
  in full, `pose proof (@multilinear_plus R k (fun _ => V) _ _ R _ _ a _ v i y z)`,
  and rewrite with that (`Tensor/Wedge`).
- 2026-11-04: in `Statistics/CramerLower`, after `destruct (dec (i = j))`
  inside a proof of `IsMeasurableMap (fun y : R => y - b)` (or of a
  product of such factors), `exact _` timed out at 30 s. Name the
  pieces instead: `exact (measurable_real_plus (fun y : R => y) (fun _ : R => - b))`,
  `measurable_real_const 1`, and `measurable_real_mult f g` after
  `pose proof` of each factor's measurability.
- 2026-11-04: `exact (independent_group_map P Z hm hi c d _ mh)` fails
  with "Could not find an instance for HasTrChoice 0 nat" although the
  section's `HasTrChoice0` is in the context; `refine` the lemma with
  `_` and close that goal with `exact HasTrChoice0`
  (`Statistics/CochranIndependent`).
- 2026-11-04: in `refine (rank_sum_le _ (fun j u v => kronecker k (b j) i * …) _)`
  the `Zero` and `One` instances of `kronecker` stay unsolved evars, so
  `cring_paths` on the resulting goal fails with an error about
  unequal lists; `pose` the matrix first, with `kronecker (R := R)`
  (`LinearAlgebra/RankConj`).
- 2026-11-02: `IsMeasurableMap (fun x => of_real (g x))` on
  `Fin n -> R` fails with "Could not find an instance", even given
  `IsMeasurableMap g`, when `Measure/MeasurableExtended` (the σ-algebra
  of `ennreal` and `measurable_of_real`) is not imported; the message
  does not name the missing module (`Statistics/ProductDensity`).
- 2026-11-02: `exact _` for `IsMeasurableMap` of a real expression
  containing `/ e w` ran a file build out of memory: no instance covers
  the reciprocal, and the search does not fail. Build the map step by
  step with `measurable_real_plus`, `measurable_real_mult` and
  `Measure/MeasurableInverse.measurable_real_inv`
  (`Statistics/MLELocal.measurable_mle_factor`).
- 2026-11-02: a lemma whose statement has a weak limit
  `dprob (normal_density 0 1 Rlt_0_1)` and an instance argument
  `IsProbabilityMeasure Q0` (`weak_conv_of_close`,
  `weak_conv_mult_one`) runs past every timeout when
  `IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1))` is not in
  scope: the search for it never fails. Add
  `#[local] Existing Instance measurable_std_normal_density.`
  (`Probability/CentralLimitWeak`) to the section, as
  `Probability/LindebergLevy` and `Statistics/MLENormal` do.
- 2026-11-01: `fold_range_add` over a product of reals
  (`prod_range` unfolded to `fold_range mult 1`) fails with "Could not
  find an instance for `Monoid.IsMonoid mult 1`"; pass it by name,
  `fold_range_add (IsMonoid0 := R_mult_monoid) _ n d`
  (`Analysis/IteratedLogTerm.iter_log_term_le`). `Rinv_1` does not
  exist; `/ 1 = 1` is `DecField.decfield_inv_one`.
- 2026-11-01: `IsContinuous g` has no `IsHProp` instance by itself, so
  `Trunc_rec` cannot take a `merely` hypothesis to it, and
  `strip_truncations` reports only "Failed to progress". In a metric
  space, `rewrite (open_metric_at d U); exact _` proves
  `IsHProp (is_open U)`, and then `unfold IsContinuous; exact _` works
  (`DeepLearning/ExpSpan.exp_span_continuous`);
  `ContinuousMap.ishprop_iscontinuous` needs `IsTopology` instances.
- `Could not find an instance for "FiniteType.Finite (Fin n)"` at
  `open_metric sup_dist` means only that `Combinatorics/FiniteTypes` is
  not imported (2026-10-24, `Measure/VecGrid`).
- The projections `integrable_measurable` and `integrable_finite`
  applied as `integrable_finite _ _ I` can run past every timeout; give
  every parameter, `@integrable_finite _ _ _ _ _ _ I`. A placeholder left
  for a proof that cannot exist, as a bound `0` with `_` for its proof,
  does the same, and in a file build ran until the memory cap killed it
  (2026-10-24, `Measure/BoxContinuous`).
- 2026-10-24: `exact _` for `IsHSet` of a type that mentions membership
  in a section's family can find the section's class instance (here
  `setalg_hprop` of `IsSetAlgebra`), so the lemma silently takes that
  class as an argument. `About` shows it. To keep a lemma general, put
  it in a section without the class and assume only what it needs
  (`HahnKolmogorov`'s `Covers` takes `forall U, IsHProp (A U)`).
- `refine (measurable_real_mult _ _ (IsMeasurableMap0 := _) (IsMeasurableMap1 := _))`
  for a map on a nested product (`((R * (nat -> R)) * R)` in
  `DoobMartingale`) times out, in unification of the product with
  `fun x => f x * g x` or in the search for the factors' instances.
  Prove each factor's measurability first, with every instance given by
  name, and pass them with `(IsMeasurableMap0 := m1)
  (IsMeasurableMap1 := m2)` (2026-10-23).
- `const_approximation` at `Cut` under `Univalence` and `Funext` finds
  no `IsPreMetric Cut` (Numbers/ConstructiveReals' `ispremetric_cr` is
  not tried through `isconstructivereals_cut`); pass it explicitly,
  `@const_approximation Cut _ ispremetric_cr a`, as
  Numbers/CutsConstructiveReals' `const_cut` does (2026-10-23).
- A lemma over a group action (`PGroup`'s `pgroup_fixed_divides`),
  applied to an action of a subgroup (`subgroup_act Q act`) inside
  `refine`, leaves the subgroup's operations as unsolved goals
  `IsGroup ?op ?e ?inv`; name them, `(op := subgroup_mul Q) (e :=
  subgroup_one Q) (inv := subgroup_neg Q)`, in a `pose proof`, with a
  `Local Instance` for the action's `IsAction` (2026-10-22,
  `Algebra/SylowNormalising`).
- Section 7's `Hom` is a definitional class (`Hom A` is
  `A -> A -> Type`), so unification can solve a hidden `Hom` argument
  with any function of the right type: a defined `GpdHom f g := hom f g`
  was taken as the hom-type's own graph, and `@Hom_path (hom a b) _ _ f g`
  inside a class elaborated `hom a b` at the graph `fun _ _ => A`. In
  `Categories/Wild*`, 2-cells are the notation `$==` for `hom`, the type
  argument is left `_` (`@Hom_path _ _ _ f g`), and where a lemma's
  objects come from an opposite or induced structure they are given
  explicitly (`@cat_assoc_opp A _ _ _ _ _ d c b a h g f`). After
  writing such a class, `Set Printing All` on its declarations and look
  for a constant function as a `Hom` argument (2026-10-22).
- Over `wild_op A`, a term written `:=` that needs the opposite's
  instances (`Is2Graph`, `CatId`, `Is1Cat`, `HasEquivs` of `wild_op A`)
  often fails to find them, and once took over 120 s to elaborate (a
  `NatEquiv` statement into types with its functor instances left `_`).
  Pass them by name: `@opyoneda_isinj (wild_op A) _ (is2graph_op (A := A))
  (catid_op (A := A)) (catcomp_op (A := A)) (is1cat_op (A := A)) ...`,
  give `NatEquiv`'s `HasEquivs` and functor instances explicitly, and
  build such a definition with `snapply Build_NatEquiv` in a proof. In a
  0-groupoid `F a`, `p $@ q` may elaborate in the category instead:
  write `gpd_comp (A := F a) p q`; and where `isnat alpha f` is not
  found from a context hypothesis, pass it, `@isnat _ .. _ alpha alnat
  _ _ f` (`Categories/WildYoneda`, `WildAdjoint`, 2026-10-22).
- Over `wild_op A`, a term built from a lemma stated over any wild
  category, such as `cat_prod_corec (A := wild_op A) I f`, fails to find
  `Hom (wild_op A)` until the family is named: write
  `(x := x)` as well, and pass the objects of a lemma like
  `cat_binprod_fmap01_corec` explicitly rather than as `_`. A
  `Definition` whose type mentions both `wild_op (wild_op A)` and `A`
  is best left untyped (`Categories/WildCoproducts`). A definition
  standing for a hom-type, such as `elt P B := hom P B`, hides the
  hom-type from instance search in later statements; make it a
  notation (`Categories/WildEpiStable`). An `Example` about
  `cat_pb_pr1` over `Type`, with the `CatPullback` instance and
  `IsHSet` left to instance search, used over 2 GB and was killed;
  name the instance (`Categories/WildPullbacks`, 2026-10-22).
- In a class field, an equivalence used as a morphism, as in
  `cat_comp (wild_associator a b c) f`, leaves the composite's
  instances unsolved: write `cate_fun` out. `wild_op (wild_op A)` has
  `A`'s `Is1Cat` up to conversion but not its `HasEquivs`, since
  `hasequivs_op` takes inverses through `cate_fun`; a structure over
  the opposite of the opposite is moved back to `A` by rebuilding its
  natural equivalences with `Build_NatEquiv'` (`associator_op'` in
  `Categories/WildMonoidal`). Inside a proof of an instance over
  `wild_op A`, a lemma about `A` may need `A`'s instances named
  (`symmetricbraiding_op` in `Categories/WildBraiding`, 2026-10-22).
- A record of two equations at `prod A B`'s ring structure, built as
  `{| f := path_prod' (ring_mult_0_r 1) (ring_mult_0_l 1) ; ... |}`
  with `(1, 0)` and `(0, 1)` in the statement, did not finish
  elaborating (killed at 120 s); `constructor; apply path_prod; cbn`
  and then one `exact` per component checks at once
  (`Algebra/Idempotent`'s `isorthogonal_prod`, 2026-10-22). When a
  compile hangs, try this before suspecting looping instances.

- A `Plus Qpos` instance made `+` between two `Q` terms elaborate at
  `Qpos` inside a later argument whose type is `Q`; `Numbers/QPos`
  therefore gives `Qpos` no operation instances, and its sum is
  `qpos_plus` (2026-10-22).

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
- Coq-HoTT sets `Loose Hint Behavior "Strict"`: an instance, a
  `Global Instance` or a `::` field alike, is used only in a file that
  imports (not merely requires) the file declaring it. `Reals/Axioms`
  and `Numbers/RationalsOrderedField` export the ring, field and order
  instances of `R` and `Q` for this reason; another carrier's instances
  need their files imported (2026-10-21).
- Splitting a file moves its instances and `#[export] Hint`s out of
  the files that imported it: a grep for the moved names finds the files
  that cite them, but not those that only used an instance or hint
  through search. S7-8's move of `is1cat_is1cat_strong` from `WildCore`
  to `WildStrong` broke every file using the universe as a wild
  1-category, each reporting a missing `Hom Type`; build, and add the
  new file's import where the build names a missing instance
  (2026-10-22). Again for S2-11: `Rle_ishprop` moved to
  `Reals/Derived`, and files that only build an `HProp` from `x ≤ y`
  at `R` reported an unsolved `IsHProp (x ≤ y)` (2026-10-23).
- When one instance of a term is missing, search leaves all of its
  instance arguments unsolved and reports each, as "Could not find an
  instance for `Plus Int`" beside the missing `Le Int`; check the
  imports first (`Le Int` is `Numbers/IntOrder`'s) (2026-10-22).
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

- In a `PreCategory` built on a product with an opposite, such as
  `prod_precategory (opposite C) C`, `cat_comp (fst f) h` takes its
  `CatComp` from the type of `fst f`, the opposite's, and a term or a
  proof step over `C` fails to unify ("Unable to unify cat_compm C
  ..."); `@cat_comp C _ _` leaves the instance an unsolved goal. Give
  it as `@cat_comp C (cat_hom C) (cat_compm C) a b c f g`, as
  `Yoneda.yoneda_obj` does, and prove each law as a lemma over `C`
  alone, applied by `exact`, rather than by `assoc` steps in the
  product (2026-10-22, `Categories/Profunctor`).

- `cat_comp` is a Hierarchy operation over the class `CatComp`, not a
  field of `PreCategory`, so `cat_comp (C := hset_precategory) f g`
  fails with "Wrong argument name C". Name the precategory through the
  objects, `@cat_comp hset_precategory _ _ A B Z f g`, as
  `Category.hset_precategory_comp` does (2026-10-30,
  `Logic/RegularEpi`).

- In a naturality goal of a `Build_NatTrans` between presheaves on
  `cart_cube`, `intros m k g` gives `g : hom m k` in `opposite
  cart_cube`, and `assoc g f _` reads `g` as a map from `m` ("The term
  f ... is expected to have type hom k ?c"). Restate it first, `change
  (hom (A := cart_cube) k m) in g`, and the point `f` likewise (2026-10-29,
  `TypeTheory/UnivCompType`).

- A hypothesis whose type is `filter_image f F P` passed to
  `filter_meet _ _` (or `filter_imply`) makes unification take the image
  filter as the class's `F`, and the result then fails to match a goal
  about `F` itself with a long `Unable to unify`. Name the filter and
  both subsets: `@filter_meet _ F _ P Q a b` (2026-10-24,
  `Topology/PiTopology`, `pi_lim_iff`).

- `exact _` on `IsMeasurableMap (fun x => f x * pow (f x) n)`, with both
  factors' instances in context, runs until the timeout or the memory
  cap; so does `refine (_, _, _)` when one hole is an `IsMeasurableMap`.
  Name the instance, `measurable_real_mult f (fun x => pow (f x) n)`,
  and give a tuple of proofs as one term (2026-10-24,
  `Measure/LebesgueDecompositionFinite`).
- A section `Context (g : X -> R) `{!IsLp rho 2 g}`, with `rho` a local
  notation for `measure_plus mu nu`, is not found by instance search in
  the section's lemmas ("no type class instance found" with it in
  context), nor is a `pose proof` of `IsIntegrable rho (rind ⊤)`. Bind
  it by name and pass it as `(IsLp1 := lg)` or `(IsIntegrable0 := i)`
  (2026-10-24, `Measure/LebesgueDecompositionFinite`).
- `fun _ => 1` passed where the type of the body is still open (for
  example as the second argument of `fsum_ext` or `fprod_ext`) elaborates
  `1` as the identity path, and the error says a term of type `?a = ?a`
  was expected to be `R`. Write `(fun _ : X => (1 : R))` (2026-10-28,
  `Probability/PairHistory`, `MDP/HardChainBound`).
- 2026-10-31: `Hierarchy/Update`'s `update U k V` at a constant family
  has type `forall j, (fun _ => R) j`, and instance search does not see
  it as `nat -> R` (`Could not find an instance for "Measurable (forall
  j : nat, (fun _ : nat => R) j)"`). Cast the map's body,
  `(update (fst p) k (snd p) : nat -> R)`, as `Probability/DoobMartingale`
  does. `apply update_other` fails to unify for the same reason; give
  the family, `apply (update_other (fun _ => R))`.
- 2026-10-31: a Bool `Example` over a partial-setoid definition that
  takes `imp0` but not the hyperdoctrine `D` (such as `ps_char_rel`)
  does not compute when `imp0` is given as `fun _ => Heyting.himp`:
  the instances of `himp` are left for search, which finds others, and
  `idpath` fails. Give them as `const_hyperdoctrine_bool`'s type has
  them, `fun _ => @Heyting.himp Bool meet_bool join_bool top_bool
  bot_bool Heyting.isheytingalgebra_bool`, as
  `Logic/PartialSetoidCharacteristic` does.
- 2026-10-31: in a file over `Logic/PartialSetoid`, a definition that
  takes `imp0`, `ex0` or `all0` but not `D` (such as `ps_fun_law`)
  leaves them as unsolved existentials when named from another file:
  the build reports "Could not find an instance for ?imp0". Give them
  by name, `(imp0 := imp0) (ex0 := ex0) (all0 := all0)`, as
  `Logic/PartialSetoidExpPer` does. To fix the objects of `pbpr1` or
  `pbpr2`, ascribe a type, `(pr2 : hom (prod A B) B)`: their implicit
  arguments are not named `a` and `b`.
- 2026-10-31: `hd_times_pr1 _ _ _` and `hd_times_pr2 _ _ _` under `^` or
  `ap` inside a path between `pbpair` terms fail to unify: the build
  reports a type mismatch at `?BP ?b0 ?s`, because `hd_prod` and
  `pbprod_ob` are only convertible. Give all three arguments,
  `hd_times_pr1 (pbprod_binproduct tz PB) XY s`, as
  `Logic/PartialSetoidLamImage`'s `ps_lam_image_in` does.
- 2026-10-31: `ps_pair_at tz PB D _ _ u v` with the two factors left as
  holes fails: `u : hom A (prod (ob X) (ob Z))` does not unify with
  `hom ?A (ob ?W)`, since `ob (prod_partial_setoid ..)` reduces to the
  product only once `?W` is known. Name the factors, as
  `Logic/PartialSetoidExpComm`'s local notations `M1` and `M2` do.
  Outside `Logic/PartialSetoidProduct`, `@cat_comp PSC` finds no
  `CatComp` instance; compose classes with `ps_hom_comp tz PB D`.
- `rewrite (expectation_scal P c f)` ran until the 30 s timeout when
  the only hypothesis was `IsIntegrable (pmeasure P) f'`, with `f'` equal
  to `f` up to unfolding a local `pose`: the search for `f`'s
  `IsMeasurableMap` instance unfolds without end. Assert the instance
  first (`assert (IsMeasurableMap f) by (unfold G; exact _)`)
  (`Learning/PACBayesLinear`, 2026-11-01).
- 2026-11-01: `rewrite inner_norm_zero` (or `inner_norm_scalar`) on a
  goal about `inner_norm (V := fvec d) dot` leaves `IsInnerProduct vec dot`
  as a second goal even with `isinnerproduct_dot` a local instance, and
  the next tactic fails with "2 goals are focused". Name the inner
  product: `rewrite (inner_norm_zero dot)` (`DeepLearning/StageH`).
- 2026-11-04: with `` `{forall th, IsIntegrable mu (p th)} `` in the
  section context, `exact _` for `IsMeasurableMap (fun x => Rmax (ln c)
  (ln (p th x) - ln (p th0 x)))` timed out, then exhausted the 4 GB
  memory of coq-lsp; a compile with `@measurable_real_max _ _ X _ _ ...`
  was killed as well. Give every implicit argument by name (the section
  variables `H H0 X H1 IsSigmaAlgebra0`) to `measurable_real_max`,
  `_plus`, `_opp` and `_const`, and `change` the result to the goal's
  form (`Statistics/LikelihoodRatio.lik_ratio_cv`).
- 2026-11-05: `chart_open_image (IsChart := atlas_chart j) _ cl`, with
  `cl : closed K`, failed with "Cannot infer the implicit parameter
  IsSmoothAtlas of atlas_chart": the `_` for the open set is solved
  only by unfolding `closed`, after instance search has run. Give the
  set, `(complement K)`, and it resolves
  (`Differential/ChartBump.chart_bump_smooth`).
- 2026-11-05: a `Local Notation` that is a `fun`, as `Int` in
  `Differential/HalfPartitionIntegral`, gives lemmas whose result is a beta-redex;
  `pose proof` keeps it, instance search does not see through it, and
  `integral_plus` then leaves its `IsIntegrable` arguments as goals, reported only as
  "Expected a single focused goal". `cbn beta in ia, ib` fixes it.

## Wild categories

- `$==` is notation for `hom` at any level, so a cast
  `(t : cat_comp f g $== h)` elaborates as a 1-cell hom and fails.
  Name a 2-cell type as `@hom (@hom A _ a b) (is2graph_hom a b) f g`
  (2026-10-22, `Categories/WildBinCoproductsMonoidal`).
- Finding where a law applies in a long composite by `refine` with
  holes at each position, inside `first`, timed out: a failed attempt
  unfolds `cate_fun` of the twist associator, and without
  `solve_constraints` a postponed constraint escapes `first`. Match the
  composite syntactically in Ltac and build the 2-cell with the law's
  arguments given, as `WildBinProductsMonoidal`'s `redex` does
  (2026-10-22).
- A 2-cell of `wild_op A` cast inline to `A`'s type, `pose (p := (t :
  T))`, hung the compile; `pose (p := t)`, then a second `pose` casting
  the let-bound `p`, checks at once. Likewise an equivalence of the
  opposite named at `A`'s `CatEquiv` (2026-10-22).
- An `Example` at `Type` whose statement needs `HasEquivs Type` fails
  with undefined evars, or a universe error at `idpath`, when the file
  does not import `WildUniverse`, where those instances live
  (2026-10-22).
- A field projection given one explicit argument too many, as
  `cmo_comm F I` where `unit` is implicit, hung the compile instead of
  failing; under `Timeout`, `Check` reports the illegal application.
  Check a law's explicit arguments with `About` before using it in a
  term (2026-10-22, `Categories/WildMonoidEnriched`).
- A law of `IsMonoidalFunctor` used with its functor left to
  unification, as `fmap_tensor_assoc x x x`, fails on `p` against
  `tensorA (fst p) (snd p)`; pass the functor, `(F := G)`, and run
  `cbn [fst snd]` after `fmap_tensor_nat_l` and `_r`, which leave
  `fst (x, x)` in the goal (2026-10-22).
- `DHom` of `Categories/WildDisplayed` is a definitional class, so
  `DHom p f' g'` over a 2-cell, or `DId x.2` in a pair, can solve its
  family from the wrong argument and fail far from the cause. Name the
  family, `DHom (D := fun k : hom a b => DHom k a' b') p f' g'`, build
  pairs of the total category with `exist` and their family, and build
  a composite of displayed 2-cells from its last factor back, as the
  `dref` tactic of `WildDisplayedEquiv` does, so the hom-category
  instances are found against a known base 2-cell (2026-10-22).
- The kernel's `pointed_reduce` and `pelim` do not see a pointed map
  typed `X $-> Y` or a pointed homotopy typed `f $== g` in `pType`
  (`Categories/WildPType`'s `hom_ptype` and `hom_pforall` are instances
  they do not unfold), so they leave the base-point paths in place and
  an upstream proof fails several steps later. State such maps as
  `X ->* Y`, homotopies as `f ==* g` and composites with `o*`, the same
  types, as `SyntheticHomotopy/SmashFunctor` does (2026-10-23).

## rocq-mcp

- 2026-11-05: `rocq_start`'s preamble reports success even when an import line
  names a module not in that directory, and the imports after it are simply
  absent. The first sign is a later "reference `fvec` was not found"; `Locate`
  then answers with a qualified "shorter name". Check the directory of each
  module named in the preamble.
- 2026-11-02: `rocq_start` by theorem name fails with "The reference
  th0 was not found" for a lemma in a `Section` whose statement uses
  `Context` variables, and by position it returned no goals there;
  develop such a proof from a preamble with the variables as explicit
  arguments, or by capped compiles of a scratch copy.
- 2026-11-01: a `Definition` placed in `rocq_start`'s preamble, after
  the imports and a `Section`/`Context`, was not in the returned state:
  the next `rocq_check` reported it unbound. Put only imports, scopes,
  `Section` and `Context` in the preamble and run definitions with
  `rocq_check`.
- 2026-11-01: after editing `DeepLearning/Triangle` and building only
  `Triangle.vo`, a preamble `rocq_start` importing
  `DeepLearning/DepthSeparation`, which depends on it, reported
  success, yet every name of the preamble's last `Require` line was
  unbound. Running that line with `rocq_check` showed the error the
  preamble had swallowed: "Compiled library ... makes inconsistent
  assumptions over library ...". Build every module the preamble
  imports with `dune build` (not only the edited one) before starting
  the state.
- 2026-11-01: after `dune build` made the first module of a new
  directory (`theories/DeepLearning/`), `rocq_start` with a preamble
  importing it reported success, but the module's names were unbound
  (`Locate` found nothing): the running server did not see the new
  directory. `rocq_start` with `force_restart` loaded it.
- 2026-10-31: an `Example ... := idpath` on `cipher 16 _ 2 * cipher 16
  _ 2` (numbers near `16⁸` in unary `nat`) made `rocq_start` on the
  file exhaust the server's 4 GB, before the theorem asked for; `dune
  build` had not reached it. Keep cipher Examples to base `4` and two
  places, as `Combinatorics/CipherNat` does.
- 2026-10-30: `rocq_query` with `About` on a declaration of
  `Logic/RegularBlock` printed several hundred universe names per
  declaration (8 000 characters for four). Ask `Check` for the type, or
  `About` on one name at a time.
- 2026-10-31: `rocq_query` with several commands stops at the first
  that fails (an unknown name, say) and returns only that error, not
  the answers to the commands before it. Query names you are unsure of
  in a call of their own.
- `rocq_start` by file and theorem on `Logic/KernelPair`, while a proof
  further down overflowed the stack in the build, timed out twice (30 s,
  then 180 s); a preamble start with the file's imports and section
  context answered at once (2026-10-30).
- The assumption audit in `make verify` loads every module in one
  `rocq repl`, which peaked near 5.6 GB at 2269 theorems. Under a 6 GB
  session cap it was killed by the OOM killer twice ("Command got signal
  KILL" on `audit/dune`) while the server's `pet` held 256 MB; with that
  `pet` stopped by its PID it passed (2026-10-30). Stop this session's
  `pet` before `make verify` when memory is capped. At 2276 theorems the
  one repl was killed even with `pet` stopped (5.9 GB peak), so the
  audit is now twelve files loaded in turn, each by its own repl, in one
  action of `audit/dune` (about 2.2 GB peak, 2026-10-30). If a part
  grows past the cap, raise `SHARDS` in `scripts/check_assumptions.py`
  and name the new files in `audit/dune`.
- A change to a low file such as `Reals/Archimedean` rebuilds most of
  the library at `-j8`; under the session cap one such build was killed
  ("Command got signal KILL" on `theories/dune`) after 163 s, and the
  second run of `scripts/verify.py` finished from what dune had kept
  (2026-10-30). Run it once more before looking for a hang. Later the
  same day a change to `Reals/MinMax` was killed twice in a row while
  this session's `pet` held 600 MB; with that `pet` stopped by its PID,
  the third run passed.
  A change to `Hierarchy/Lattice` timed out `scripts/verify.py` twice
  (status 124 at 570 s, with no compile error in the log): the rebuild
  was only slow. A direct `timeout 540 opam exec --switch=. -- dune
  build -j8` then finished it, and `verify.py` passed in 12 s. Before
  calling a second timeout a hang, run that build once (2026-10-31). A change to
  `Categories/BinProduct` and `Exponential` did the same, and the
  direct build finished in under 400 s (2026-11-01).

- After a change to `.v` files, `_build/default/audit/Assumptions.out`
  can keep an mtime older than the change though the audit re-ran: dune's
  shared cache stores outputs by content, so an output identical to an
  earlier one is a hard link to that file. Ask `dune build -j1
  audit/Assumptions.out` instead of reading the mtime; one part loads in
  about 2 s, so a `make verify` of about 10 s after a full build has run
  the audit (2026-10-30).

- `rocq_step_multi` prints, for every candidate that succeeds, all its
  goals with the whole context; in `KanPiValue` four successes printed
  25 000 tokens. With many goals or a long context, try candidates one
  at a time with `rocq_check`, wrapping each as `first [ tac | fail 0
  "tag" ]` so a failure prints a short message (2026-10-29).
- `rocq_start` refuses a file or workspace outside the repository, so a
  truncated copy to step through cannot sit in `/tmp`. Put it in
  `_scratch/` at the root, which dune skips as it skips every directory
  starting with `_`, and delete the directory before committing. Each
  successful `rocq_check` also prints every command since the state's
  `rocq_start`; after a dozen definitions in one chain, write them to
  the copy and start again from its end (2026-10-29).
- The `rocq-search` skill's `About name` answers "not a defined
  object" for a short name it has not loaded (`About cauchy_schwarz`),
  while `Search "cauchy_schwarz"` finds it; give `About` the qualified
  name, or ask `rocq_query` with `file` set to a file that imports the
  module (2026-10-23).
- A state returned as `last_valid_state_id` after a failed
  `rocq_check` may sit inside a `{` the body opened; branching from it
  proves inside that focus. Restart from the state before the body
  (2026-10-21).
- The proof server's memory runs on the tensor files and its missing
  goals in `Measure/Integral` are investigated on the runner side
  (owner decision, 2026-10-21).
- A `rocq_start` in preamble mode caches its imports by the preamble's
  text, not by the `.vo` files: after a lemma was added to
  `Analysis/ImproperPower` and the file rebuilt, a new preamble state
  with the same imports did not see it ("The reference
  improper_left_Rpower_to was not found"). Start the new state with
  `force_restart`, or from a file (2026-10-23).
- `rocq_start` on a file checks the whole file, so a slow or broken
  proof below the target makes it time out. Copy the file's text up to
  the target into a scratch file inside the repository (the server
  refuses paths outside the workspace), start there, and delete the
  copy before committing (2026-10-23).
- A file-and-position `rocq_start`, even with `force_restart`, did not
  see an import just added to the file's header: `Locate ElementOrder`
  in the state found nothing, and `NumberTheory/LegendreEuler` then
  built with the new import under dune. To test a step that needs a new
  import, edit the file and build it with dune (2026-10-23).
- The server's `pet` process counts against the session's memory cap:
  after a few `rocq_start`s on `MDP` files it held 2 GB of a 6 GiB cap,
  and `make verify`'s assumption audit (`audit/Assumptions.out`, one
  `rocq repl` loading every module) was killed with "Command got signal
  KILL", also under `dune build -j2`. Stopping that `pet` by its PID
  (the server starts a new one on the next call) let `make verify` pass.
  Stop it before `make verify` in a capped session (2026-10-24). Seen
  again in the full build after an edit to `Analysis/Derivatives`, which
  rebuilds most of the library; rerunning `make verify` passed
  (2026-10-28).
- `About` on an `MDP` declaration, through `rocq_query` or the
  `rocq-search` skill, prints its universe list first, hundreds of
  `u…` names (25 000 characters for `pairs_pos`), and the skill's
  40-line cut leaves only that list. To learn a section lemma's explicit
  arguments, read its `Context` and the variables its statement and
  proof use (a section drops the unused ones), or build a call with
  dune and read the error (2026-10-24).
- A module's declarations are found by `About` in the `rocq-search`
  skill only by a qualified name (`About GlueEquivSieve.ge_b`): the skill
  requires modules without importing them, and a bare name answers "not
  a defined object". To read a section lemma's arguments in full,
  compile a scratch file of `About` commands in a temporary directory
  (2026-10-29).
- A `Drel` assembled with `drel_and` from transparent (`Defined`)
  parts, checked against a statement that names a `Definition` of the
  relation (`ba_sys`), took more than 4 GB, in coq-lsp and in `rocq
  compile`; the same parts ending in `Qed`, an explicit unfolded
  statement and `drel_equiv` with an `idmap` iff took 2 GB. Files over
  `DioMeet` and `DioCipher` already take about 2 GB, so a `rocq compile`
  under a 2 GB cap is killed for any of them (2026-10-31,
  `Logic/DioBoundedAll`).
- 2026-11-05: do not put `timeout` around `scripts/verify.py`, which bounds
  `make verify` itself. An outer `timeout 280` killed the script and left
  its `dune build -j8` running, and the next run stopped at "Another Dune
  instance is currently running". Stop that dune by its PID, then run the
  script alone with the Bash tool's timeout at 10 minutes.

## Other tactics

- 2026-11-05: `change (U x) in h` with `U : X -> HProp` fails with `Not a type`
  (the conversion target is a coerced `HProp`), while `change (U x)` on the goal
  works. Use `transport (fun u => U u) e h` or `Trunc_rec`, as
  `Differential/BoundaryAtlas` does.
- 2026-11-05: `strip_truncations` strips every truncated hypothesis, not only the one meant,
  including class instances such as `IsSecondCountable` and a hypothesis used later
  (`IsCompactlySupported`). The next lemma needing it fails with "depends on the variable ...
  which is not declared in the context" or a type mismatch. Use
  `refine (Trunc_rec _ h). intros [...]` there.
- 2026-11-05: `cbn` on a `multilinear_plus` instance for a form at
  `update (fprepend a u) (fskip k fin_zero i) x` unfolds the
  `DecidablePaths (Fin k.+1)` instance inside `update` into a `fix`, so
  the result no longer rewrites the goal, and `ring_paths` then takes
  the two copies for different atoms. Apply `multilinear_plus` to the
  composite map's instance (`multilinear_fprepend_fixed b a`) at `u`,
  and reduce only with `cbn beta` (`Differential/HomotopyOpForm`).
- 2026-11-05: after `unfold rpartial`, `apply derivable_pt_lim_scal`
  (or `apply derivable_pt_lim_fsum`) unfolds `derivable_pt_lim` on both
  sides and fails to unify the two `Trunc (-1)` bodies. State the
  function: `refine (derivable_pt_lim_scal _ _ 0 _ _)`,
  `refine (derivable_pt_lim_sum_fin n (fun j t => _) _ 0 _)`
  (`Differential/ExtDeriv`).
- 2026-11-05: to pass an instance argument by name, use the binder
  name Rocq generates for a `!Class` binder, `IsMultilinear0` and
  `IsMultilinear1` (or `IsAlternating0`), not `H1`; the error lists the
  possible names (`Tensor/WedgeLinear`).
- 2026-11-01: `S m + 1` (HoTT's `nat_add`) is not convertible to
  `S (S m)` for a variable `m`, since `nat_add` recurses on its first
  argument; and `change (sum_range f (S (S m))) with (...)` on a goal
  holding `sum_range f (S m + 1)` ran without error and left the goal
  as it was. Rewrite `nat_add_comm (S m) 1` (`1 + S m` reduces), then
  unfold the sum with an `assert (sp : ... = ...) by reflexivity` and
  `rewrite sp` (`DeepLearning/StagePlusSeries`).
- 2026-11-01: `cbn` on a goal or hypothesis with `n + m` over `nat`
  (HoTT's `nat_add`) unfolds it to `nat_iter n S m`, which
  `nat_add_succ_r` and the `leq` lemmas no longer match ("Found no
  subterm matching"). Leave `cbn` out and `change` the goal to the
  written sum.
- 2026-11-01: `rewrite exp_Ropp` (any lemma with one argument
  pattern `exp (- ?x)`) rewrites the first match, which may be a term
  other than the one meant, and a later `exp_ln` then finds nothing;
  give the argument, `exp_Ropp (ln t)`. `rewrite (e : (2 : R) = 1 + 1)`
  fails with "subgoal identical to the original goal": `2` is
  `1 + 1` already, so `exact (exp_ineq1_le 1)` proves `2 ≤ exp 1`.
- 2026-11-01: `cbn` on `ffnet_eval relu N v` for a concrete network
  `N` leaves the vector sums of `affine` (`matrix_apply W x + b` on
  `fvec`) unreduced, and `ring_paths` then fails with "not a valid ring
  equation". `change` the goal to the written real sum
  (`0 + 1 * x + 0 = x`), which holds by conversion
  (`DeepLearning/Triangle`'s `tri_net_eval`).
- 2026-11-01: `apply expectation_mono` (or any lemma ending in `≤` on
  `R`) against a goal `expectation P f ≤ expectation P g` fails with a
  page-long universe dump: `apply` unfolds `≤` to its `<`-or-`=`
  definition and tries to unify the disjunction. Use
  `refine (expectation_mono P _ _ _)`. Likewise `rewrite <- exp_0` to
  turn a `1` into `exp 0` rewrites every `1`, including the ones inside
  the numeral `2`; assert `exp t < exp 0` and `rewrite exp_0 in` it
  (`Probability/ExpSquareTail`).
- 2026-11-01: a section variable named `S` (a support set, say) shadows
  the successor inside the section, so `w (S t)` applies the set to `t`
  and fails with "The term t has type nat while it is expected to have
  type Fin N". Name such a variable otherwise (`supp` in
  `DeepLearning/TailResidual`).
- 2026-10-31: under `-noinit`, `destruct (f x) eqn:e` is a syntax error
  and `rewrite <- p at 1` fails with "Setoid library not loaded". Use
  HoTT's `recall (f x) as c eqn:e. rewrite e. destruct c`, and
  `transport (fun w => ...) p` for one occurrence
  (`Logic/CantorArith`).
- 2026-10-31: `subst` of a term of `Logic/Syntax` over a constant
  (`tzero`) is not convertible to the constant: the `Fin 0` argument
  function is rebuilt, and nothing reduces `Empty_rec`. An `idpath`
  `Example` about an instantiated formula keeps constants out, or a
  `refine` leaves the substituted term to unification
  (`Logic/ArithNnf`, `Logic/PAOmega`).
- 2026-10-31: `destruct p` for a path `p : k = 0` from a variable to a
  closed term generalizes the right end, so every `0` in the goal
  becomes `k`, not the reverse. Destruct `p^ : 0 = k` to put `0` for
  `k`. The same holds for `destruct ex` with `ex : x = 1`; use `rewrite`
  there.
- 2026-10-31: `rewrite (_ : P) by tac` fails with "Cannot infer this
  placeholder"; write `assert (E : P) by tac; rewrite E; clear E`
  (`Logic/PellSolutions`). And `nat_norm` reads a `set` variable as an
  atom, so `unfold` it before an identity that needs its body.
- 2026-10-31: the partial-setoid files name the terminal object `z`
  (`{z : C} (tz : IsTerminal z)`), so a lemma in such a section with a
  term argument `z`, say of a partial setoid `Z`, fails with "z is
  already used". Rename the terminal object in that file, `{z0 : C}`,
  as `Logic/PartialSetoidLam` and `PartialSetoidLamImage` do.

- 2026-10-31: partial setoids built on one object of the base, such as
  `Logic/PartialSetoidFormula`'s `ps_restrict X δ`, share `ps_ob`, so
  in `Build_PsMorphism tz PB _ _ ρ h` unification fills the two
  holes from the type of `ρ`, with the wrong partial setoids, and the
  law `h` then fails to typecheck. Write the domain and codomain out,
  and name `(X := …)` when a lemma's implicit partial setoids are
  determined only through `ps_ob`.
- A section variable that a declaration's statement and proof never
  use is not one of its arguments once the section closes:
  `Logic/PartialSetoidFormula`'s `ps_restrict_at` takes no `hδ`, and
  `Logic/PartialSetoidPoint`'s `ps_point_rel` no `D`, though both sit
  in sections that declare them. A call that passes one fails with a
  type mismatch at the next argument; read the arguments with `About`
  before writing the call (2026-10-31).
- The fibres' order `≤` of `Logic/Hyperdoctrine` is not assumed
  propositional, so an entailment read off an equation of partial
  setoid morphisms comes `merely` (`ps_class_path_le`,
  `Logic/PartialSetoidPoint`'s `ps_mono_eq`). To use one inside a law
  that must hold outright, as `Logic/PartialSetoidMonoFormula`'s
  converse does, assume `forall c (x y : P c), IsHProp (x ≤ y)` and
  eliminate with `Trunc_rec (IsTrunc0 := hle _ _ _) idmap`
  (2026-10-31).
- `Colimits.Quotient` is not effective for free: from
  `class_of R a = class_of R b`, Coq-HoTT's `related_quotient_paths`
  gives `R a b` only under `Univalence`, for a mere, symmetric,
  transitive, reflexive `R`. The partial setoid hom-sets
  (`Logic/PartialSetoidCategory`'s `ps_hom`) quotient by inclusion,
  which is not a mere relation; `Logic/PartialSetoidEqualizer`'s
  `ps_class_path_le` gives `merely` the inclusion, through a
  recursion into `HProp` (instance `isset_HProp`, from
  `Universes.TruncType`), with `Univalence` a section hypothesis
  (2026-10-31).
- In a `refine (p @ _ @ q)` chain, the terminal-uniqueness path
  `@path_contr _ (tz _) _ _` with both endpoints left as holes made
  `dune build` fail with "Stack overflow" at a later `assoc' _ _ _`,
  and every rocq-mcp start on the file timed out. Give one endpoint
  (`@path_contr _ (tz _) _ (cat_comp pr2 (bang b))`), as
  `Logic/PowerObject`'s `cp_name_unname` does; to step through such a
  proof, replace it by `admit` first so the file checks (2026-10-30).
- `intros [v [q _]]` on a pair inside a sigma whose second component
  the goal mentions fails with "This variable is used in conclusion":
  `_` clears the variable. Name it (`[v [q q2]]`), as
  `Logic/SubobjectClassifier` does (2026-10-30).
- A term of a record whose parameters are a category and a family
  over it, such as `GenericPredicate` over `hset_precategory`, did not
  elaborate as `{| gp_code Γ φ := φ ; ... |}` or as
  `@Build_GenericPredicate _ _ _ _ _ _ ...` against its stated type:
  the field `fun Γ φ => φ` was typed before the parameters were known
  ("`hom Γ ?S`" against "`?X -> ?H`"). Build it in proof mode with
  `snapply Build_GenericPredicate` and one `exact` per field, as
  `Logic/SetTripos` does (2026-10-30).
- Over a mediating morphism defined as `pb_lift P _ _ e` with `e` a
  local lemma, a term `pb_lift_pr1 P _ _ _` left the build with "Stack
  overflow" while unifying the equation's hole. Name the equation,
  `pb_lift_pr1 P _ _ e`, as `Logic/KernelPair` does (2026-10-30).
- To transport along a path `F x = x` built by recursion on `x` (such as
  `pty_term : pty_interp A = A`), do not `generalize (F x)` and
  destruct: after `cbn`, `F x` sits unfolded as a `fix` in implicit
  arguments that `generalize` misses, and the result is ill-typed.
  State each transport lemma over a generic path `e : X = A`, prove it
  by `destruct e`, and apply it at the recursive path, with `cbn [f]`
  restricted to the functions to unfold (2026-10-30,
  `Logic/ProductComplete`).
- A bare `cbn` on a decoder applied to a built code, such as
  `tdec (S d) (S (nat_double c))`, also unfolds `nat_split` and
  `nat_double` of the symbolic code into nested matches, so a following
  `rewrite (snd (nat_split_double _))` finds no subterm. Restrict it,
  `cbn [tdec]`, or prove the unfolding once as an equation
  (`FormEnum.fdec_node`); a depth `S e + d` needs `change` to
  `S (e + d)` first (2026-10-30, `Logic/FormEnum`).
- In a file that opens `nat_scope`, `{d : nat & A * B}` parses `*` as
  multiplication ("has type Type while it is expected to have type
  nat"); write `(A * B)%type` (2026-10-30, `Logic/FormEnum`).
- Over a universe `El : U -> HSet`, a goal's `El u` is the coercion
  `trunctype_type (El u)`, so an Ltac pattern `transport (fun t => El
  (@?F t)) ?p ?w` does not match it, and `transport_compose` with `F`
  left to unification fails as well. Transport witnesses along `El`
  itself, `transport El (ap F p) w`, from the definition on; then
  chains of them close by `transport_pp El` and irrelevance of paths
  in `U` (2026-10-29, `TypeTheory/Reducibility`).
- `induction l` on a `Hierarchy/List` list fails when the goal is a
  `nat` inequality `_ <= _`: it warns "Cannot remove l" and leaves `l`
  in both cases, with an induction hypothesis about `l` itself.
  `simple_list_induction l h t IH` from `Hierarchy/List` works
  (2026-10-30, `Complexity/Amortised`), and so does
  `induction l as [| h t IH] using list_rect` (2026-10-30,
  `Complexity/ScottEncoding`).
- `destruct e` on a path `e : x = t` whose free variable `x` is on the
  left and whose right side `t` is not a variable does not substitute
  `x`: the goal keeps `x` and the step after fails with an unrelated
  unification error. State such hypotheses of a lemma as `t = x`, with
  the variable on the right, and pass `p^` at the call site (2026-10-29,
  `TypeTheory/ReducibilityPi`'s `path_clsig`).
- A mutual inductive declared in a section over `Context {u : Bool}`
  takes `u` implicitly on its families as well as its constructors, so
  `CtxEqU false Γ Γ'` fails with "false has type Bool while it is
  expected to have type RCtx". `Arguments CtxEqU u _ _.` only asserts
  the names (warning `arguments-assert`); `Arguments CtxEqU u _ _ :
  clear implicits.` makes `u` explicit on the family and leaves the
  constructors' `u` implicit. A function passed as `@ce_sym` then needs
  `@ce_sym false` (2026-10-28, `TypeTheory/CwFCalculus`).
- Adding `Context {u : Bool}` to a section whose lemmas already bind a
  term named `u` makes each such `Lemma` fail with "u is already used",
  though a `Definition` with the same binder is accepted and shadows the
  flag. Rename the term binders first (`v`, `v'`), including `{u : T &
  ...}` in a statement and `intros ... u` in a proof. A section over
  `{u : Bool} `{Univalence}` also adds an argument to every `@name _ X`
  in it, which becomes `@name _ _ X` (2026-10-28,
  `TypeTheory/CwFTermCategory` to `CwFTermProj`).
- `destruct (lemma h h')` on a path `x = y` substitutes nothing useful
  when an end is a projection such as `(Za; x).1`, the type of a
  hypothesis obtained from an intro pattern, and later terms fail to
  unify `Za` with `B`. Give the ends, `pose proof (pdef_unique (x :=
  Za) (y := B) h h') as e; destruct e`, so both are variables
  (2026-10-28, `TypeTheory/CwFSoundUnitId`).
- In `pdef_pbind h (pdef_pbind h' (pdef_pret _))` over a `pbind`
  whose continuation is an evar, the `_` of `pdef_pret` was solved by
  the last value in scope (a type `B`), not by the value the
  continuation returns, and the term failed with "cannot unify ... and
  SCtx M". Give `pdef_pret` its value, and give a helper the raw syntax
  it is about explicitly (`pdef_ty_sub A γ`), since a value of `pret`
  does not determine it (2026-10-28, `TypeTheory/CwFSound`).
- The same happens when the bound partial value is a variable `V` at
  `pret U`: `pdef_pbind (pdef_pret U) (pdef_pret _)` for
  `int_ty_u ... (pret U) rt_univ t` solved `_` as `U` and gave
  `PDef (pbind (pret U) pret) U`. When every domain is `Unit` or a
  guard, the domain witness and `idpath` are shorter:
  `((tt; tt); idpath)` (2026-10-28, `TypeTheory/CwFInterp`).
- In a `match` on a derivation of `CwFCalculus`, a constructor pattern
  needs an `_` for each implicit argument (`ce_trans _ _ _ d1 d2`):
  `ce_trans d1 d2` fails with "expected to be applied to 5 arguments".
  The recursive calls of a `Fixpoint` with `{...}` binders may omit
  them, but outside the body pass the functions as `@sound_ctx`
  (2026-10-28, `TypeTheory/CwFSoundness`).
- With `x : Tm (sobj t; Z)` and `ha : PDef _ (Z; x)` in context,
  `destruct (pdef_unique (pdef_ty_univ t) hZ)`, a path `UTy t = Z`,
  rewrote `hZ` but left `x` at `Z`; `destruct (pdef_unique hZ
  (pdef_ty_univ t))`, the path `Z = UTy t`, replaced `Z` everywhere.
  When one direction fails, try the other before giving the ends
  (2026-10-28, `TypeTheory/CwFSoundUniv`).
- A goal `{z : TmOf M t & PDef _ z.1 * (PDef _ z * PDef _ z)}` built
  as `(_; (h1, (h2, h3)))` failed with "cannot satisfy constraint"
  when `h2` and `h3` gave the value up to unfolding a definition
  (`univ_subst_ext`); writing the value as the first component
  worked (2026-10-28, `TypeTheory/CwFSoundCodes`).
- `ap _ p` and `(transport_pp _ _ _ _)^` over a family of terms
  `fun B' => Tm (sobj t; B')` failed to infer the family, `ap _`
  choosing a tuple and `transport_pp` choosing `trunctype_type`; give
  both the family (2026-10-28, `TypeTheory/CwFSoundSigma`).
- Passing a hypothesis `hω : ~ E δ ω`, with `E` a definition that
  unfolds to a lemma's event at its parameters, straight to that lemma
  in `pose proof (lemma ... ω hω ...)` did not finish within 45
  seconds, though every explicit argument was given. First
  `assert (hω' : ~ <the lemma's event> ω) by exact hω` (0.1 seconds),
  then pass `hω'` (2026-10-24, `MDP/RuleSampleBudget`'s
  `greedy_iterate_level`).
- `repeat apply Rmult_le_pos` on `0 ≤ x * g` with `g` a `set` variable
  unfolds `g` and splits it as well; give the product's proof term
  (2026-10-24).

- In a file that imports Stdlib's `Setoid`, the term `transitivity a b`
  for two `≤` facts in `[0, ∞]` elaborates against Stdlib's relation
  classes and fails with "Unable to satisfy the following constraints"
  over the unfolded `match` of `≤`. Write `Overture.transitivity a b`
  (2026-10-24, `Measure/SigmaFiniteWeight`).
- 2026-11-02: `Overture.transitivity` on two `≤` facts in `[0, ∞]`
  fails with "Could not find an instance for Overture.Transitive le"
  unless the file imports `Hierarchy/Orders`, which turns
  `ispartialorder_ennreal` into the instance. In a file that also
  imports Stdlib's `Setoid` (`Measure/MeasureSum`'s first draft),
  `apply (antisymmetry (≤))` fails with "Unable to unify Type with
  Prop": Stdlib's `antisymmetry` shadows HoTT's. Drop the Stdlib
  import when nothing needs it (`linarith` does not).
- `exfalso` turns the goal into `Logic.False`, which a term of type
  `Empty` does not prove ("has type Empty while it is expected to have
  type Logic.False"). Use `apply Empty_rec` instead, or end with
  `elim (... : Empty)` (2026-10-23, `LinearAlgebra/Rayleigh`).
- A lemma in a `Section` takes only the `Context` variables its
  statement or proof uses, so a `Funext` or `Finite A` in the section's
  context need not be in the lemma's closed statement. Read it with
  `About` before calling a lemma over-hypothesised: the section 10
  review's S10-7 said `ElementOrder.pow_cancel_l` needed `Funext` and
  `Finite A`, and `About` showed it took only the group (2026-10-23).

- `rewrite` in a goal that holds a determinant of polynomials
  (`charpoly A`, `adjugate (charmatrix A)`) can hang: matching a
  pattern such as `kronecker (R := P) _ _ _` or `cring_mult_comm (charpoly A)`
  unfolds the Leibniz sum. Rewrite under an explicit `ap` instead,
  `ap (fun F => pcoeff F m) (e @ ap (mult (charpoly A)) (kronecker_poly n i j))`
  (2026-10-22, `LinearAlgebra/CharmatrixAdjugate`). A `Scalar` with an
  unannotated argument there may also pick the polynomials' action on
  themselves: write `scalar (kronecker (R := R) n i l)`.

- Proving a pointed type connected with `conn_pointed_type`, pass the
  base point as a literal term, `(point X; tr idpath)`: with `point BG`
  for `BG` built by `[T, (pt; tr 1)]` or `Build_pType`, the point
  elaborated through an instance evar, and the last goal, `pt.1 = x`,
  was unprovable (2026-10-22, `Algebra/OoGroup`).
- `strip_truncations` also destructs elements of a free module or a
  quotient (both are truncations); revert them, or the quotient
  induction after it, before stripping a `merely` hypothesis
  (2026-10-20).
- `strip_truncations` on a goal `IsMultilinear f * IsAlternating f`, at a point
  of a manifold, fails with "Failed to progress": `IsMultilinear` is a record with
  no `IsHProp` instance, and `IsAlternating` must be unfolded for instance search.
  Prove the proposition first, as `ManifoldExtDeriv.ishprop_form_at` does (2026-11-05).
- `strip_truncations` fails with "Failed to progress" when the goal is
  a dependent product of truncations, such as `little_o f g` (`forall
  eps, 0 < eps -> eventually _`), rather than a truncation itself:
  `intros eps he` first, then strip (2026-10-30,
  `Complexity/GrowthScale`).
- `strip_truncations` also fails to progress, or leaves a hypothesis
  truncated, when the hypothesis is a `pose`d local definition (use
  `pose proof ... as b`, or `clearbody b`) or when another hypothesis's
  type mentions it, as `d : g3i (fsubst φ (ulift (p; hp) σ) :: _) χ`
  mentions `hp`: `change` that type to drop the dependency first
  (2026-10-30, `Logic/KripkeComplete`).
- `strip_truncations` strips every truncated hypothesis, not only the
  one meant: stripping `hw : hexists _` also unpacked a halting
  hypothesis `hh : mm_halts _ _ _` still needed whole. Strip the one
  hypothesis with `refine (Trunc_rec _ hw). clear hw. intros [w hw].`
  (2026-10-31, `Logic/MuCompileComp`).
  When the stripped hypothesis is a section variable (a `merely`
  hypothesis in `Context`), a later call in the proof to a lemma of the
  same section that uses it fails with "depends on the variable hsup
  which is not declared". Strip with `revert h. apply Trunc_rec.
  intros [x hx].` instead (2026-11-01, `DeepLearning/LossDescent`).
- `rewrite !mu_app_len`, with the pattern `length (?P ++ ?Q) + ?i`,
  matched through local definitions made by `set`: with
  `C := mm_copy ...` in the context it also rewrote the append inside
  `mm_copy`'s body, and the label no longer matched the run's. Assert
  the equation for the named pieces and rewrite each instance by its
  arguments, `rewrite (mu_app_len i A), (mu_app_len _ F)`
  (2026-10-31, `Logic/MuCompileRec`).
- `ltac:(tac)` in an argument runs before the term around it is
  unified, so `rewrite (update_other _ _ b _ _ ltac:(mu_ne))` failed
  with "No matching clauses for match": the goal `b <> ?j` still had an
  evar. Give the register, `update_other _ _ b (4 + b) _ ltac:(mu_ne)`
  (2026-10-31, `Logic/MuCompileRec`).
- Under `%type`, `+` is the sum type: `{N' : nat & ((N' + n = N) * T)%type}`
  failed with "N' has type nat while it is expected to have type
  Type". Write `prod (N' + n = N) T` instead (2026-10-31,
  `Logic/MuCompileMin`).
- An Example that computes a component of a lemma's result needs the
  lemma closed with `Defined`: `(mm_run_rest ...).1 = 0 := idpath`
  failed while `mm_run_rest` ended in `Qed` (2026-10-31,
  `Logic/MuCompileMin`).
- In a section with `Context `{Funext}`, `rewrite update_update in h1`
  left a second goal `Funext`; naming the arguments,
  `rewrite (update_update _ _ (2 + b) (S d) d) in h1`, did not
  (2026-10-31, `Logic/MuCompileRec`).
- A pair cast to a relation, `pose (h := (p; tr x) : w ≤ v)`, fails
  with "Cannot infer the implicit parameter n of tr": the cast does not
  unfold `≤` to the Σ-type. Write `exist (fun p => ...) p (tr x)`
  (2026-10-30, `Logic/KripkeComplete`).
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
- `rewrite !(Rmax_comm _ 1)` in `MDP/TsitsiklisNorm` ran the compile
  out of memory: after the first rewrite each new try unifies
  `Rmax ?x 1` with `Rmax 1 x` by unfolding `dec_max`. Name the
  arguments, `rewrite (Rmax_comm x 1), (Rmax_comm x0 1)` (2026-10-22).
- An anonymous `` `{Funext} `` or `` `{Univalence} `` binder is named
  `H`, so a later binder `(G H : AbGroup)` in the same statement fails
  with "H is already used"; name the groups otherwise (2026-10-22,
  `Algebra/AbGroupPath`).
- A record field is a global name, so a field named `top` or `bot`
  would declare again the lattice operations of `Hierarchy/Operations`,
  which `scripts/check_standards.py` rejects; prefix the fields, as
  `Categories/WildBabyDragon`'s `dragon_top` (2026-10-22).
- `GroupExact.isgrouphom_grp_cxfib` does not typecheck as the
  homomorphism field of an `AbGroupIso` into `subgroup_abgroup` of the
  kernel ("cannot satisfy constraint" on `subgroup_mul`), and a coq-lsp
  state opened at that step ran out of memory; prove the field
  directly, `constructor; intros x y; apply path_sigma_hprop`
  (2026-10-22, `Algebra/AbSESKernel`).
- `Build_IsGroupHom _ _ _ _ g (fun _ _ => idpath)` given inline as
  the homomorphism field of an `AbGroupIso` out of a pullback group
  fails ("cannot satisfy constraint" on `fst (abgroup_op P a a0).1`)
  although the law holds by reflexivity; state it as an instance
  proved by `constructor; intros x y; reflexivity` and name it in the
  pair (2026-10-22, `Algebra/AbSESPullbackFunctor`).
- A `transport` whose motive leaves the left side of `≤` a hole,
  `(fun w => _ ≤ w)`, can make unification unfold a definition such
  as `ip_norm` into its body and overflow the stack; give the motive's
  left side, or the path's type, explicitly (2026-10-22,
  `LinearAlgebra/InnerProductNorm`).
- Two `Finite` instances on one type give `fcard` terms that are equal
  but not convertible, so `refine`, `rewrite` and `exact` fail with
  "Unable to unify" on statements that print the same (an instance
  from `Funext` beside one from `Univalence`, or a subtype's instance
  found two ways). Bridge with `ap (fun fY => @fcard _ fY)
  (path_ishprop _ _)` (or the same for `finadd`), let a corollary's
  type be inferred from the lemma it applies, or give a section only
  `Univalence` so every `Funext` comes from it (2026-10-22,
  `Algebra/PGroup`, `CauchyRotation`, `Cauchy`).
  A `rewrite` across such a mismatch can time out instead of failing
  (`npatterns_fcard` against `finite_sigma`); `fcard_equiv' equiv_idmap`
  also bridges (2026-10-31, `Learning/GrowthDeviation`).
- `o` is the kernel's composition notation, so `as [o|m]` or `as o`
  is a syntax error; name the hypothesis otherwise (2026-10-22,
  `Algebra/PGroup`).
- `destruct t as [a b] eqn:e` is a syntax error here (the library is
  built with `-noinit`); `set (ab := t) in h` and work with `fst ab`,
  `snd ab`, or keep the path by hand (2026-10-22,
  `NumberTheory/Thue`). For a boolean test, `recall (f x k) as b eqn:E.
  rewrite E. destruct b.` keeps `E : f x k = b` (2026-10-31,
  `Logic/SyntheticComputability`).
- `destruct (p : n = 0)`, with `p` from `path_zero_leq_zero_r`, replaces
  every `0` in the goal by `n`, not `n` by `0`; destruct `n` itself
  first, and refute the successor case with `not_lt_zero_r`
  (2026-10-30, `Complexity/DivideConquer`).
- A `Fixpoint` whose branch names its recursive call more than once
  (`if dec (f k ...) then S (f k) else f k`) makes an `idpath` Example
  exponential: conversion unfolds each copy. Pass the call once to a
  helper, as `NumberTheory/NatSqrt`'s `nat_sqrt_step` does
  (2026-10-22).
- An identity of natural numbers built from `+`, `*`, `S` and
  numerals is proved by `nat_cring` (`NumberTheory/FloorSum`), which
  carries it into `Int` for `cring_paths`; the summands must be
  `nat_add`/`nat_mul` (scope `%nat`), not hierarchy `+` on `nat`
  (2026-10-22).
- `cbn` on a goal holding a composite of equivalences into the
  classifying space (`equiv_bg_pi1_adjoint`, `equiv_g_loops_bg`) ran
  past a 4 GB memory cap; state the unfolding once as an
  `Example ... := idpath` and rewrite with it instead (2026-10-23,
  `SyntheticHomotopy/Bouquet`'s `equiv_pi1bouquet_rec_apply`).
- Whether the kernel's `irreflexivity` takes its relation as an
  explicit argument depends on what the file imports: in
  `OrderTheory/SegmentImages`, `irreflexivity lt b' r'` stopped
  elaborating ("of type Empty cannot be applied") when the imports
  changed to `Hierarchy/Subsets` in place of `PowerSets`. Write
  `irreflexivity (R := lt) x`, which works under either set of
  imports (2026-10-23, the S3-6 fix). The cause is that a kernel module
  which loads Coq-HoTT's `Classes` (the kernel's `Spaces/Card` did)
  changes core settings such as `Arguments` in every file importing it,
  even one that does not import `Classes`: `OrderTheory/Choice`'s
  `irreflexivity lt x` broke when it moved to `OrderTheory/Cardinal`.
  When switching a file off such a module, expect `Arguments` and
  instance differences.
- A section variable's name may not be reused by `destruct ... as`,
  `pose proof ... as` or a lemma's own binder: after `CwFTermInterpSub`
  gained `Context (u : Bool) (wu : ...)`, `destruct e as [t [u ...]]`
  and `{u : Tm ...}` failed with "u is already used", while `fun u =>`
  still shadows silently. Pick section names no proof in the file binds
  (2026-10-28, (e3c4e1)).
- `cbn` on a goal about morphisms of `cart_cube` (or any
  `cube_cat_of`) unfolds `cat_comp` to `catcomp_hset ... (dim_bind g)`,
  after which `rewrite assoc`, `rewrite cube_lift_comp` and a
  `destruct` on `ds_mem φ (cat_comp g f)` no longer find their subterm.
  Restate the goal with `change (... cat_comp g f ...)` instead of
  `cbn`; a `Build_Functor` on `opposite cart_cube` with object map
  `fun c => Build_HSet (DSieve c)` also leaves `IsHSet` as a goal, so
  pass the instance explicitly (2026-10-29, `TypeTheory/CubeSieve`).
- `snapply (Build_CodePsh ... (fun a b f w => (El_sigc _ _)^-1 ...))`
  leaves the `IsEquiv` instance of the inverse as a goal and keeps
  the binder names `a` and `w` in it, so a later `intros a w` fails
  with "a is already used"; use `refine (Build_CodePsh ... _ _)`.
  After `path_codepsh` with `idpath`, `apply ap` cannot see through
  `transport ... 1`; `refine (ap (El_sigc _ _)^-1 _)` can. A `pose`
  of `path_forall` over `fun t => cpsh_ob B (e.1; t e.1 (e.2; z))`
  with the type of `t` left to inference ran out of memory; state
  the path with `assert` and give `t`'s type (2026-10-29,
  `TypeTheory/PresheafSigma`, `PresheafSigmaPair`).
- A morphism of elements written `(u; idpath)` with a type ascription
  `: hom ((I; γ) : elements Γ) (J; fmor Γ u γ)` does not elaborate
  ("Cannot infer this placeholder of type ... -> Type"), and nor does
  an element `(L; cat_id L)` of a representable; use
  `PresheafPiData`'s `elem_mor K u γ`. For a morphism `(u; e)` out of
  an element of a comprehension, `cbn in u, e. destruct e` works where
  `destruct e` alone fails to abstract. Leaving a path of codes as an
  evar for a later `refine` to unify took 25 s in one step; give it
  explicitly (2026-10-29, `TypeTheory/PresheafPiLam`).
- An implicit argument is not inferred through a definition that
  unfolds to the type it is read from: with `Tube A x φ :=
  PFam A x _`, `PAgree t b` for `t : Tube A x φ` fails with "expected
  to have type PFam ?A ...". Give it, `PAgree (A := A) t b`, or name it
  by a section-local notation (2026-10-29, `TypeTheory/KanStructure`).
- The same holds for `cap_restrict`, `tube_restrict`, `pagree_tube_cap`
  and `pfam_ap_value` inside a section whose context fixes `A`: the
  error prints the same type twice with different universe lists and
  `?A` in the second. Write `(A := A)` on each (2026-10-29,
  `TypeTheory/KanFill`, `KanSigma`).
- In a section's `Context`, `(x : GenEl (cube (S n)))` fails with
  "Cannot infer the implicit parameter Γ of IsNaturalEl": a context
  binder is elaborated alone. Write `GenEl (Γ := Γ) _`; in a lemma's
  binders the later `Tube A x φ` fixes `Γ` (2026-10-29,
  `TypeTheory/KanCoe`).
- `ap (fun c => c.1 m g h) e` for `e` a path of partial families fails
  when `h`'s sieve is only convertible to the family's: the lambda's
  domain is inferred from `h`. Use `KanFill.pfam_ap_value e m g h`
  (2026-10-29, `TypeTheory/KanFill`).
- A lemma about `transport _ e` applied with `e` left to unification,
  or written out as `(cat_id a).2`, can elaborate with both ends of
  `e` set to one type and fail to match the goal. Take `e` from the
  goal with `match goal with |- (transport _ ?e _).1 _ _ _ = _ => ...`,
  or `rewrite` the lemma; and give a code path `idpath` through
  `unshelve refine (lemma _ _ _ _ @ _); [exact idpath | ...]`
  (2026-10-29, `TypeTheory/KanCwF`).
- One `exact (p^ @ ap F (t.2 _ _ _ _ _ h _ e q) @ (lemma _ _ _ _ _ _ _ _ v hv)^)`
  through a restricted tube fails: the holes of `lemma` (the restricted
  problem) and the proof hole of `t.2` are left to the unifier together,
  and it matches the wrong subterm. Split the chain with `refine (_ @ _)`
  and give the restricted problem (`genel_restrict (cube_lift h) x`,
  `tube_restrict h t`, ...) to `lemma` explicitly; the proof hole of
  `t.2` is then solved (2026-10-29, `TypeTheory/KanPi`).
- `apply pagree_join` (or `refine (pagree_join _ _ _ _ _)`) fails on a
  goal `PAgree t u` whose `t` was defined as a join but typed on a sieve
  only convertible to the join's (`ds_pull (ds_or φ ψ) h` against
  `ds_or (ds_pull φ h) (ds_pull ψ h)`): unification does not unfold the
  sieve. Apply the agreement to points, `intros m f h h'; exact
  (pagree_join _ _ _ a b m f h h')`. The same goes for a `pagree_mono`
  whose inclusion is a proof inside another definition: state the
  agreement as a lemma on that definition, as `KanPathProblem`'s
  `pagree_end_tube` does (2026-10-29, `TypeTheory/KanPathProblem`).
- A sieve variable named `S` in a binder shadows the successor, so a
  later `cube (S (S n))` in the same binder list fails with "Illegal
  application"; name it `T` (2026-10-29, `TypeTheory/KanPathProblem`).
- `pagree_join_l` and `pagree_join_r` cannot infer the sieves `S` and
  `S'` when the join's sieve is written another way, such as
  `ds_pull (path_cof φ) (cube_wk _)` for a `ds_or`, or when the join is
  behind a definition such as `path_tube`: unfold the definition and
  pass `(S := ...) (S' := ...)` (2026-10-29, `TypeTheory/KanPath`).
- In the elements of `yoneda_obj K c`, a pair `(d; g)` or a morphism
  `(u; p)` with `c d : K` fails with "cannot satisfy constraint
  `cat_hom K c c0 == cat_hom K c0 c`": take `c d : opposite K` and
  `u : hom c d`, and write `@id_left K _ _ _ _ d c u` for the laws of
  `K`. A composite `p @ q` of `ap` paths passed inline to
  `path_codepsh_pointwise` fails ("Unable to unify `cat_idm ...` with
  `e.2`"), since unification compares `cpsh_ob` arguments before
  unfolding `hs_mor`; state the path as a lemma of its own and pass
  its name. Where `match goal` takes the morphisms of a
  `cpsh_mor_elem` from the goal, it picks the outer `cpsh_mor` of a
  precomposed presheaf; pass them explicitly (2026-10-29,
  `TypeTheory/PresheafUniverse`, `PresheafUniverseClassify`).
- A code built as `(El_pshpic _ _)^-1` of a Π-term written inline with
  `unshelve eexists` cannot be rewritten with `eisretr` after
  `unfold`: a restriction proof by `change` to `psh_pi_restr`, then
  `unfold` and `rewrite !eisretr`, hung the build, and its `unfold`
  and `rewrite` step ran coq-lsp out of memory (4 GB). Define the
  Π-term on its own (`glue_fam_tm`), the code as `(El_pshpic _ _)^-1`
  of it, and use `eisretr _ (glue_fam_tm f)` through `ap`, never
  unfolding the code (2026-10-29, `TypeTheory/GlueFamPartial`). For
  `elv_transport`, pass the family (`fun r => cpsh_ob T (L; r)`):
  left as `_`, unification picks the total-space family and fails.
- Applying a lemma about a large composite (`weak_glue` with the
  `ge_*` inputs) to a goal that names the composite by a constant
  (`ic_wg`): writing every input out (`ic_b ...`, `ic_gb ...`) took
  23 s to elaborate; leaving the inputs as `_` and passing only the
  value lemmas whose types fix them took 0.02 s (2026-10-29,
  `TypeTheory/GlueKan`'s `icom_uniform`). A line equal to
  `genel_restrict h x` only pointwise needs no congruence lemmas: state
  the uniformity lemma at any `x'` with a pointwise path, then
  `path_forall` twice and `destruct` the path (`GlueWeakAt`).
- `kan_comp_elv` (or `elv_pfam`) on a goal whose `elv` is typed in `A`
  while the composite's values are typed in `A` restricted
  (`psh_ty_mor (incl Γ φ) A`): `refine` fails to unify `cpsh_ob A
  (m; _)` with `cpsh_ob (psh_ty_mor ...) (m; ?x m f)`, though the two
  are convertible. Name the lines and the family (`kan_comp_elv (C :=
  psh_ty_mor ...) (x := ...) (x' := ...)`), and ascribe a `Cap` or
  `Tube` passed to `elv_pfam` as a `PFam` with its code family written
  out (2026-10-29, `TypeTheory/KanAdjust`). A local notation in a file
  may not share the name of a constant the same file declares.
- `refine (elv_pfam_line _ _ m f h @ _)` against a goal whose
  transported family is `pfam_push σ E xn (...)` failed to unify even
  with the path or `(C := E)` given, since the goal's agreement proofs
  are typed only up to conversion. Bind the path and the family with
  `match goal with |- elv ((transport _ ?P ?w).1 m f h) = _ => ... end`
  and pass both; an agreement for `pfam_push` tubes needs a cast `(a :
  PAgree (A := E) (pfam_push ...) (pfam_push ...))` (2026-10-29,
  `TypeTheory/FibCode`).
- A `Tube A x φ` or `Cap A x r` passed to `pfam_join`, `pagree_join`,
  `pagree_join_l` or `pagree_join_r` does not unify with the `PFam A x
  S` they expect, since `S` is the sieve pulled back along `cube_wk`:
  give `(A := E) (S := ds_pull ...) (S' := ds_pull ...)` explicitly.
  Likewise `elv_pfam _ q _ _` cannot infer the family under `pfam_push`;
  name it. `check_standards.py` rejects a declaration name already used
  in another file (`line_end`, `fib_comp` were taken): search the name
  with the rocq-search skill before choosing it (2026-10-29,
  `TypeTheory/CoeFibreTube`, `CoeExtend`).
- A section `Context` holding the variables of `UnivCompMap` (the
  universe, `Γ`, `xn`, `φ`, `r`, `r'`, `t`, `b`, `a`) made applying
  `ucomp_map_l` to them run past 100 s; with the same variables as
  binders of each declaration it took 0.05 s. A lemma's arguments that
  are pointwise paths, or `elv` equalities of transported inputs, given
  inline to `id_ext_line` or `coe_ext_same` fail to unify (`?ρ`, the
  code family); leave them as named holes (`?[pb]`) and fill each after
  the `refine` with `exact` of a term `pose`d beforehand, which then
  checks by conversion (2026-10-29, `TypeTheory/UnivCompEquiv`).
- To read a path `P : s = s'` of natural transformations between
  presheaves on `cart_cube` at an object `m` and a point `z`, `ap (fun
  s => nt_component s m) P` fails: the component is a `hom` of
  `hset_precategory`, not a function, and unification takes the
  category as `cart_cube` rather than `opposite cart_cube`. Use `ap10
  (apD10 (ap (@nt_component _ _ _ _) P) m) z` (2026-10-29,
  `TypeTheory/UnivCompCap`).
- `ap elv` of a value transported along a path of types, `transport
  (fun B => El (cpsh_ob B d)) e y`, infers `elv`'s `El` as a coercion
  (`default_TruncType`), and a lemma stated with `elv y` then fails to
  compose with it. Write `ap (elv (El := El))` (2026-10-29,
  `TypeTheory/KanAdjustSubst`).
- `pagree_join_l`/`_r` with holes for the families fail when the
  membership proof is typed `ds_holds (ds_pull (ds_or β S) wk) f`: `?S'`
  does not unify with the pulled-back join. Give the type and every
  family (`pagree_join_l (A := A) t pf pft m f p h`), or destruct
  `ds_holds_or (ds_pull β wk) (ds_pull S wk) f` first (2026-10-29,
  `TypeTheory/KanAdjustSubst`).
- `refine (kan_fill_subst _ _ _ _ _ _ _ _ _ _ _ _ _ @ _)` against an
  unfolded coercion (`coe_map`, `kan_coe`, `kan_coe_fill` and
  `upart_kan` unfolded) timed out after 90 s in coq-lsp, and an
  `rocq_step_multi` call on it restarted the server. Stated over two
  arbitrary maps into the universe, with every argument of
  `kan_fill_subst` given, the same step elaborates at once
  (`UnivCompMapSubst.kan_coe_decode_elv`, 2026-10-29).
- `path_fill_line (fib_el_kan U0 El0) _ _ p _ _ _ _ _ _ pb pω …` after
  two `path_fill_subst` steps failed to unify `pb`: its families are
  record projections of `pfam_push`es whose naturality proofs differ
  in form. Give the families explicitly, with the proofs the
  `path_fill_subst` steps produce, `isnaturalel_restrict (cube_wk n)
  (isnaturalel_push σ xn)` rather than `isnaturalel_push σ
  (isnaturalel_restrict _ xn)` (2026-10-29, `TypeTheory/CoeExtDecode`).
- To read a path `p : T = T'` of natural transformations at a point,
  annotate the binder: `ap (fun T : NatTrans X Y => T m w) p`. Without
  it, `ap (fun T => T m) p` and `ap10` expect a path of functions and
  fail on `@paths (NatTrans …)`; `components_of` is not a name here
  (2026-10-29, `TypeTheory/UnivStrRSubst`).
- `refine (L … _ _ …)^`, where `L`'s conclusion reads a structure `E`
  at a pushed line, against a goal `eqv_el (eqv_subst σ E) x …` whose
  inputs are carried along a path of types, ran past 190 s: the
  unifier must unfold `eqv_subst` and `pfam_pull` with evars for the
  inputs. State the `eqv_subst σ E` form as its own lemma over variable
  inputs, giving the pushed inputs (`pfam_push σ _ xn b`,
  `isfibrepath_push σ xn e`) explicitly; it checks at once, and the
  holes then unify against the carried inputs (2026-10-29,
  `TypeTheory/UnivGlueEqvSubst`).
- `destruct pT` for `pT : (T; KT).1 = (T'; KT').1`, from
  `(equiv_path_sigma _ _ _)^-1` of a path of pairs, fails with
  "Abstracting over the terms … leads to a term … which is ill-typed":
  the projection hides the variable `T'`. `simpl in pT` first, then
  `destruct pT`, then `simpl` and `destruct` the second component
  (2026-10-29, `TypeTheory/GlueAlignedPath`).
- `ap (fun T : NatTrans _ _ => T m g) p` fails with "Illegal application
  (Non-functional construction)": with the presheaves left as holes,
  `T m` is a morphism of `hset_precategory`, not yet a function. Name
  them, as in `fun T : NatTrans (y (cube k)) (fib_presheaf U0 El0) => T m g`
  (2026-10-29, `TypeTheory/UnivCodeSubst`).
- HoTT's `snrapply` is deprecated (renamed `snapply`) and warns at
  build time; write `snapply` in new files (2026-10-29,
  `TypeTheory/UnivKan`).
- `destruct (path_ishprop p idpath)` generalizes every `idpath` of
  that type in the goal, not `p`: write `destruct (path_ishprop idpath
  p)` to replace `p` by `idpath` (2026-10-29, `TypeTheory/KanCase`).
- A lemma over a side function `s` applied with `s` left to
  unification against a goal where `s` is already evaluated at a
  point (`s c (σ c ρ) = e`, with `int_side_end` holding by `idpath`)
  can solve `s := fun _ _ => e`; pass `s` explicitly (2026-10-29,
  `TypeTheory/IntervalSides`).
- `KanPiApp.elv_transport (fun B => cpsh_ob B (m; x m f)) e y` fails
  with "`(m; x m f)` has type `{x : _ & ?P x}` while it is expected to
  have type `cat_ob ?D`": the function is elaborated before `B`'s type
  is known. Annotate the binder, `fun B : Ty Δ => ...`. Leaving the
  point as `_` elaborates but does not unify when `y`'s type is
  `cpsh_ob` of the pulled-back family only up to conversion (2026-10-30,
  S17-7, `TypeTheory/GlueWeakSubst`).
- `exact (nd_ax (inl idpath))`, or any constructor of an inductive
  relation given a bare `inl idpath` or `inr h` for an `InList`
  hypothesis, fails with "`inl 1` has type `(?a = ?a) + ?B` while it is
  expected to have type `InList ?φ ?Γ`": the argument is elaborated
  before the conclusion fixes the list, and `InList` does not unfold
  at an unknown list. Give membership as `inlist_here _ _` or
  `inlist_there b h` (`Logic/NaturalDeduction`), whose types name the
  list, or `apply` the constructor and close the hypothesis with
  `exact` (2026-10-30, `Logic/SequentG3`). For natural deduction,
  `Logic/NdNegation` has `nd_h1` to `nd_h3` (the hypotheses at
  positions 1 to 3, typed by the list) and the tactic `nd_hyp`
  (2026-10-30, `Logic/NdNegation`).
- A `match` pattern on a constructor of an indexed inductive must give
  every argument after the parameters, implicit or not: with
  `Arguments g3_ax {Sg n Γ} P ts _`, the pattern `g3_ax _ _ _` fails
  with "expected to be applied to 5 arguments". Write `g3_ax _ _ _ _ _`,
  one `_` for each of `n Γ P ts` and the membership (2026-10-30,
  `Logic/G3Properties`, `g3i_all`).
- `fun _ i => i` does not give `forall x, InList x nil -> Q x`: the
  checker unfolds `InList x nil` to `Empty` but not `Q x` to it. Write
  `fun _ i => Empty_rec i` (2026-10-30, `Logic/G3Properties`).
- `fun _ i => match i with end` as an argument fails with "matching
  with no clauses on a term unknown to have an empty inductive type":
  the type of `i` is still an evar. Annotate it,
  `fun ψ (i : InList ψ nil) => Empty_rec i` (2026-10-30,
  `Logic/ClassicalNd`).
- A morphism into a chosen pullback in sets, `pb_lift` over
  `hset_pullbacks`, is the center of an opaque contractibility proof, so
  an Example about its value does not hold by `idpath`. State it after a
  projection, through `pb_lift_pr1` and `ap10`, as `pbpair_hset` in
  `Logic/FinitePowers` does (2026-10-30).
- Under `Local Open Scope hierarchy_scope`, `A * B` between types
  elaborates to the hierarchy's `mult` and fails with an unresolved
  `Mult Type` instance; write `prod A B`. A bare numeral argument there
  may also not reduce a `match` on `nat`; write `2%nat`
  (2026-10-30, `Logic/RegularSoundness`).
- In R(T) (`Logic/RegularSynCat`) an equation of morphism classes
  `class_of _ f = class_of _ g` does not give `rderiv T f.1 g.1` back:
  `rfun_equiv` is `Type`-valued, so the quotient is not effective. Prove
  a uniqueness through an η-equation on classes, as `rt_pair_eta` does,
  and an equation from one derivation with `rt_eq_of_deriv`
  (2026-10-30, `Logic/RegularProduct`). Under Univalence,
  `rt_class_path_deriv` (`Logic/RegularPullback`) gives the derivation
  merely, enough inside a proof of a proposition (2026-10-30).
- A lemma about composites in R(T) that needs only the domains or
  totality of the factors should take those derivations, not
  `RFunctional` records: a converse `rconv φ` is a factor of the
  mediating map of a coequalizer but is not single-valued.
  `rd_rcomp_dom`, `rd_rcomp_total` and `rd_rcomp_single` (from an
  `RCompCore`) in `Logic/RegularCompose` take them so (2026-10-30,
  `Logic/RegularCover`). In a section with `` `{Univalence} `` the
  instance is named `H`, so `intros c H` fails with "H is already used".
- In a section over `rt_ob`, `(b.1 + a.1)` with no scope parses as a
  sum of types; write `(b.1 + a.1)%nat` (2026-10-30, `Logic/RegularProduct`).
- A section variable declared `Context {rx : forall {a b : C}, hom a b -> P b -> P a}`
  loses the implicit binders of its type: `rx f x` fails with "`f` has
  type `hom a b` while it is expected to have type `cat_ob C`". A
  `Record` parameter of the same type keeps them. In a section, bind the
  variable with explicit arguments (`rx0 : forall a b : C, ...`) and add
  `Local Notation rx := (rx0 _ _)` (2026-10-30, `Logic/HyperdoctrineLaws`).
- `bp_pair (binproducts_hset A B) f g x` does not reduce to `(f x, g x)`:
  `isbinproduct_hset` ends in `Qed`. Prove the pointwise path with
  `path_prod` of `ap10 (bp_pair_pr1 ...)` and transport along it
  (`hset_pair_apply` in `Logic/PowersetHyperdoctrine`, 2026-10-30).
- 2026-10-30: a section's generalized instance binders (`` `{forall c,
  Le (P c), forall c, Meet (P c), ...} ``) become parameters of a
  definition only if its body uses them, so `@hinterp` in
  `Logic/HyperdoctrineSemantics` takes no `Le` argument and a
  positional `@`-application that passes one is off by one. Read the
  parameters with `About` before writing the application.
- 2026-10-30: a `rocq-mcp` state started after `dune build` of a changed
  dependency still saw its old `.vo` (`hpo_join_mono` not found); start
  again with `force_restart`, or check the proof with `dune build`.
- 2026-10-31: `pose (h := le_trans meet_r (fst ...))` fails with
  "Cannot infer this placeholder": the notation `meet_r` leaves the
  meet's other side open. State the bound: inside
  `lazymatch goal with |- ?L ≤ _ => assert (h : L ≤ ...) by exact ... end`,
  as `Logic/PartialSetoidExpComm`'s `ps_exp_comm_elim` does.

- 2026-10-31: in `partial_setoid_precategory`, a path between
  `ps_hom_exp_comm h` and `@cat_comp PSC _ _ _ _ _ (bp_map BP 1 h) ev`
  proved by `exact (ap (fun w => @cat_comp PSC ... w ev) p)` without
  unfolding type-checks but fails at `Qed` with "Case analysis on
  private inductive Core.Trunc.Trunc": the conversion unfolds into the
  quotient. `unfold ps_hom_exp_comm, bp_map` first and compose with
  `ps_hom_comp tz PB D`, as `Logic/PartialSetoidExponential`'s
  `ps_hom_exp_comm_bp` does.
- 2026-10-31: in `Logic/OmegaImplication`'s `omega_imp_delta`, the
  one-term proof `refine (assoc _ _ _ @ ap (fun w => cat_comp w _) _)`
  then `exact (bp_pair_precomp _ _ _ _ @ ap (bp_pair (P Ω Ω) _) (bp_pair_pr1 _ _ _))`,
  with the goal stated through the notation `and := omega_and O P`,
  ran the compile out of memory (status 137) instead of failing: the
  hole had to be unified against `omega_and φ ψ`, whose body is a
  characteristic map, the centre of a contraction. `unfold` the
  composites first, close the `ap` step separately, and name the
  hole's value (`ap (bp_pair (P Ω Ω) (and φ ψ))`).
- In a `match` on an inductive family, a constructor whose index is an
  implicit argument still takes it as a pattern: `| mu_prj q => ...`
  fails with "expected to be applied to 2 arguments"; write
  `| @mu_prj _ q => ...` (`Logic/MuCompiler`, 2026-10-31).
- `rewrite sum_fin_plus` with no arguments matches a summand that only
  unfolds to a sum, such as `gap mu best i` (`mu best - mu i`), and
  splits it too; name the first function,
  `rewrite (sum_fin_plus _ (fun i => D * E i))` (`Learning/UCBGapFree`,
  2026-11-01).

- 2026-11-05: `rewrite INR_nat_pow` with no arguments takes the first power
  it meets, which may not be the one meant: in
  `INR (nat_mul (nat_pow (S w) L) 4) ≤ INR (nat_pow 2 k)` it took `S w`, and
  the following `INR_2` then found nothing. Give the base,
  `(INR_nat_pow 2)`. Editing `Hierarchy/RangeSum` or `Reals/AbsTriangle`
  rebuilds nearly the whole library, over 25 minutes here, so a single
  `timeout 590 dune build` ends in "Command got signal KILL" with no error
  of its own: rerun it, as dune keeps what it built, until it prints nothing.

## check_standards

- An `Optimization` file may not import `Combinatorics`, so
  `ListSum.sum_fin` is out of reach there (2026-11-01,
  `Optimization/ConeFarkas`). Write a sum over `Fin K` as `dot`: by
  definition `dot u v` is `sum_fin K (fun i => u i * v i)`, so a caller
  in a higher layer can use the statement by conversion.
- A general lemma written for a batch may already exist under the same
  name: `integral_agree` and `lintegral_agree` were rewritten in a new
  `Measure/IntegralAgree` although `Measure/MeasureAgree` had them, and
  only the duplicate-name check caught it (2026-10-31). Search the
  name with the rocq-search skill before writing a lemma outside the
  node's subject.
- 2026-10-31: `scripts/check_standards.py` rejects a name declared in
  two files, `Local` or not, even when the files never meet (here
  `fin_of_nat` in `LinearAlgebra/Invertible` and `ds_and` in
  `TypeTheory/CubeSieve`), and reports only the first kind of failure,
  so a fix can surface the next one only after another four-minute
  `make verify`. Before it, grep every new declaration name over
  `theories/` (`grep -rlE "(Lemma|Definition|...) name\b"`) and rename
  clashes at once.

## New files

- 2026-11-05: `Section Theorem.` is a syntax error, "[identref] expected
  after 'Section'", since `Theorem` is a keyword. Name the section
  otherwise.
- 2026-11-05: `timeout 170 ... dune build ... > log 2>&1` prints nothing both on success and when
  the timeout stops a hang, and a filter on the log shows nothing either. A hang in
  `Differential/CrossChart` read as two successful builds until `make verify` timed out twice.
  Print the status with `; echo "exit $?"`.
- 2026-11-05: `refine (issmoothon_fsum U oU _ _)` leaves two goals, and the
  next tactic fails with "2 goals are focused", when the file lacks the imports
  that resolve the `fsum` instances; `rocq_start` with a wider preamble hid
  this. Add `Hierarchy.Monoid` and `Combinatorics` `FiniteType`, `FiniteTypes`,
  `FiniteClosure` (`Differential/SmoothForm`).
- 2026-11-04: a planned file name can already be taken by an unrelated
  batch's file. `Analysis/DiagonalSubsequence.v` (the diagonal of
  Helly's selection theorem) was overwritten by a new file of that name
  and restored from git before landing. Before creating a file under
  `theories/`, run `git ls-files theories | grep <Name>` and, for a
  lemma the hint does not list, `Search` its statement with the
  rocq-search skill; reuse what exists.
