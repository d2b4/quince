# Pitfalls: Instance search: missing or wrong instances

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `modulehom_plus (A t) (hA t)` fails, "has type IsModuleHom (A t) while it
  is expected to have type V": the `IsModuleHom` argument of `modulehom_plus`,
  `modulehom_scalar`, `isgrouphom_modulehom` and `grouphom_inv` is implicit. For a
  section hypothesis `hA : forall t, IsModuleHom (A t)`, `pose proof (hA t)` first, then
  `rewrite (modulehom_plus (A t))` and `grouphom_inv (A t) z` (2026-11-07).
- "Could not find an instance", "Cannot infer the implicit parameter", a leftover
  `IsHProp` goal or "2 goals are focused", when the instance's file is not imported.
  Coq-HoTT sets `Loose Hint Behavior "Strict"`: an instance or `::` field is used only
  in a file that imports, not merely requires, its file. The message does not name the
  module, and may name the first stuck argument, not the class that failed. When one
  instance of a term is missing, search leaves all its instance arguments unsolved and
  reports each, as a missing `Plus Int` beside a missing `Le Int`. `rocq_start` with a
  wider preamble hides it. After splitting a file, or moving an instance down to a file
  that the users import only through others (`ishprop_ismodulehom`, moved from
  `LinearMap` to `ModuleHom`, then missing in `Functional/BoundedLinearSpace`, 2026-11-15),
  as a missing `Hom Type` or an unsolved
  `IsHProp (x ≤ y)`, a grep for the moved names misses the files using its instances and
  `#[export] Hint`s through search: build, and add the new file's import where the build
  names a missing instance. Known cases: `FiniteType.Finite (Fin n)` at `open_metric
  sup_dist` needs `Combinatorics/FiniteTypes`; `IsMeasurableMap (fun x => f x - g x)`
  needs `Measure/MeasurableReal`, or `Measure/IntegralTranslate` for `x ↦ x - t`;
  `IsMeasurableMap (fun x => of_real (g x))` needs `Measure/MeasurableExtended`; group
  lemmas at `R` or `Int` need `Monoid` (and `Ring` at `R`); `Le Int` is
  `Numbers/IntOrder`'s; `Example`s at `Type` needing `HasEquivs Type` need `WildUniverse`;
  `Is1Cat Type` (so `Fun11 Type _`, `Is1Functor` from `Type`, `opyon_0gpd` at a type), "Could
  not find an instance for Hom Type" with a list of the 1-category's classes, needs
  `Categories/WildStrong` beside `WildUniverse`, whose `#[export] Hint Immediate
  is1cat_is1cat_strong` gives it from `is1cat_strong_type`;
  `srapply Quotient_ind_hprop` on a polynomial, a second goal `forall x, IsHProp (...)`,
  needs `IsHSet R` through `Hierarchy/Monoid` (for `IsMonicDeg`, `unfold` it first and
  import `Types`, since search does not see through it to the product); `pcoeff P n` at
  `P : poly (R := C)`, "Cannot infer the implicit parameter H1 of pcoeff" (`Zero C`)
  while `eval P z` elaborates, needs `Hierarchy.Ring` for `IsRing C`, not only `Field`;
  `refine (issmoothon_fsum U oU _ _)`, "2 goals are focused", needs `Hierarchy.Monoid`
  and `Combinatorics` `FiniteType`, `FiniteTypes`, `FiniteClosure`; an `Example` on the
  trivial monoid, "Could not find an instance for \"IsMonoid (unit_name (unit_name tt))
  tt\"", needs `Hierarchy/Group`, whose `isgroup_unit` is the only instance, found
  through `group_monoid`. `Reals/Axioms` and `Numbers/RationalsOrderedField` export `R`'s
  and `Q`'s (2026-11-14).
- "Could not find an instance" or "no type class instance found", or `rewrite` saying
  "2 goals are focused", the import being there and the instance in context, known, or
  declared local or as a `Definition`: add `#[local] Existing Instance`, or pass it by
  name. `IsNormed (fvec n) (inner_norm dot)` not found, reported as missing `Plus R`,
  `IsRing R`, `IsAbsValue Rabs` and the rest, even with `Topology/Hilbert` and
  `LinearAlgebra/EuclideanNorm` imported, while `isnormed_inner dot` typechecks: declare
  `#[local] Instance isnormed_V : IsNormed V nV := isnormed_inner dot.` in the section.
  `npow_mult_distrib` at `C`, `IsCommutativeMonoid mult 1`: `CRoot.C_mult_commonoid`,
  local to `CRoot` and `ComplexExp`. `sum_range_add` at `C`, no `IsSemiRing C`:
  `CPolySum.C_sum_shift` takes off the first term without it. `fold_range_add` over a
  product of reals, `Monoid.IsMonoid mult 1`: pass `(IsMonoid0 := R_mult_monoid)`.
  `IsSigmaAlgebra R`, after a lemma over the reals was generalised to
  `` `{IsSigmaAlgebra Z} ``: beside `#[local] Existing Instance measurable_R` a caller
  also needs `issigmaalgebra_R`. `sum_range_zeros` and the lemmas beside it over
  `IsOrderedField F`, a shelved `IsSemiRing F` goal or "Expected a single focused goal":
  `issemiring_isring` is a `Definition`, so add it as a local instance. `/ 1 = 1` is
  `DecField.decfield_inv_one`; `Rinv_1` does not exist. `HasTrChoice 0 nat` from `exact
  (independent_group_map ...)`: `refine` with `_` and close that goal with `exact
  HasTrChoice0`. `const_approximation` at `Cut`, no `IsPreMetric Cut`:
  `@const_approximation Cut _ ispremetric_cr a`. A section's `` `{!IsLp rho 2 g} `` with
  `rho` a local notation for `measure_plus mu nu`: bind it by name and pass `(IsLp1 :=
  lg)` or `(IsIntegrable0 := i)`. `rewrite inner_norm_zero` on `inner_norm (V := fvec
  d) dot`, with `isinnerproduct_dot` local: `rewrite (inner_norm_zero dot)`.
  `IsHProp (P.1 x)` or `IsSubgroup op e inv P.1` with `P : {P : A -> Type & IsSubgroup op
  e inv P}`: `pose proof P.2` gives the beta-redex `(fun P => IsSubgroup ...) P.1`, which
  search does not use; `destruct P as [P iP]; cbn in iP`, or pass it by name,
  `@issubgroup_intersection _ _ _ _ P.1 Q.1 P.2 Q.2` (2026-11-14).
- `exact _`, or a class field with its structure left to search, silently taking the
  first instance found, or "The term has type @C X M' ... while it is expected to have
  type @C X HM ...": a section's hypothesis, or anything matching an unknown argument.
  An instance with no premises, or premises of its own class, matches every such goal.
  `exact _` for `IsHSet` using `setalg_hprop` of `IsSetAlgebra` makes the lemma take that
  class as an argument: `About` shows it, and the lemma goes in a section without the
  class. `measure_nonneg _ mU`: declare constructions like a sum or zero measure as
  definitions, or give `(mu := P)`. A lemma taking a second σ-algebra `(M' : Measurable
  X)` beside the context's: search takes `M'` for every implicit `is_measurable`,
  `measurable_completion mu E` and `ae`, "The term mN has type @is_measurable X M' N while
  it is expected to have type @is_measurable X HM N". Bind it as `(M' : (X -> HProp) ->
  Type)`, which is not a class, and write `@IsSigmaAlgebra X M'`, `@IsMeasure X M' nu`;
  `IsHProp (M' E)` then needs `@measurable_hprop X M' _ E` before `strip_truncations`
  (`Measure/CompletionUnique`, 2026-11-14).
- `update U k V` at a constant family has type `forall j, (fun _ => R) j`,
  "Could not find an instance for "Measurable (forall j : nat, (fun _ : nat
  => R) j)"", and `apply update_other` fails to unify. Cast `(update (fst p)
  k (snd p) : nat -> R)`, and give the family, `apply (update_other (fun _
  => R))` (2026-10-31).
- `rewrite multilinear_plus` or `multilinear_scalar`, no subterm `a (update
  _ _ (_ + _))`: the goal's `+` on `V` is the section's and the lemma's the
  family's at `i`. Write `pose proof (@multilinear_plus R k (fun _ => V) _ _
  R _ _ a _ v i y z)` and rewrite with it (2026-11-05).
- "Could not find an instance for `IsMonoid plus (scalar t h)`" (or `(- (L h * t))`) from
  `rewrite monoid_unit_r` or `rewrite (monoid_unit_r y)` in a normed space `E`: the pattern
  `_ + ?unit` unifies with the first sum it meets, in `R` or in `E`, fixing the unit to that
  sum's right side before search runs. Rewrite with a named path instead, `assert (y0 : y + 0 =
  y) by exact (monoid_unit_r y)` (2026-11-07).
- `+` between `Q` terms elaborating at `Qpos`, after a `Plus Qpos` instance:
  `Qpos` has no operation instances, and its sum is `qpos_plus`
  (2026-10-22).
- `` `{Recip A} `` adding two hidden arguments: a class binder whose class
  has class parameters generalizes fresh copies. Write `` `{!Recip A} ``
  (2026-10-21).
- A `#[local] Instance : IsTopology space := istopology_sub A` has `open_sub
  A` as its `Open`, so terms mix it with the global one and print alike.
  State it as `@IsTopology space (open_boundary_space Uc phi)` (2026-11-05).
- Class arguments left as evars or fixed wrongly, because search runs before
  unification has fixed them: goals `IsGroup ?op ?e ?inv` from `generated_rec` or a lemma
  over a group action at `subgroup_act Q act`; "Cannot infer the implicit parameter
  IsSmoothAtlas of atlas_chart" from `chart_open_image (IsChart := atlas_chart j) _ cl`,
  whose `_` is solved only by unfolding `closed`; a long `Unable to unify` from
  `filter_meet _ _` or `filter_imply` at a hypothesis `filter_image f F P`, whose image
  filter is taken as the class's `F`; `cring_paths` failing about unequal lists after
  `refine (rank_sum_le _ (fun j u v => kronecker k (b j) i * …) _)`, `kronecker`'s `Zero`
  and `One` left evars. Name the arguments: `(op := plus) (e := zero) (inv := neg)`, or
  `(op := subgroup_mul Q) (e := subgroup_one Q) (inv := subgroup_neg Q)` in a `pose
  proof`; `(complement K)` for the `_`; `@filter_meet _ F _ P Q a b`; `pose` the matrix
  first, with `kronecker (R := R)` (2026-11-05).
- `ismodulehom_qm_rec` not typing at an algebra's structure: a quotient of
  an algebra by an ideal has two non-convertible module structures,
  `plus_qm`, `scalar_qm` and `plus_qr`, `scalar_qa`. Prove the instance by
  `Quotient_ind_hprop`, or use `ismodulehom_qr_rec` for a ring homomorphism
  (2026-10-21).
- `Build_IsGroupHom _ _ _ _ g (fun _ _ => idpath)` or
  `GroupExact.isgrouphom_grp_cxfib` inline in an `AbGroupIso`, "cannot
  satisfy constraint" on `subgroup_mul` or `fst (abgroup_op P a a0).1`, or a
  state out of memory: state an instance proved by `constructor; intros x y;
  reflexivity`, or `apply path_sigma_hprop`, and name it (2026-10-22).
- `rewrite` or `generalize` breaking in a file two levels up after removing an import a
  file compiles without, or a statement or body silently changed: the removal can change
  which instance search finds. Without `Hierarchy/OrderedRing`, `fsum` in
  `score_grad_factor` (`MDP/SoftmaxPartial`) found the group through `R_ring` instead of
  `ordered_ring_ring`; without `RealMetric` the distance on `R` in `PicardBounds` became
  `Normed.ismetric_norm_dist`; without HoTT's `Types`, files find `istrunc_forall` where
  they had found `istrunc_arrow`; without `Hierarchy.Orders`, `istrunc_paths` where they had
  found the class field `equivrel_mere`. Convertible, but `rewrite` and `generalize` match
  syntactically. The `.glob` file does not record instances search found, so an unchanged
  `.glob` proves nothing. Compare instead, before and after, copies of the file with its
  original import lines and then `Set Printing All. Print All.` appended, plus `Print` of
  each name it lists (it gives types only), each compiled against a tree whose
  dependencies already carry their own change; without the original import lines a name
  from a module no longer imported prints qualified (`Iso.Iso`), a difference only of
  printing. Or run `Search _ inside M.` under `Set Printing All` in `rocq repl` beside the
  built tree, with `Print M.d` for each defined `d`; or, for a scratch module, `Print
  Module` under `Set Printing All` from a second file. In section 23, 7 of 301 imports each
  removable alone changed a statement this way (2026-11-17).
- "Could not find an instance for DecidablePaths (X + Unit)" with
  `DecidablePaths X` in context, for `X : Type`: the kernel's `decidablepaths_sum` is
  stated at `Type0`, so search finds nothing for a sum over a type in a higher universe,
  and `maybe X` (a `Definition` of `X + Unit`) hides the sum anyway. Prove a local
  `DecidablePaths (maybe X)` by cases on both sides, ending in `Defined` if an example
  computes through it (2026-11-12).
- `Ring.intdom_zero_product_l` at `R`, "Cannot infer the implicit parameter ... whose type
  is \"Ring.IsIntegralDomain R\" (no type class instance found)": the reals have no
  integral-domain instance. From `n * q = 0` and `0 < n`, multiply by `/ n` with
  `Rinv_l_left _ (Rlt_neq _ hn)` and close with `cring_paths`; for `d * d = 0` use
  `OrderedSquares.square_zero` (2026-11-13).
- A lemma over a decidable field (`KernelNonzero`'s `det_zero_kernel`) applied at `R` to a
  hypothesis `det T = 0` fails with "The term has type `@det ... R_cring ...` while it is expected
  to have type `@det ... (decfield_cring R_decfield) ...`": `det` takes the ring proof, and the two
  proofs are not convertible. Move along `ap (fun r => @det _ R _ _ _ _ _ r n T)` and
  `path_ishprop` (with `Hierarchy/Ring` imported for `ishprop_iscommutativering`), as
  `Measure/LinearSingular`'s `singular_hyperplane` does (2026-11-14).
- `/ 0 = 0` with `Hierarchy/CompleteField` imported elaborates at
  `reals_carrier ?r`, through the projection `reals_inv` of `RealsModel`,
  and then fails against the intended type ("has type ... `@inv R` ...
  while it is expected to have type ... `reals_carrier ?r`"). Annotate a
  numeral, `/ (0 : R) = 0` (2026-11-18).
- A file's statements put in a section over `` `{ExcludedMiddle} `{Univalence} ``
  (the Dedekind-cut reals, Reals/Dedekind): `#[export] Hint` there fails
  with "This command does not support the export attribute in sections",
  and an `Ltac` defined there is gone after `End`, so a later use fails
  with "The reference ... was not found". Close the section around them.
  A `Hint Resolve` of a lemma that takes the two hypotheses is dropped by
  `auto` ("No applicable tactic" from the tactic using the database),
  since its conclusion does not determine them: write
  `Hint Extern 1 (<conclusion pattern>) => simple apply <lemma>`, as
  Reals/Positivity does. On the cuts, a top-level `Arguments c {f X e} _`
  after the section fails with "Flag "rename" expected to rename lem
  into f", since `c` now takes `lem` first: write it inside the section
  as `#[global] Arguments c {f X e} _`, which holds after `End` with the
  hypotheses in front where `c` uses them (Complex/CTriangle). Other
  failures of the trial: a named binder `` `{em : ExcludedMiddle} `` gives
  "has type @P em ua … while it is expected to have type @P lem ua …"
  (drop it for the section's); `Axioms.archimedes`, qualified, is not
  found once `Reals/Axioms` only re-exports `Reals/Dedekind` (write it
  unqualified); `@lemma _ _ inst _ y` shifts once the lemma takes `lem`
  and `ua` (give the instance by name, `(IsMetric0 := inst)`); and a
  `refine` that left a `Decidable (… < …)` goal for `Rle_lt_dec` gets it
  from `lem` by search, leaving no goal for the next tactic
  (Topology/SeqCompact) (2026-11-18).
- Dropping an anonymous `` `{Univalence} `` or `` `{ExcludedMiddle} ``
  binder for the section's named `lem` and `ua` renames the anonymous
  binders after it (`(H1 := m)` gives "Wrong argument name H1 (possible
  names: lem ua X H ...)": write `(H := m)`), and moves the two to the
  front (`@lemma X Y _ _ _ _` gives "The term "X" has type "Type" while
  it is expected to have type "ExcludedMiddle""). Every file that calls
  the lemma so breaks too, in directories not yet in a section: grep
  them for `(H1 := ` and for `@` calls of the moved lemmas, and give
  arguments by name, `(measurable_fst (X := A) (Y := B))`, rather than by
  position, which moves again on the cuts. A file-level
  `#[local] Existing Instance` inside the section is lost where the
  section closes around a `Hint`: put it before `Section Classical`
  (Measure/IndicatorReal). On the cuts, an instance in the context,
  `` `{HasTrChoice 0 nat} ``, is not found for `tonelli_r` ("Could not find
  an instance for "HasTrChoice 0 nat""; its universe differs): give it,
  `(HasTrChoice0 := HasTrChoice0)`, and `pose proof` the `IsMeasure`
  instances first (Measure/LinearChange, IteratedVecOrder,
  IteratedVecSplit); and `exact` of a lemma whose predicate lives at the
  universe of `Rle` fails ("Unable to unify "H (preimage g (ray_e t))""):
  `refine (transport is_measurable _ h)` and `path_subset`
  (Measure/SimpleRep) (2026-11-18).
- `clear - h1 h2` before `linarith` over `R` in a section over
  `ExcludedMiddle` and `Univalence` clears the two hypotheses, and
  `linarith` then finds no `IsOrderedField R`. Keep them, `clear - lem ua
  h1 h2` (Analysis/GeometricInterpolation): a lemma takes a section
  variable only if its proof term uses it, so before the switch it
  still takes neither. Dropping the clear instead ran out of memory
  (2026-11-18).
- On the cuts, `rewrite <- (fsum_zero (X := X))` before `fsum_le`
  fails with "Could not find an instance for ... `Operations.Plus R`,
  `IsCommutativeMonoid0`": the rewrite leaves the sum's instances to
  search, which does not find them for the cuts. `apply fsum_nonneg`
  states it at once (MDP/LinearTDSample). A bare `clear.` in a section
  over `ExcludedMiddle` and `Univalence` clears `lem` and `ua`, and the
  `cring_paths` after it ran out of memory on the cuts: write `clear -
  lem ua` (MDP/PolicyGradient) (2026-11-18).
- "ua is already used" after a file's statements move into `Section
  Classical`: a proof named a hypothesis `lem` or `ua`, now the
  section's variables. Rename it (`hua`, Learning/Rademacher)
  (2026-11-18).
- An `Example ... : P x = Build_HProp (...) := idpath` that fails on the
  cuts of Reals/Dedekind with "cannot unify": the two `Build_HProp`s carry
  different proofs that the order is a proposition (`Rle_ishprop`
  against `preorder_mere ...`), equal only up to a path. Prove it with
  `unfold` of the definitions, then `apply ap, path_ishprop`
  (Differential/DiffeoCube, DiffeoGrid, 2026-11-18).
- A lemma over `R` takes `ExcludedMiddle` it does not need (the audit's
  count, or `Print Assumptions` naming `ExcludedMiddle.LEM`): with an
  `ExcludedMiddle` in context, instance search reached the strictly
  ordered ring and its parts through `archimedean_field_ordered_field
  R_archimedean_field`. `Reals/Structure` cuts that path and gives the
  constructive monoids, group, order laws and `Rle_ishprop` as instances
  of their own, since its first `Hint Cut` leaves no other path to them;
  check with `Set Printing Implicit. Check (lemma : statement).`
  (2026-11-19).
- "Expected a single focused goal but 2 goals are focused" after a
  `rewrite foo` or `apply foo`, the extra goal `Univalence` (or
  "Unable to find an instance for the variables lem, ua"): once a
  declaration of an inner section binds `` `{ua : Univalence} `` itself,
  the closed section puts its section variables first, so `foo` reads
  `forall {A} (p : Pmf A) {ua} ...`; `rewrite` and `apply` leave an
  instance argument that follows an explicit one as a goal. Give the
  explicit argument, `rewrite (foo _)` or `apply (foo p)`, which
  elaborates the term and resolves the instance (2026-11-19, step (35)
  of the gap "The Dedekind cuts as the reals").
  `rewrite !(foo _)` still rewrites at several different `p` (2026-11-19,
  step (39)).
- "Could not find an instance for "Measurable R"" (or "Funext", or
  UNDEFINED EVARS for `lem` and `ua`) at an inner section's `Context`
  line once the classical block is gone, though no identifier of the
  `Context` takes the hypotheses: the instance comes in through an
  implicit argument, as `Measurable R` under `IsMeasurableMap` (from
  `measurable_R`, made a local instance inside the classical block),
  `Funext` under `IsC1DiffeoOn`, or `lem` under `Rdist`, `is_open` or
  `continuity_pt`. A check of the `Context`'s identifiers misses it; the
  build finds it. Move that `Context` with `lem` and `ua`, as the
  exception of the owner's decision of 2026-11-19 (later) allows
  (2026-11-19, step (39) of the gap "The Dedekind cuts as the reals").
- "The term "Ω" has type "Type" while it is expected to have type
  "ExcludedMiddle"" (or an `Open X`/`Measurable R` instance not found)
  at a use `@foo _ _ X ...` written when `foo`'s first arguments were
  `lem` and `ua`: once `foo` lies in an inner section and binds them
  itself, the section variables come first, so the use becomes
  `@foo X ... _ _`. Reorder the leading arguments to `About`'s
  `Arguments` line; a file that many such uses depend on can instead be
  left for a later step (2026-11-19, step (36) of the gap "The Dedekind
  cuts as the reals").
- "Unexpected explicit argument" at a named argument
  `(IsMeasurableMap0 := ...)`, or "The term ... has type
  "IsMeasurableMap ... -> ..." while it is expected to have type
  "?y = ?z"", at a call written `(foo g h) phi`: the parentheses close
  the application, so the instance binder after `phi` is neither inserted
  nor reachable by name. Write `foo g h phi` (Differential/DiffeoIntegral,
  2026-11-19, step (47) of the gap "The Dedekind cuts as the reals").
- A `Local Instance` of a section whose `Context` hypotheses (`hg`,
  `hrho`) moved onto the declarations takes them as explicit arguments,
  and instance search can no longer find it for the declarations after
  it ("Could not find an instance for "IsMeasurableMap ..."", as in
  Measure/IteratedIntegrable). Such a file keeps its `Context` for now
  (2026-11-19, step (47)).
- "Flag "rename" expected to rename lem into c" (or `lem` and `ua` made
  explicit, "The term "nE v" has type "R" while it is expected to have
  type "ExcludedMiddle"") at an `Arguments op_norm {K E F _ _ _ _} nE nF
  A {_} c hc h.` written after the section: once the declaration binds
  `lem` and `ua` itself they come after the section's variables, so the
  list needs `{lem ua}` there, also on a line that ends before them
  (Functional/OperatorNorm, BoundedLinearSpace, 2026-11-19, step (48)).
- The same error, or "The following term contains unresolved implicit
  arguments" at a `Definition` whose body leaves an instance as `_`,
  when a `Local Instance` now takes a moved binder that is not a class
  (`hs : forall k x, F k ...`, `hg : is_cond_exp_pos ...`): in a proof,
  `pose proof (inst hg).` before the step puts it where instance search
  looks; in a term, `let i := inst hg in ...` does the same
  (MDP/ChainCondExp, Statistics/QuantileLaw, Measure/CondExpPosFactor,
  2026-11-19, step (49)). A binder whose type is a class
  (`mg : IsMeasurableMap g`) needs nothing: search fills it from context.
- "UNDEFINED EVARS" listing every class argument of a statement (`lem`,
  `ua`, `IsMeasure0`, `Mult R`, ...) when one instance in it, here the
  `IsLp` of `l2_class (pmeasure P) (Ys n)`, comes from a `Global
  Instance` that now takes moved non-class binders: give that one by
  name in the statement, `l2_class (pmeasure P) (Ys n) (IsLp0 :=
  islp_noise mb hb0 hb1 n)`, and the rest resolve (MDP/DvoretzkyAlphaBeta
  `noise_cond_exp`, 2026-11-19, step (70)).
- "Attempt to save an incomplete proof (the proof term is not
  complete)" at `Qed`, or `cring_paths` failing with "The term "1" has
  type `List.cons ... = List.cons ...`", after `refine (tr (g k; ...))`
  or `refine (g he; ...)` where `g` now binds a moved class binder
  (`` `{IsMeasure0 : !IsMeasure mu} ``): the instance is left a shelved
  evar, and two copies of `g he x` differ in it. Give it by name,
  `lpf_neg_part (IsMeasure0 := IsMeasure0) k`, `tlim (IsMeasure0 :=
  IsMeasure0) (hF := hF) he` (Measure/CondExpOrder, LpTelescope,
  2026-11-19, step (52)).
- "Could not find an instance for `IsCommutativeMonoid plus 0`", or UNDEFINED EVARS for
  `Zero R`, `One R`, `Neg R` and `IsRing R` from `sum_fin_plus` or `ring_distr_r`, in a
  section over only `` `{Funext} ``: the reals' ring instances take `Univalence`. Add
  `` `{ua : Univalence} `` to the section's `Context` (DeepLearning/LinearAttention,
  2026-11-20).
