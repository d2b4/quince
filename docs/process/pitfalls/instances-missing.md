# Pitfalls: Instance search: missing or wrong instances

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one. Traps that come from the reals being
Dedekind cuts, whose structure takes `ExcludedMiddle` and `Univalence`,
are in [instances-cuts.md](instances-cuts.md).

- "Could not find an instance", "Cannot infer the implicit parameter", "UNDEFINED
  EVARS", a leftover `IsHProp` goal or "2 goals are focused", when the instance's file is
  not imported. Coq-HoTT sets `Loose Hint Behavior "Strict"`: an instance or `::` field,
  global or not, is used only in a file that imports, not merely requires, its file
  (owner, 2026-11-20, late evening). The message does not name the module, may name the
  first stuck argument rather than the class that failed, and lists every instance
  argument of the term when one is missing (a missing `Plus Int` beside a missing `Le
  Int`); `rocq_start` with a wider preamble hides it. After splitting a file or moving an
  instance down, a grep for the moved names misses the files that use its instances and
  `#[export] Hint`s through search: build, and add the import where the build names a
  missing instance. Known cases: `FiniteType.Finite (Fin n)` at `open_metric sup_dist`
  needs `Combinatorics/FiniteTypes`; `IsMeasurableMap (fun x => f x - g x)` needs
  `Measure/MeasurableReal`, or `Measure/IntegralTranslate` for `x ↦ x - t`;
  `IsMeasurableMap (fun x => of_real (g x))` needs `Measure/MeasurableExtended`;
  `mu ⊤` or `⊥`, "UNDEFINED EVARS: ?X==[...] |- Top (R -> HProp)", needs
  `Hierarchy/Subsets`, which `Measure/` files load but do not re-export; group lemmas at
  `R` or `Int` need `Monoid` (and `Ring` at `R`); `Le Int` is `Numbers/IntOrder`'s;
  `Example`s at `Type` needing `HasEquivs Type` need `WildUniverse`; `Is1Cat Type` (so
  `Fun11 Type _`, `Is1Functor` from `Type`, `opyon_0gpd` at a type), "Could not find an
  instance for Hom Type", needs `Categories/WildStrong` beside `WildUniverse`;
  `srapply Quotient_ind_hprop` on a polynomial, a second goal `forall x, IsHProp (...)`,
  needs `IsHSet R` through `Hierarchy/Monoid` (for `IsMonicDeg`, `unfold` it first and
  import `Types`, since search does not see through it to the product); `pcoeff P n` at
  `P : poly (R := C)`, "Cannot infer the implicit parameter H1 of pcoeff", needs
  `Hierarchy.Ring` for `IsRing C`, not only `Field`; `refine (issmoothon_fsum U oU _ _)`,
  "2 goals are focused", needs `Hierarchy.Monoid` and `Combinatorics` `FiniteType`,
  `FiniteTypes`, `FiniteClosure`; an `Example` on the trivial monoid, "Could not find an
  instance for \"IsMonoid (unit_name (unit_name tt)) tt\"", needs `Hierarchy/Group`
  (`isgroup_unit` through `group_monoid`); `ismetric_norm_dist Rabs nE`, or a `Context`
  with `IsBanachAlgebra A Cmod nrm`, reporting `Plus C`, `IsRing C`, `IsAbsValue Rabs`
  and even `ExcludedMiddle` missing, needs `Functional/NormedInstances` (and
  `Reals/Structure` for `R_ring`). `Reals/Axioms` and `Numbers/RationalsOrderedField`
  export `R`'s and `Q`'s (2026-11-21).
- "Could not find an instance", "Cannot infer the implicit parameter", "Unable to
  satisfy the following constraints", or `rewrite` saying "2 goals are focused", the
  import being there and the instance in context, local, a `Definition`, or a hypothesis
  search does not see: add `#[local] Existing Instance`, or pass it by name. Cases:
  `IsNormed (fvec n) (inner_norm dot)`, reported as missing `Plus R`, `IsRing R` and the
  rest while `isnormed_inner dot` typechecks: `#[local] Instance isnormed_V : IsNormed V
  nV := isnormed_inner dot.`; `npow_mult_distrib` at `C`: `CRoot.C_mult_commonoid`,
  local to `CRoot` and `ComplexExp`; `sum_range_add` at `C`, no `IsSemiRing C`:
  `CPolySum.C_sum_shift` takes off the first term without it; `fold_range_add` over a
  product of reals: `(IsMonoid0 := R_mult_monoid)`; `IsSigmaAlgebra R` after a lemma over
  the reals was generalised to `` `{IsSigmaAlgebra Z} ``: beside `#[local] Existing
  Instance measurable_R` a caller also needs `issigmaalgebra_R`; `sum_range_zeros` and its
  neighbours over `IsOrderedField F`, a shelved `IsSemiRing F` goal or "Expected a single
  focused goal": `issemiring_isring` is a `Definition`, add it as a local instance;
  `HasTrChoice 0 nat` from `exact (independent_group_map ...)`: `refine` with `_` and
  `exact HasTrChoice0`; `const_approximation` at `Cut`: `@const_approximation Cut _
  ispremetric_cr a`; a section's `` `{!IsLp rho 2 g} `` with `rho` a local notation:
  bind it by name and pass `(IsLp1 := lg)` or `(IsIntegrable0 := i)`; `rewrite
  inner_norm_zero` with `isinnerproduct_dot` local: `rewrite (inner_norm_zero dot)`;
  `fderiv_mult_bilinear`, "Cannot infer the implicit parameter IsNormed3", with families
  of instances `hV : forall i, IsNormedModule (V i) Rabs (nV i)` reverted and
  reintroduced for an induction: `(IsNormed1 := hV (inr tt)) (IsNormed2 := hW)
  (IsNormed3 := hD)`, and the `IsBilinear` argument too; `modelchart_left x u`,
  "?IsModelChart", with `c : IsChart Uc phi psi Vc` in context: `IsChart` is a
  definition, not a class, so `modelchart_left (IsModelChart := c) x u`, and a `{c :
  !IsChart ...}` binder takes `(c := atlas_chart i)`; `IsHProp (P.1 x)` or `IsSubgroup op
  e inv P.1` with `P : {P : A -> Type & IsSubgroup op e inv P}`: `pose proof P.2` gives a
  beta-redex search does not use, so `destruct P as [P iP]; cbn in iP`, or
  `@issubgroup_intersection _ _ _ _ P.1 Q.1 P.2 Q.2`. `/ 1 = 1` is
  `DecField.decfield_inv_one`; `Rinv_1` does not exist (2026-11-20).
- `modulehom_plus (A t) (hA t)` fails, "has type IsModuleHom (A t) while it is expected
  to have type V": the `IsModuleHom` argument of `modulehom_plus`, `modulehom_scalar`,
  `isgrouphom_modulehom` and `grouphom_inv` is implicit. For `hA : forall t, IsModuleHom
  (A t)`, `pose proof (hA t)` first, then `rewrite (modulehom_plus (A t))` (2026-11-07).
- `exact _`, or a class field with its structure left to search, silently taking the
  first instance found, or "The term has type @C X M' ... while it is expected to have
  type @C X HM ...": a section's hypothesis, or an instance with no premises or with
  premises of its own class, matches every such goal. `exact _` for `IsHSet` using
  `setalg_hprop` makes the lemma take `IsSetAlgebra` as an argument: `About` shows it,
  and the lemma goes in a section without the class. `measure_nonneg _ mU`: declare a sum
  or zero measure as a definition, or give `(mu := P)`. A second σ-algebra `(M' :
  Measurable X)` beside the context's is taken for every implicit `is_measurable`,
  `measurable_completion mu E` and `ae`: bind it as `(M' : (X -> HProp) -> Type)`, not a
  class, write `@IsSigmaAlgebra X M'`, `@IsMeasure X M' nu`, and give `@measurable_hprop
  X M' _ E` before `strip_truncations`. A `#[local] Instance : IsTopology space :=
  istopology_sub A` has `open_sub A` as its `Open`, so terms mix it with the global one
  and print alike: state it as `@IsTopology space (open_boundary_space Uc phi)`
  (2026-11-14).
- Class arguments left as evars or fixed wrongly, because search runs before
  unification has fixed them: goals `IsGroup ?op ?e ?inv` from `generated_rec` or a lemma
  over a group action at `subgroup_act Q act`; "Cannot infer the implicit parameter
  IsSmoothAtlas of atlas_chart" from `modelchart_open_image (IsModelChart := atlas_chart
  j) _ cl`, whose `_` is solved only by unfolding `closed`; a long `Unable to unify` from
  `filter_meet _ _` or `filter_imply` at a hypothesis `filter_image f F P`; `cring_paths`
  failing about unequal lists after a `refine` with `kronecker`'s `Zero` and `One` left
  evars; `rewrite group_inv_unit`, "Could not find an instance for IsGroup ?op (- 0)";
  goals `IsHilbert V ip` and `IsBoundedLinear ...` with `?Zero` and `?Scalar` left by a
  `refine` whose explicit arguments never mention them, which `exact _` then closes. Name
  the arguments: `(op := plus) (e := zero) (inv := neg)`, or `(op := subgroup_mul Q) (e
  := subgroup_one Q) (inv := subgroup_neg Q)` in a `pose proof`; `(complement K)` for the
  `_`; `@filter_meet _ F _ P Q a b`; `pose` the matrix first, with `kronecker (R := R)`
  (2026-11-20).
- "Could not find an instance for `IsMonoid plus (scalar t h)`" (or `(- (L h * t))`) from
  `rewrite monoid_unit_r` in a normed space `E`: the pattern `_ + ?unit` unifies with the
  first sum it meets, in `R` or in `E`, before search runs. Rewrite with a named path,
  `assert (y0 : y + 0 = y) by exact (monoid_unit_r y)` (2026-11-07).
- A structure, or the proof inside one, with two non-convertible forms, so a lemma will
  not apply: "The term has type `@det ... R_cring ...` while it is expected to have type
  `@det ... (decfield_cring R_decfield) ...`" for a lemma over a decidable field at `R`
  (`det` takes the ring proof): move along `ap (fun r => @det _ R _ _ _ _ _ r n T)` and
  `path_ishprop` (with `Hierarchy/Ring` imported for `ishprop_iscommutativering`); at `C`
  for `eval` and `pfrac_den` from a lemma over `IsDecField`: `pose proof (lemma (K := C)
  ...)`, then `rewrite C_decfield_cring in` it, since checking `idpath` against the other
  proof timed out. `ismodulehom_qm_rec` not typing at an algebra's structure: a quotient
  of an algebra by an ideal has two module structures, `plus_qm`, `scalar_qm` and
  `plus_qr`, `scalar_qa`; prove the instance by `Quotient_ind_hprop`, or use
  `ismodulehom_qr_rec` for a ring homomorphism (2026-11-20).
- `rewrite` or `generalize` breaking in a file two levels up after removing an import a
  file compiles without, or a statement or body silently changed: the removal can change
  which instance search finds. Without `Hierarchy/OrderedRing`, an `fsum` found the group
  through `R_ring` instead of `ordered_ring_ring`; without `RealMetric` the distance on
  `R` became `Normed.ismetric_norm_dist`; without HoTT's `Types`, files find
  `istrunc_forall` where they had found `istrunc_arrow`; without `Hierarchy.Orders`,
  `istrunc_paths` where they had found the class field `equivrel_mere`. Convertible, but
  `rewrite` and `generalize` match syntactically, and the `.glob` file does not record
  instances search found. Compare the module's printing before and after, under `Set
  Printing All`: `scripts/print_modules.py`, as `scripts/prune_imports.py` does; or
  `Search _ inside M.` in `rocq repl` beside the built tree with `Print M.d` for each
  defined `d`. In section 23, 7 of 301 imports each removable alone changed a statement
  this way (2026-11-17).
- `update U k V` at a constant family has type `forall j, (fun _ => R) j`, "Could not find
  an instance for "Measurable (forall j : nat, (fun _ : nat => R) j)"", and `apply
  update_other` fails to unify. Cast `(update (fst p) k (snd p) : nat -> R)`, and give the
  family, `apply (update_other (fun _ => R))` (2026-10-31).
- `rewrite multilinear_plus` or `multilinear_scalar`, no subterm `a (update _ _ (_ +
  _))`: the goal's `+` on `V` is the section's and the lemma's the family's at `i`. Write
  `pose proof (@multilinear_plus R k (fun _ => V) _ _ R _ _ a _ v i y z)` and rewrite
  with it (2026-11-05).
- `+` between `Q` terms elaborating at `Qpos`, after a `Plus Qpos` instance: `Qpos` has
  no operation instances, and its sum is `qpos_plus` (2026-10-22).
- `` `{Recip A} `` adding two hidden arguments: a class binder whose class has class
  parameters generalizes fresh copies. Write `` `{!Recip A} `` (2026-10-21).
- `Build_IsGroupHom _ _ _ _ g (fun _ _ => idpath)` or `GroupExact.isgrouphom_grp_cxfib`
  inline in an `AbGroupIso`, "cannot satisfy constraint" on `subgroup_mul` or `fst
  (abgroup_op P a a0).1`, or a state out of memory: state an instance proved by
  `constructor; intros x y; reflexivity`, or `apply path_sigma_hprop`, and name it
  (2026-10-22).
- "Could not find an instance for DecidablePaths (X + Unit)" with `DecidablePaths X` in
  context: the kernel's `decidablepaths_sum` is stated at `Type0`, so search finds
  nothing for a sum over a type in a higher universe, and `maybe X` (a `Definition` of `X
  + Unit`) hides the sum anyway. Prove a local `DecidablePaths (maybe X)` by cases,
  ending in `Defined` if an example computes through it (2026-11-12).
- `Ring.intdom_zero_product_l` at `R`, "Cannot infer the implicit parameter ... whose type
  is \"Ring.IsIntegralDomain R\"": the reals have no integral-domain instance. From `n * q
  = 0` and `0 < n`, multiply by `/ n` with `Rinv_l_left _ (Rlt_neq _ hn)` and close with
  `cring_paths`; for `d * d = 0` use `OrderedSquares.square_zero` (2026-11-13).
- `/ 0 = 0` with `Hierarchy/CompleteField` imported elaborates at `reals_carrier ?r`,
  through the projection `reals_inv` of `RealsModel`, then fails ("has type ... `@inv R`
  ... while it is expected to have type ... `reals_carrier ?r`"). Annotate a numeral, `/
  (0 : R) = 0` (2026-11-18).
