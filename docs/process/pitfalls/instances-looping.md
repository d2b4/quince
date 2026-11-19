# Pitfalls: Instance search: searches that do not end

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

A compile killed at the timeout, or with status 137 or `Command got
signal KILL` at the memory cap, is a hang. Before suspecting a looping
search, check the entry on records at a product's structure below.

- `exact _` for `IsMeasurableMap`, or a `rewrite` or lemma that needs one, past every
  timeout or out of memory, where no instance covers the term: the search does not fail. Met
  on `/ e w` (no instance covers the reciprocal), `f x * pow (f x) n`, `Rmax (ln c) (...)`, a
  map after `destruct (dec (i = j))`, a hole of `refine (_, _, _)`, `rewrite
  (expectation_scal P c f)` with only `IsIntegrable (pmeasure P) f'` for `f'` a `pose` of
  `f`, and `weak_conv_of_close` with limit `dprob (normal_density 0 1 Rlt_0_1)`. Name the
  pieces: `measurable_real_plus`, `_mult`, `_const`, `_opp`, `_max`,
  `Measure/MeasurableInverse.measurable_real_inv`, after `pose proof` of each factor, with
  `(IsMeasurableMap0 := m1) (IsMeasurableMap1 := m2)`; on a nested product, give every
  instance, and for section variables every implicit argument by name. Assert the instance
  for a `pose` first, `assert (IsMeasurableMap f) by (unfold G; exact _)`; for the normal
  density, `#[local] Existing Instance measurable_std_normal_density.` (2026-11-04).
- A search with an unknown left open, killed at the memory cap or past every timeout: each
  answer asks the same question again.
  - A lemma given `_` for its parameters: `integrable_finite _ _ I`, or `ismodulehom_qr_rec
    _ _ _` against a recursor defined as `qr_rec`. Give them, `@integrable_finite _ _ _ _ _
    _ I`, or the ideal, the map and the vanishing proof. A placeholder for a proof that
    cannot exist, as a bound `0` with `_`, runs to the memory cap (2026-10-24).
  - An instance whose premise leaves a variable open. After `#[local] Existing Instance` of
    a definition `Open (M * R)` that takes `Open M`, a goal `Open ?X` unifies `?X` with `?M *
    R` and asks `Open ?M` without end: keep it a definition, and in a section with `M` fixed
    add `#[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.`
  - `IsComplete (norm_dist (prod_norm nE nF))` or `is_lim_sequence_metric_iff (norm_dist
    nE)` with `IsBanach E nE` and `IsBanach F nF` in context: the search for `IsMetric
    (norm_dist _)` leaves `ismetric_norm_dist`'s scalar ring open. Give the absolute value,
    `#[local] Instance : IsMetric (norm_dist (prod_norm nE nF)) := ismetric_norm_dist Rabs
    (prod_norm nE nF)`, or pass `(ismetric_norm_dist Rabs nE)` with `@` (2026-11-07).
- `rewrite (modulehom_minus C x y)`, or `bl_le nE nF (C - D) v` checked against
  `nF (C v - D v) ≤ ...`, killed at the 2 G cap, where `C` is a bound variable whose
  `IsBoundedLinear` sits inside a hypothesis (`hC : IsInverseOp nE nF C B'`): the search
  for `IsModuleHom C` does not end, and the operator `C - D` of `L(E, F)` does not convert
  to the pointwise difference in reasonable time. Put the instance in context first, `pose
  proof (fst (fst hC)) as iC`, and use `BoundedLinearComplete.bl_diff_le`, stated
  pointwise (2026-11-07).
- `Proof. unfold IsOrientationPreserving. exact _. Qed.` never returning: do not state an
  `IsHProp` by search for `forall i j y, read_dom ... i j y -> 0 < det (read_jacobian ...)`;
  prove it (2026-11-05).
- `exact _` for `IsModuleHom` on a tensor product, or a `refine` of `tensor_hom_ext` on a
  composite such as `fun x => tensor_swap (tensor_map f g x)`: seconds per goal (4 s for
  `IsModuleHom tensor_swap` alone) and past every timeout on three-map composites, once
  `Tensor/TensorUnit` is imported, while `TensorFunctor` alone answers in milliseconds.
  The unifier unfolds the tensor maps and the quotient modules under them while trying
  instances whose head is a λ-term or a transparent map (`ismodulehom_bilinear_l`'s
  `fun u => f u w`, `tensor_unit_r`). `Local Typeclasses Opaque` on the tensor maps, and a
  composite's instance built by `notypeclasses refine (ismodulehom_compose f g)` with the
  structure instances solved before the homomorphism ones: `Tensor/TensorNatural`'s
  `modhom` and `by_ext` (2026-11-14).
- `rewrite !(abgroup_minus_interchange ...)` running without end, or `rewrite
  !tensor_map_tmul` taking 28 s: a repeated rewrite of a lemma whose arguments are left to
  unification. Each `abgroup_minus_interchange` rewrite makes a new `(a + b) - (c + d)`, and
  each `tensor_map_tmul` match unfolds the tensor maps. Give the arguments and rewrite once
  per occurrence (2026-11-14).
- Killed at 120 s on a record of two equations at `prod A B`'s ring structure given as
  `{| f := path_prod' ... |}`: not a looping search. `constructor; apply path_prod; cbn`,
  then one `exact` per component (2026-10-22).
- On the cuts of Reals/Dedekind, instance search for `IsMeasurableMap (fun w
  => - D n w)`, `D` a `set` local definition, ran out of memory, with the
  operations opaque. Give the instance: `(IsMeasurableMap0 :=
  measurable_real_opp (D n) (IsMeasurableMap0 := mD n))`
  (Statistics/MLENormal, 2026-11-18).
- On the cuts, `unfold beta_dens. exact _.` and `unfold gamma_dens.
  exact _.` for `IsMeasurableMap (fun x => c * f x)`, with `c` a quotient
  by `beta a b ha hb` or `gamma a ha`, ran out of 2 GB; under the axioms
  they took no time. Give the instance: `exact (measurable_real_scal _
  _)` (Statistics/BetaLaw and GammaLaw, 2026-11-18).
- A `_` left for a `Local Instance` that now takes a moved binder that
  is not a class (`gc : forall i y y', ...`) can run out of memory
  instead of failing: `@measurable_compose ... (measurable_past k) _`
  in Probability/DoobProcess `measurable_doob_sigma` used 2 GB once
  `measurable_doob_at` took `mg gc`. Give the instance by name,
  `(measurable_doob_at mg gc k)` (2026-11-19, step (51)).
