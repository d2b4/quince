# Pitfalls: Instance search: searches that do not end

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `exact _` for `IsMeasurableMap` past every timeout or out of memory: the search does not
  fail. Met on `/ e w` (no instance covers the reciprocal), `f x * pow (f x) n`, `Rmax (ln c)
  (...)`, a map after `destruct (dec (i = j))`, and a hole of `refine (_, _, _)`. Name the
  pieces: `measurable_real_plus`, `_mult`, `_const`, `_opp`, `_max`,
  `Measure/MeasurableInverse.measurable_real_inv`, after `pose proof` of each factor, with
  `(IsMeasurableMap0 := m1) (IsMeasurableMap1 := m2)`; on a nested product, give every
  instance, and for section variables every implicit argument by name (2026-11-04).
- `rewrite (expectation_scal P c f)` to the timeout, with only `IsIntegrable (pmeasure P) f'`
  and `f'` equal to `f` by unfolding a `pose`: the same search, unfolding without end. Assert
  it first, `assert (IsMeasurableMap f) by (unfold G; exact _)` (2026-11-01).
- A lemma with limit `dprob (normal_density 0 1 Rlt_0_1)` and an `IsProbabilityMeasure Q0`
  argument (`weak_conv_of_close`) past every timeout: the search for `IsMeasurableMap (dens
  ...)` never fails. Add `#[local] Existing Instance measurable_std_normal_density.`
  (2026-11-02).
- `integrable_finite _ _ I` past every timeout, or `ismodulehom_qr_rec _ _ _` against a
  recursor defined as `qr_rec` for minutes: a lemma with `_` for its parameters. Give them,
  `@integrable_finite _ _ _ _ _ _ I`, or the ideal, the map and the vanishing proof. A
  placeholder for a proof that cannot exist, as a bound `0` with `_`, runs to the memory cap
  (2026-10-24).
- `Proof. unfold IsOrientationPreserving. exact _. Qed.` never returning: do not state an
  `IsHProp` by search for `forall i j y, read_dom ... i j y -> 0 < det (read_jacobian ...)`
  (2026-11-05).
- A record of two equations at `prod A B`'s ring structure given as `{| f := path_prod' ...
  |}`, killed at 120 s: `constructor; apply path_prod; cbn`, then one `exact` per component.
  When a compile hangs, try this before suspecting looping instances (2026-10-22).
- `Command got signal KILL` after adding `#[local] Existing Instance` of a definition `Open
  (M * R)` that takes `Open M`: a goal `Open ?X` unifies `?X` with `?M * R` and asks `Open ?M`
  without end. Keep it a definition, and in a section with `M` fixed add `#[local] Hint Extern
  0 (Open (M * R)) => exact open_mcyl : typeclass_instances.` (2026-11-05).
- `rewrite (modulehom_minus C x y)`, or `bl_le nE nF (C - D) v` checked against
  `nF (C v - D v) ≤ ...`, killed at the 2 G cap: `C` a bound variable whose
  `IsBoundedLinear` sits inside a hypothesis (`hC : IsInverseOp nE nF C B'`), so the search
  for `IsModuleHom C` does not end; and the operator `C - D` of `L(E, F)` does not convert
  to the pointwise difference in reasonable time. Put the instance in context first, `pose
  proof (fst (fst hC)) as iC`, and use `BoundedLinearComplete.bl_diff_le`, stated
  pointwise (2026-11-07).
- `IsComplete (norm_dist (prod_norm nE nF))`, or `is_lim_sequence_metric_iff (norm_dist nE)`,
  killed at the memory cap with `IsBanach E nE` and `IsBanach F nF` in context: the search
  for `IsMetric (norm_dist _)` leaves `ismetric_norm_dist`'s scalar ring open and does not
  end. Give the absolute value, `#[local] Instance : IsMetric (norm_dist (prod_norm nE nF))
  := ismetric_norm_dist Rabs (prod_norm nE nF)`, or pass `(ismetric_norm_dist Rabs nE)`
  with `@` (`Functional/ProductBanach`, 2026-11-07).
- `rewrite !(abgroup_minus_interchange ...)` runs without end: each rewrite makes a new
  `(a + b) - (c + d)`. Give the four arguments and rewrite once (2026-11-07).
