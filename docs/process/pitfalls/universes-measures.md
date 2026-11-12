# Pitfalls: Universes: measures and σ-algebras

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- A change of variables over a binder `w` (`integral_translate`, `integral_dilate`, and so
  `integral_kernel_shift`) and dominated convergence on its other side, "The term X has type T
  while it is expected to have type T", at `IsMeasurableMap w`: the two want `w` measurable at
  levels that one `IsIntegrable lebesgue w` cannot give, however it is relevelled through
  `integrable_translate 0`. Take the integrand's measurability as a hypothesis of the
  dominated-convergence lemma and supply it from an integrability lemma for the changed integrand,
  as `bounded_near_cv` and `integrable_shift` do (2026-11-06).
- A lemma with `` `{HasTrChoice 0 nat} `` in the section `Context`, and a level such as
  `File.118` in a chain "Cannot enforce u = v because v < File.118 < u": the binder is rigid for the
  section. Give each lemma its own binder (2026-11-06).
- "Cannot infer the implicit parameter HasTrChoice0", with the one binder in the environment: pass
  `(HasTrChoice0 := choice_relevel (ch := HasTrChoice0))`. Where two uses still clash on one
  `integral`, prove a `Local` lemma with two binders and instantiate both with `choice_relevel`, as
  `Fourier/InversionAE`'s `fourier_inversion_aux`. `pose proof` shows the instance a `refine` hides
  (2026-11-06).
- A measurable-map fact on `R * R` built from `h` and a section integral of `h` through
  `lintegral_pushforward`, together in one proof, "Found no subterm matching lintegral" at
  `rewrite (lintegral_ext ...)`, or an `exact` that does not end: their levels of `h` differ. Take
  each fact as a hypothesis of a small lemma and pass `integrable_lift h IsIntegrable0` at each
  use, as `Fourier/GaussL1`'s `integrable_sheared_gen` does. `integrable_lift` dilates by `-1`
  twice; relevelling through `integrable_translate 0` did not help. The same file has
  `integral_relevel`, used with `^`, and `Un_cv_relevel` (2026-11-06).
- `integral_relevel` wants measurability strictly above both of its integrals, and `integrable_lift`
  only lowers, so relevelling an integral needs a hypothesis from higher up than the integrals
  around it. If two facts disagree only inside an integrand, do not relevel: leave the inner term
  abstract in the lemma (`S` in `Fourier/GaussL2`'s `pairing_cv`, `SR`, `SI` in
  `Fourier/PlancherelLimit`'s `plancherel_damped_abs`), so that the outer integral's levels do not
  meet the inner term's, and join two inner instances through a common form (two uses of
  `smooth_re_average`, one with `^`). `Fourier/GaussL2`'s `choice_lift` frees a `HasTrChoice` from
  the binder's level when `choice_relevel` is too tight (2026-11-06).
- To find the clash in "has type T while expected T": compile a truncated copy to a `pose proof` of
  the term, with `Set Printing Universes`, `Show` and `Show Universes`; merge the two statements'
  levels position by position, one pair at a time, over the printed constraints, until a strict
  cycle appears. The pair that closes it names the instance to leave abstract (2026-11-06).
- `integral`, `IsLp`, `IsMeasurableMap` have the level of sets at position 4. `integral_relevel`
  keeps it; `integral_dilate` raises it, so `integral_lower` (dilate at 1) hops it, twice when the
  order needs it. `integrable_lift` and `islp_cutoff` only lower it, and go below the `k` of
  `measurable_R` (its position 4) (2026-11-06).
- A closed `Local Lemma` that lowers an `IsLp` merged the levels of its two hypotheses, and the
  lowering could not then be used on a record's fields. The same term as a `Local Notation` kept
  them apart (`islp_lower` in `Fourier/PlancherelL2`). A level with only lower bounds is fixed at
  them when a definition closes, so a `ch : HasTrChoice 0 nat` passed on directly can be too low
  later: pass `choice_lift (ch := ch)`. In a statement, `let _ : HasTrChoice 0 nat := choice_lift
  (ch := ch) in` makes instance search take the lifted one (2026-11-06).
- Terms under `a.1` for `a` in a `Σ` type carry the levels of that type: destruct `a` first when a
  lemma's level clashes (2026-11-06).

- Two `integral (lebesgue_vec n)` that print alike, "Unable to unify", from
  `integral_diffeo` and `integral_lebesgue_vec_permute`: one has
  `integral`'s level below a level of `lebesgue_vec`, the other above. A map
  on `Fin n -> R` that a measure is pushed along goes through
  `measurable_vec_map_change`, or an invariance theorem relates two strictly
  ordered instances (`measurable_into_vec` puts its source above its
  target) (2026-11-05).
- `IsMeasurableMap` on `fvec n` rejected for "the same" instance, "Could not
  find an instance", "cannot unify is_measurable@{..}", `IsMeasure
  (lebesgue_vec n)` not found: pass every measurability of a map on `fvec n`
  as `fun B mB => measurable_vec_change n _ (m B mB)`, and every agreement
  of measures as `fun E mE => ... (measurable_vec_change n E mE)`. In a
  chain through `lintegral_agree`, `lintegral_with_density` on `det_measure`
  fails with a type that prints like the goal: state that step as a lemma of
  its own, and apply `SigmaFiniteUnique.restrict_unique` to the two measures
  first in the proof, composing the rest as one path; its `hgen` must come
  through closed boxes, `VecOpenSigma.generated_isopenvec`, since through
  Borel cylinders the π-λ step forbids it ("Cannot enforce u <= v")
  (2026-11-05).
- `IsSigmaAlgebra` is not cumulative. A σ-algebra eliminated into from a
  generated one has its values in exactly the universe that one quantifies
  over, and a measurable map into a generated σ-algebra forces its source
  below it. So one σ-algebra cannot be the target of both `vec_generated`
  and the Borel sets of `R` ("Could not find an instance for IsMeasure", or
  equal printed terms), and an induction on `n` through the product with `R`
  fails ("Cannot enforce u = v because v <= ... < u"). Resize the target
  with `DistSet.resize_hprop` under `ExcludedMiddle` and read it at two
  instances, as `measurable_vec` and `VecBoxUnique.generated_vec_box` do
  (2026-10-24).
- Induction on `n` with `lebesgue_vec n` in its hypothesis, through
  `lintegral_lebesgue_vec_S` or a lemma relating `n.+1` and `n`, "The term X
  has type T while it is expected to have type T": their `lebesgue_vec n`
  sits at instances the hypothesis cannot meet. Unfold `λⁿ⁺¹` as
  `lintegral_pushforward (H1 := measurable_prod) vec_snoc (prod_measure
  (lebesgue_vec n) lebesgue)`, rewrite the integrand in `fst p` and `snd p`,
  apply `tonelli_l`, and build the measurability from `measurable_fst`,
  `measurable_snd`, `measurable_compose` and `measurable_real_mult`, not
  through `vec_snoc`. Prove the successor case first (`2:{ … }`): the base
  case's lemmas fix the universes otherwise (2026-11-02).
- A map `y ↦ Π_{i<n} fᵢ(yᵢ)` or a sum of coordinates on `Fin n -> R`,
  measurable by induction through `vec_init`, through `measurable_real_plus`
  on `Fin n -> R`, or through the product σ-algebra on `(Fin n -> R) * R`:
  each fixes the vector σ-algebra apart from `lebesgue_vec`'s, and the last
  also fixes the Borel universe of its preimages to `R`'s. Use a product or
  sum over `Fin n` of maps on `R` composed with `measurable_vec_coord`, all
  over one source, as `measurable_prod_fin_real`, `measurable_sum_fin_real`
  and `measurable_linear_form` do (2026-11-05).
- `lintegral_pushforward` or `lintegral_scale` on the section measures `t ↦
  λⁿ(E_t)`, in a proof also using `lebesgue_vec_sections`: they are
  measurable (`measurable_section_measure_r`) only below the product's
  universe. Compute the sections pointwise (2026-10-24).
- `IsMeasurableMap` of a map `R → R`, "Cannot enforce u <= v because v < ...
  < u": build it where it is used, by `borel_continuous_R` (target a
  universe above source), not `measurable_real_continuous`, and not one
  hypothesis shared between an independence and an integrability. A
  hypothesis `IsMeasurableMap q` in an `assert` sets source and target
  equal, which no proof from `measurable_real_max` meets (2026-10-21).
- `f` and `f ∘ g` not addable in one `Lᵖ`, for `f`, `g` measurable by
  `borel_continuous_R`: the composite lands a universe up. For a
  homeomorphism such as `x ↦ x - t`, prove the Borel sets closed under it,
  pulling back each `M` in `borel`'s quantifier with `measurable_image g M`
  and checking the open sets, as `measurable_R_translate` does (2026-10-24).
- An induction applying its hypothesis to `h k ∘ g k`:
  `independent_seq_compose` moves independence a universe up. Fix the
  sequence and induct over the maps `h` (2026-10-21).
- `lindeberg_clt` or `lindeberg_clt_weak` refusing `forall m k,
  IsMeasurableMap (F m k)`, "Universe inconsistency", "Unable to satisfy ?H1
  (preimage ...) <= H1 (preimage ...)", when built by `measurable_real_mult`
  or `exact _`: `measurable_compose (f k) g` from the given `hm k` is
  accepted (2026-11-02).
- `continuous_mapping` on `w : weak_conv (fun n => law P (f n)) Q0` with
  `Q0` an arbitrary law, "The term w has type T while it is expected to have
  type T": explicit instances and eta do not help. Prove the step by
  `expectation_law` on each side; `continuous_mapping_rv`, with limit `law P
  f0`, is not affected (2026-11-01).
- `measurable_select`, "Unable to unify" on two `Build_HProp (... = d)`,
  with levels from `measurable_fin_argmax`: pass `measurable_iff _ _
  (measurable_fin_argmax ...) (fun x => (idmap, idmap))` (2026-11-04).
- `measurable_real_const` or `independent_product`, "universe inconsistency",
  on measurability for a generated σ-algebra `G` (`measurable_generated`)
  proved inside a proof, by `assert` or `set (G := ...)`, or at `X`'s
  σ-algebra in a section over `G`, where a fact derived through a map
  measurable for `G` puts the events of `R` above `G`'s universe. State it
  as lemmas of their own, prove the constant by `measurable_iff` with
  `measurable_top` and `measurable_bot`, and give the identity as
  `borel_continuous_R (fun y => y)` in a `simple refine` hole. In the section
  show a preimage is in `G` set by set, and take `X`-measurability as its own
  hypothesis; `exact _` there can give `IsMeasurableMap (fun x => Rmax 0 (r -
  emp x))` at the wrong universe, and `measurable_real_max _ _
  (IsMeasurableMap1 := measurable_real_plus _ _)` is accepted (2026-11-05).
- `cond_exp mu G sG sub` with `G` generated and shown inside `X`'s by
  `generated_least`, "Cannot enforce u = v": the `Lp` is at a lifted
  instance and `lp_class` of an `LpFun` on `X` does not typecheck. Abstract
  `G` in a section fails the same way once proofs fix it. For a statement
  about expectations on `X`, condition by hand on the sets of the generated
  σ-algebra, by independence (2026-10-31).
- `integral_agree`, "universe inconsistency" on `is_measurable`, on two laws
  proved equal with `measure_unique_pi`, which reads the generated σ-algebra
  a universe up: use `measure_unique_choice` under `HasTrChoice 0 nat`
  (2026-10-31).
- `freeze`, or a uniqueness through `prod_measure_unique`, "universe
  inconsistency", on a `Y` reached through a generated σ-algebra
  (`measurable_into_seq`, `measurable_pair`), which sits one universe above
  where the induction lands, or on a past `W` measured for a generated
  σ-algebra while `φ ∘ (W, f j)` is measured for `X`'s own. Run the
  uniqueness on the intersection of the two, `prod_measure_unique_sub` as in
  `Freezing.law_measurable`, and integrate with `fubini_l` only. Take
  integrability from an equal function measured another way, and to compare
  two integrals freeze their nonnegative difference and use
  `expectation_nonneg`, which needs no measurability (2026-10-23).
- `measurable_param_integral`, a measure used only to run Fubini, still sets
  universes: the law of a map from `X` as first factor ties that σ-algebra
  to `X`'s. The conclusion does not mention the measure, so pass a point
  mass, `pmeasure (dirac y0)`. Route composites through one shape, as a `g`
  on sequences composed from `X` and from a product set cannot be both
  (2026-10-23).
- A dilation of the `[0, ∞]` integral, "Could not find an instance for
  IsMeasurableMap fX", "Cannot enforce u <= v because v < u", or identical
  printed types later on: `∫ g(c x) dx = |c⁻¹| ∫ g` puts the left integral's
  σ-algebra strictly below the right's, and
  `IntegralDilate.lintegral_undilate`, `∫ g = |c| ∫ g(c x) dx`, is the form
  the density files accept. One `IsMeasurableMap fX` on `R` for both
  `lintegral_undilate` and Tonelli with `(v, w) ↦ fX (v * w)` closes a cycle,
  and so does a Borel `B` read through `measurable_snd`: take the composite
  measurable as its own hypothesis, read `B` through `x ↦ 1 * x`, and state
  the two steps as lemmas outside the section (2026-11-05).
- `quotient_density`'s law for the denominator refusing `gamma_law_div`'s
  law of `Y/c`, "Unable to unify" on `with_density` and `gamma_dens`, in
  every context tried: the clash is in the two lemmas' constraints. Rescale
  only the numerator, `(Y₁/m)/(Y₂/n) = (Y₁/(m/n))/Y₂`, which holds
  everywhere since `/0 = 0` (2026-11-04).
- `matrix_apply A x` has type `fvec n`, and a σ-algebra on `Fin n -> R` is
  not found for it: annotate `(fun x : Fin n -> R => (matrix_apply A x : Fin
  n -> R))` (2026-10-24).
- `measure_vec_unique` with `rho` left to search takes `rho := lebesgue_vec
  n`: pass it (2026-10-24).
- `measurable_compose f g` takes the measurability as implicit instances,
  not arguments; `pose proof` a non-instance such as `measurable_fst` first.
  Unifying `g o f` against a lambda can otherwise run to the memory cap
  (2026-10-24).
