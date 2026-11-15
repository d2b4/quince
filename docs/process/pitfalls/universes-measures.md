# Pitfalls: Universes: measures and σ-algebras

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

## Diagnosis

- To find the clash in "The term X has type T while it is expected to have type T": compile a
  truncated copy to a `pose proof` of the term, with `Set Printing Universes`, `Show` and `Show
  Universes`; merge the two statements' levels position by position, one pair at a time, over the
  printed constraints, until a strict cycle appears. The pair that closes it names the instance to
  leave abstract (2026-11-06).
- A lemma's level clashes on terms under `a.1` for `a` in a `Σ` type: those terms carry the levels
  of that type. Destruct `a` first (2026-11-06).

## Integrals and choice on `R`

- `integral`, `IsLp` and `IsMeasurableMap` have the level of sets at position 4.
  `integral_relevel` keeps it but wants measurability strictly above both of its integrals;
  `integral_dilate` raises it, so `integral_lower` (dilate at 1) hops it, twice when the order needs
  it; `integrable_lift` (which dilates by `-1` twice) and `islp_cutoff` only lower it, and go below
  the `k` of `measurable_R`. So relevelling an integral needs a hypothesis from higher up than the
  integrals around it, and relevelling through `integrable_translate 0` does not help (2026-11-06).
- One integrable `h` used at two levels in one proof, "The term X has type T while it is expected to
  have type T" at `IsMeasurableMap w`, "Found no subterm matching lintegral" at `rewrite
  (lintegral_ext ...)`, or an `exact` that does not end: a change of variables over a binder `w`
  (`integral_translate`, `integral_dilate`) beside dominated convergence, or a measurable-map fact
  on `R * R` beside a section integral through `lintegral_pushforward`, want `h` at levels one
  `IsIntegrable` cannot give. Take each fact (the integrand's measurability) as a hypothesis of a
  small lemma and supply it at each use from an integrability lemma for the changed integrand or
  `integrable_lift h IsIntegrable0`, as `bounded_near_cv`, `integrable_shift` and `Measure/ShearedPlane`'s
  `integrable_sheared_gen` do (2026-11-06).
- Two facts that disagree only inside an integrand: do not relevel. Leave the inner term abstract in
  the lemma (`S` in `Fourier/GaussL2`'s `pairing_cv`, `SR`, `SI` in `Fourier/PlancherelLimit`'s
  `plancherel_damped_abs`), so that the outer integral's levels do not meet the inner term's, and
  join two inner instances through a common form (two uses of `smooth_re_average`, one with `^`)
  (2026-11-06).
- A closed `Local Lemma` that lowers an `IsLp` merges the levels of its two hypotheses, and the
  lowering cannot then be used on a record's fields. The same term as a `Local Notation` keeps them
  apart (`islp_lower` in `Fourier/PlancherelL2`) (2026-11-06).
- `HasTrChoice 0 nat` at the wrong level. "Cannot enforce u = v because v < File.118 < u", with
  `` `{HasTrChoice 0 nat} `` in the section `Context`: the binder is rigid for the section; give
  each lemma its own. "Cannot infer the implicit parameter HasTrChoice0", with the one binder in
  the environment: pass `(HasTrChoice0 := choice_relevel (ch := HasTrChoice0))`; where two uses
  still clash on one `integral`, prove a `Local` lemma with two binders and instantiate both with
  `choice_relevel`, as `Fourier/InversionAE`'s `fourier_inversion_aux`. A level with only lower
  bounds is fixed at them when a definition closes, so a `ch` passed on directly can be too low
  later, and `choice_relevel` can be too tight: pass `choice_lift (ch := ch)` (`Fourier/GaussL2`);
  in a statement, `let _ : HasTrChoice 0 nat := choice_lift (ch := ch) in` makes instance search
  take the lifted one. `pose proof` shows the instance a `refine` hides (2026-11-06).
- A dilation of the `[0, ∞]` integral, "Could not find an instance for IsMeasurableMap fX", "Cannot
  enforce u <= v because v < u", or identical printed types later on: `∫ g(c x) dx = |c⁻¹| ∫ g`
  puts the left integral's σ-algebra strictly below the right's, and
  `IntegralDilate.lintegral_undilate`, `∫ g = |c| ∫ g(c x) dx`, is the form the density files
  accept. One `IsMeasurableMap fX` on `R` for both `lintegral_undilate` and Tonelli with `(v, w) ↦
  fX (v * w)` closes a cycle, and so does a Borel `B` read through `measurable_snd`: take the
  composite measurable as its own hypothesis, read `B` through `x ↦ 1 * x`, and state the two steps
  as lemmas outside the section (2026-11-05).
- `quotient_density`'s law for the denominator refusing `gamma_law_div`'s law of `Y/c`, "Unable to
  unify" on `with_density` and `gamma_dens`, in every context tried: the clash is in the two
  lemmas' constraints. Rescale only the numerator, `(Y₁/m)/(Y₂/n) = (Y₁/(m/n))/Y₂`, which holds
  everywhere since `/0 = 0` (2026-11-04).

## Measurable maps on `R`

- `IsMeasurableMap` of a map `R → R`, "Cannot enforce u <= v because v < ... < u", or `f` and `f ∘
  g` not addable in one `Lᵖ`: `borel_continuous_R` puts the target a universe above the source, so
  a composite lands a universe up. Build the measurability where it is used, by
  `borel_continuous_R`, not `measurable_real_continuous`, and not as one hypothesis shared between
  an independence and an integrability; an `assert`ed `IsMeasurableMap q` sets source and target
  equal, which no proof from `measurable_real_max` meets. For a homeomorphism such as `x ↦ x - t`,
  prove the Borel sets closed under it, pulling back each `M` in `borel`'s quantifier with
  `measurable_image g M` and checking the open sets, as `measurable_R_translate` does (2026-10-24).
- `measurable_compose f g` takes the measurabilities as implicit instances, not arguments;
  `pose proof` a non-instance such as `measurable_fst` first. Unifying `g o f` against a lambda can
  otherwise run to the memory cap (2026-10-24).
- `lindeberg_clt` or `lindeberg_clt_weak` refusing `forall m k, IsMeasurableMap (F m k)`, "Universe
  inconsistency", "Unable to satisfy ?H1 (preimage ...) <= H1 (preimage ...)", when built by
  `measurable_real_mult` or `exact _`: `measurable_compose (f k) g` from the given `hm k` is
  accepted (2026-11-02).
- An induction applying its hypothesis to `h k ∘ g k`: `independent_seq_compose` moves
  independence a universe up. Fix the sequence and induct over the maps `h` (2026-10-21).
- `continuous_mapping` on `w : weak_conv (fun n => law P (f n)) Q0` with `Q0` an arbitrary law, "The
  term w has type T while it is expected to have type T": explicit instances and eta do not help.
  Prove the step by `expectation_law` on each side; `continuous_mapping_rv`, with limit `law P f0`,
  is not affected (2026-11-01).
- `measurable_select`, "Unable to unify" on two `Build_HProp (... = d)`, with levels from
  `measurable_fin_argmax`: pass `measurable_iff _ _ (measurable_fin_argmax ...) (fun x => (idmap,
  idmap))` (2026-11-04).

## Generated σ-algebras

- `IsSigmaAlgebra` is not cumulative. A σ-algebra eliminated into from a generated one has its
  values in exactly the universe that one quantifies over, and a measurable map into a generated
  σ-algebra forces its source below it. So one σ-algebra cannot be the target of both
  `vec_generated` and the Borel sets of `R` ("Could not find an instance for IsMeasure", or equal
  printed terms), and an induction on `n` through the product with `R` fails ("Cannot enforce u =
  v because v <= ... < u"). Resize the target with `DistSet.resize_hprop` under `ExcludedMiddle`
  and read it at two instances, as `measurable_vec` and `VecBoxUnique.generated_vec_box` do
  (2026-10-24).
- The same trap on one type: a measure on `nat -> A` built by induction through the product with
  `A` (`Probability/SequenceProduct`) fails at `exact` of the hypothesis's `IsMeasure` ("Cannot
  enforce u = v because v <= ... < u"), since the step reads `nat -> A` below the product and the
  conclusion above it. Resize the σ-algebra (`measurable_seq_small`) and convert `IsMeasure`
  itself between instances with a lemma stated outside any section (`ismeasure_seq_change`), on
  both the hypothesis and the goal (2026-11-13).
- `measurable_real_const` or `independent_product`, "universe inconsistency", on measurability for
  a generated σ-algebra `G` (`measurable_generated`) proved inside a proof, by `assert` or `set (G
  := ...)`, or at `X`'s σ-algebra in a section over `G`, where a fact derived through a map
  measurable for `G` puts the events of `R` above `G`'s universe. State it as lemmas of their own,
  prove the constant by `measurable_iff` with `measurable_top` and `measurable_bot`, and give the
  identity as `borel_continuous_R (fun y => y)` in a `simple refine` hole. In the section show a
  preimage is in `G` set by set, and take `X`-measurability as its own hypothesis; `exact _` there
  can give `IsMeasurableMap (fun x => Rmax 0 (r - emp x))` at the wrong universe, and
  `measurable_real_max _ _ (IsMeasurableMap1 := measurable_real_plus _ _)` is accepted
  (2026-11-05).
- `cond_exp mu G sG sub` with `G` generated and shown inside `X`'s by `generated_least`, "Cannot
  enforce u = v": the `Lp` is at a lifted instance and `lp_class` of an `LpFun` on `X` does not
  typecheck. Abstracting `G` in a section fails the same way once proofs fix it. For a statement
  about expectations on `X`, condition by hand on the sets of the generated σ-algebra, by
  independence (2026-10-31).
- A uniqueness of measures through a generated σ-algebra, which it reads a universe up, "universe
  inconsistency": `integral_agree` on two laws proved equal with `measure_unique_pi` (use
  `measure_unique_choice` under `HasTrChoice 0 nat`), or `freeze` and `prod_measure_unique` on a
  `Y` reached through `measurable_into_seq` or `measurable_pair`, or on a past `W` measured for a
  generated σ-algebra while `φ ∘ (W, f j)` is measured for `X`'s own. Run the uniqueness on the
  intersection of the two, `prod_measure_unique_sub` as in `Freezing.law_measurable`, and
  integrate with `fubini_l` only. Take integrability from an equal function measured another way,
  and to compare two integrals freeze their nonnegative difference and use `expectation_nonneg`,
  which needs no measurability (2026-10-31).
- `measurable_param_integral`, a measure used only to run Fubini, still sets universes: the law of
  a map from `X` as first factor ties that σ-algebra to `X`'s. The conclusion does not mention the
  measure, so pass a point mass, `pmeasure (dirac y0)`. Route composites through one shape, as a
  `g` on sequences composed from `X` and from a product set cannot be both (2026-10-23).

## Vectors and `lebesgue_vec`

- A lemma over the completion of `lebesgue_vec n` (`Measure/Completion`) applied with its
  hypotheses given inline as `fun F mF => lebesgue_vec_linear n A B inv F mF`, "Could not find an
  instance for IsMeasure (lebesgue_vec n)", and `rewrite` with `completion_measure_eq` on a
  destructed completed set, "mF has type is_measurable@{..} F while it is expected ...@{..}".
  `refine` the lemma with `_` for those hypotheses, prove them as goals, and pass each `mF`
  through `measurable_vec_change`; state the result outside a section, as
  `Measure/LinearLebesgue` does with `completion_preimage` (2026-11-14).
- The σ-algebra on `fvec n` at two levels: two `integral (lebesgue_vec n)` that print alike,
  "Unable to unify" (from `integral_diffeo` and `integral_lebesgue_vec_permute`), or
  `IsMeasurableMap` on `fvec n` rejected for "the same" instance, "Could not find an instance",
  "cannot unify is_measurable@{..}", `IsMeasure (lebesgue_vec n)` not found. Pass every
  measurability of a map on `fvec n` as `fun B mB => measurable_vec_change n _ (m B mB)`, every
  agreement of measures as `fun E mE => ... (measurable_vec_change n E mE)`, and a map that a
  measure is pushed along through `measurable_vec_map_change`; or relate two strictly ordered
  instances by an invariance theorem (`measurable_into_vec` puts its source above its target). In a
  chain through `lintegral_agree`, `lintegral_with_density` on `det_measure` fails with a type that
  prints like the goal: state that step as a lemma of its own, and apply
  `SigmaFiniteUnique.restrict_unique` to the two measures first in the proof, composing the rest as
  one path; its `hgen` must come through closed boxes, `VecOpenSigma.generated_isopenvec`, since
  through Borel cylinders the π-λ step forbids it ("Cannot enforce u <= v") (2026-11-05).
- Induction on `n` with `lebesgue_vec n` in its hypothesis, through `lintegral_lebesgue_vec_S` or a
  lemma relating `n.+1` and `n`, "The term X has type T while it is expected to have type T": their
  `lebesgue_vec n` sits at instances the hypothesis cannot meet. Unfold `λⁿ⁺¹` as
  `lintegral_pushforward (H1 := measurable_prod) vec_snoc (prod_measure (lebesgue_vec n)
  lebesgue)`, rewrite the integrand in `fst p` and `snd p`, apply `tonelli_l`, and build the
  measurability from `measurable_fst`, `measurable_snd`, `measurable_compose` and
  `measurable_real_mult`, not through `vec_snoc`. Prove the successor case first (`2:{ … }`): the
  base case's lemmas fix the universes otherwise (2026-11-02).
- A map `y ↦ Π_{i<n} fᵢ(yᵢ)` or a sum of coordinates on `Fin n -> R`, measurable by induction
  through `vec_init`, through `measurable_real_plus` on `Fin n -> R`, or through the product
  σ-algebra on `(Fin n -> R) * R`: each fixes the vector σ-algebra apart from `lebesgue_vec`'s, and
  the last also fixes the Borel universe of its preimages to `R`'s. Use a product or sum over `Fin
  n` of maps on `R` composed with `measurable_vec_coord`, all over one source, as
  `measurable_prod_fin_real`, `measurable_sum_fin_real` and `measurable_linear_form` do
  (2026-11-05).
- `lintegral_pushforward` or `lintegral_scale` on the section measures `t ↦ λⁿ(E_t)`, in a proof
  also using `lebesgue_vec_sections`: they are measurable (`measurable_section_measure_r`) only
  below the product's universe. Compute the sections pointwise (2026-10-24).
- `matrix_apply A x` has type `fvec n`, and a σ-algebra on `Fin n -> R` is not found for it:
  annotate `(fun x : Fin n -> R => (matrix_apply A x : Fin n -> R))` (2026-10-24).
- `measure_vec_unique` with `rho` left to search takes `rho := lebesgue_vec n`: pass it
  (2026-10-24).
- A proof that a set of sequences is a cylinder (`Probability/SequenceCylinder`'s
  `seq_cylinder_rect`) built in one file does not fit `seq_infinite_prod_cylinder` in the next:
  `is_seq_cylinder` carries `measurable_seq_small` at a universe instance of its own. Rebuild the
  measurability part with `measurable_seq_small_change` and keep the `reads_below` part
  (2026-11-13).
- `emeasure_bot` or `emeasure_sigma_additive` of a measure on `measurable_generated F`, with the
  σ-algebra left to unification while `measurable_seq_small` is a local instance, ran the compile
  out of memory (status 137). Pass the σ-algebra explicitly:
  `@emeasure_sigma_additive _ (measurable_generated F) _ m U ...` (2026-11-13).
- `measurable_bot`, `measurable_join` and `measurable_complement_of` for sets of sequences, with
  `measurable_seq_small` a local instance and `Measurable A` in context, pick `Measurable A`'s
  instance and fail to unify. Pass `issigmaalgebra_seq_small` explicitly (2026-11-13).
- A `pose proof (measurable_real_plus f g) as mr` passed as `(mr := mr)` to a lemma whose
  instance argument is `IsMeasurableMap (fun x => Re (h x))`, with `Re (h x)` reducing to
  `f x + g x`, fails outside the section that declared the lemma with "cannot satisfy constraint
  `H1 (preimage ...) == H1 (preimage ...)`", though the two maps are convertible. Pass
  `(mr := _)` with `mr` in context: resolution finds it (`Measure/LpComplexOps`, 2026-11-14).
- `generated_least` from one generated σ-algebra into another (`measurable_generated G`) raises
  the universe: the target lives one level above the σ-algebras the source quantifies over. A
  lemma so proved compiles, but a σ-algebra built from it fails with "universe inconsistency:
  Cannot enforce u = v because u < v". Prove the inclusion directly: `intros M s hG` and apply the
  source to the same `M` (`Measure/SectionGenerators`' `measurable_seq_gen_merge`, 2026-11-14).
