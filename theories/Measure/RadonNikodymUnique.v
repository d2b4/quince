(** Uniqueness in the Radon–Nikodym theorem and the Lebesgue
    decomposition. Two non-negative densities [h], [h'] that give the
    same measure, [∫_U h dmu = ∫_U h' dmu] for every measurable [U],
    with [∫ h dmu] finite, are equal [mu]-almost everywhere: both are
    integrable, and integrable functions with the same integral over
    every measurable set agree almost everywhere ([ae_eq_of_sets]). No
    σ-finiteness is needed once the measure they give is finite. For a
    finite [nu], two decompositions [nu = h mu + nu(· ∩ B)] and
    [nu = h' mu + nu(· ∩ B')] with [mu(B) = mu(B') = 0] have the same
    singular part, [nu(U ∩ B) = nu(U ∩ B')]: each equals
    [nu(U ∩ B ∩ B')], since [h mu] and [h' mu] vanish on [mu]-null sets.
    Cancelling the finite singular part leaves [h mu = h' mu], so
    [h = h'] almost everywhere. Axler's proof subtracts the two
    decompositions as signed measures and applies 9.34; here the
    measures stay positive and the cancellation is in [[0, ∞]].
    Example: a density giving the zero measure is zero almost
    everywhere.

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the uniqueness in 9.35, p. 271,
    here for finite positive [nu] and only among decompositions whose
    absolutely continuous part has a density; and the uniqueness of the
    density that Axler states without proof after 9.36, p. 274, here
    for non-negative densities and without σ-finiteness. Axler's 9.34,
    p. 270, is replaced, not proved. Under [Univalence] and
    [ExcludedMiddle].

    Contents:
    1. Densities on null sets and integrability
    2. Uniqueness of the density
    3. Uniqueness of the decomposition
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal IntegralScaling SimpleFunction Measure MeasurableReal Integral Integrable
  AlmostEverywhere IndicatorReal IntegrableSets WithDensity MeasurableExtended.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

Section RadonNikodymUnique.

  (** * 1. Densities on null sets and integrability *)

  Lemma with_density_null `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (h : X -> R) (V : X -> HProp) (mV : is_measurable V) (z : mu V = 0)
    : with_density mu h V = 0.
  Proof.
    unfold with_density.
    refine (lintegral_ae_eq mu _ (fun _ => 0) (Build_ae mu V mV z (fun x nx => _))
            @ lintegral_zero mu).
    rewrite (rind_out V x nx), <- of_real_zero. apply ap. cring_paths.
  Qed.

  Lemma integral_density_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (h : X -> R) (h0 : forall x, 0 ≤ h x) (A : X -> HProp)
    : integral mu (fun x => h x * rind A x) = to_real (with_density mu h A).
  Proof.
    refine (integral_nonneg_eq mu _ (fun x => _)). destruct (LEM (A x) _) as [a | n].
    - rewrite (rind_in A x a). assert (e : h x * 1 = h x) by cring_paths. rewrite e. exact (h0 x).
    - rewrite (rind_out A x n). assert (e : h x * 0 = 0) by cring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma integrable_density `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (h : X -> R) `{!IsMeasurableMap h} (h0 : forall x, 0 ≤ h x)
    (fin : with_density mu h ⊤ <> infty)
    : IsIntegrable mu h.
  Proof.
    split; [exact _ |].
    refine (transport (fun t => t <> infty) _ fin). unfold with_density.
    apply (ap (lintegral mu)). apply path_forall. intros x.
    rewrite (rind_in ⊤ x tt), (Rabs_pos_eq _ (h0 x)). apply ap. cring_paths.
  Qed.

  (** * 2. Uniqueness of the density *)

  Theorem radon_nikodym_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (h h' : X -> R) `{!IsMeasurableMap h} `{!IsMeasurableMap h'}
    (h0 : forall x, 0 ≤ h x) (h0' : forall x, 0 ≤ h' x)
    (e : forall U, is_measurable U -> with_density mu h U = with_density mu h' U)
    (fin : with_density mu h ⊤ <> infty)
    : ae_eq mu h h'.
  Proof.
    pose proof (integrable_density mu h h0 fin).
    pose proof (integrable_density mu h' h0'
                  (transport (fun t => t <> infty) (e ⊤ measurable_top) fin)).
    refine (ae_eq_of_sets mu is_measurable _ (fun U u => u) h h' _ _ (fun A mA => _)).
    rewrite (integral_density_set mu h h0 A), (integral_density_set mu h' h0' A).
    exact (ap to_real (e A mA)).
  Qed.

  (** Two densities of the same finite [nu], as [radon_nikodym] gives
      when [nu ≪ mu], agree almost everywhere. *)
  Corollary radon_nikodym_density_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (nu : (X -> HProp) -> ennreal)
      (hnu : nu ⊤ <> infty) (h h' : X -> R)
    `{!IsMeasurableMap h} `{!IsMeasurableMap h'}
    (h0 : forall x, 0 ≤ h x) (h0' : forall x, 0 ≤ h' x)
    (e : forall U, is_measurable U -> nu U = with_density mu h U)
    (e' : forall U, is_measurable U -> nu U = with_density mu h' U)
    : ae_eq mu h h'.
  Proof.
    refine (radon_nikodym_unique mu h h' h0 h0' (fun U mU => (e U mU)^ @ e' U mU) _).
    rewrite <- (e ⊤ measurable_top). exact hnu.
  Qed.

  (** * 3. Uniqueness of the decomposition *)

  Lemma singular_part_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (nu : (X -> HProp) -> ennreal)
      (B B' : X -> HProp) (mB : is_measurable B) (mB' : is_measurable B')
    (zB : mu B = 0) (zB' : mu B' = 0) (h h' : X -> R)
    (e : forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy)
    (e' : forall U, is_measurable U -> nu U = (with_density mu h' U + nu (U ⊓ B'))%hierarchy)
    (U : X -> HProp) (mU : is_measurable U)
    : nu (U ⊓ B) = nu (U ⊓ B').
  Proof.
    assert (side : forall (C C' : X -> HProp) (mC : is_measurable C) (zC : mu C = 0) (k : X -> R)
      (f : forall V, is_measurable V -> nu V = (with_density mu k V + nu (V ⊓ C'))%hierarchy),
      nu (U ⊓ C) = nu ((U ⊓ C) ⊓ C')).
    { intros C C' mC zC k f. rewrite (f _ (measurable_meet _ _ mU mC)).
      rewrite (with_density_null mu k _ (measurable_meet _ _ mU mC)).
      - exact (ennreal_plus_zero_l _).
      - apply le_zero_eq. rewrite <- zC.
        exact (emeasure_mono mu _ _ (measurable_meet _ _ mU mC) mC (fun x p => snd p)). }
    rewrite (side B B' mB zB h' e'), (side B' B mB' zB' h e). apply ap.
    apply path_subset.
    - intros x [[u b] b']. exact ((u, b'), b).
    - intros x [[u b'] b]. exact ((u, b), b').
  Qed.

  Theorem lebesgue_decomposition_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (nu : (X -> HProp) -> ennreal)
      `{IsMeasure1 : !IsMeasure nu} (hnu : nu ⊤ <> infty) (B B' : X -> HProp)
    (h h' : X -> R) `{!IsMeasurableMap h} `{!IsMeasurableMap h'}
    (mB : is_measurable B) (mB' : is_measurable B') (zB : mu B = 0) (zB' : mu B' = 0)
    (h0 : forall x, 0 ≤ h x) (h0' : forall x, 0 ≤ h' x)
    (e : forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy)
    (e' : forall U, is_measurable U -> nu U = (with_density mu h' U + nu (U ⊓ B'))%hierarchy)
    : ((forall U, is_measurable U -> nu (U ⊓ B) = nu (U ⊓ B')) * ae_eq mu h h')%type.
  Proof.
    pose proof (singular_part_unique mu nu B B' mB mB' zB zB' h h' e e') as s.
    refine (s, _). refine (radon_nikodym_unique mu h h' h0 h0' (fun U mU => _) _).
    - refine (ennreal_plus_cancel_r _ _ (nu (U ⊓ B)) _ _).
      + exact (finite_le _ _ (emeasure_mono nu _ _ (measurable_meet _ _ mU mB) measurable_top
                                (fun x _ => tt)) hnu).
      + rewrite <- (e U mU), (s U mU). exact (e' U mU).
    - refine (finite_le _ _ _ hnu). rewrite (e ⊤ measurable_top). exact (ennreal_le_plus_r _ _).
  Qed.

  (** * 4. Examples *)

  (** A density that gives the zero measure is zero almost everywhere. *)
  Example density_zero_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (h : X -> R) `{!IsMeasurableMap h} (h0 : forall x, 0 ≤ h x)
    (z : forall U, is_measurable U -> with_density mu h U = 0)
    : ae_eq mu h (fun _ => 0).
  Proof.
    assert (z0 : forall U, with_density mu (fun _ => 0) U = 0).
    { intros U. unfold with_density.
      refine (ap (lintegral mu) (path_forall _ _ (fun x => _)) @ lintegral_zero mu).
      cbn beta. rewrite <- of_real_zero. apply ap. cring_paths. }
    refine (radon_nikodym_unique mu h (fun _ => 0) h0 (fun _ => Rle_refl 0)
              (fun U mU => z U mU @ (z0 U)^) _).
    rewrite (z ⊤ measurable_top). exact (fun e => inl_ne_inr _ _ e).
  Qed.

End RadonNikodymUnique.
