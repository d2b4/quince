(** A density on the line as a probability measure. For a density [p]
    that is Borel measurable, Lebesgue measure with density [p]
    (WithDensity) is a measure on the Borel sets of total mass [1]: [p]
    times the indicator of [[-n, n)] increases to [p], so by monotone
    convergence the total mass is the limit of the integrals over
    [[-n, n)], which are section 5's integrals (LebesgueRiemann), and
    these tend to the improper integral [1]. Its values are finite, so
    read as reals they give a probability measure [dprob]. The
    expectation under [dprob] of a measurable [g] integrable against it is
    the Lebesgue integral of [g p], and by dominated convergence, with
    [|g p|] dominating the pieces on [[-n, n)], it is the density
    expectation of Density: the improper integral of [g p].

    Original; Folland, *Real Analysis*, sections 2.4 (Theorem 2.28) and
    10.1 (distributions with a density), for the statements.

    Contents:
    1. Pieces on symmetric intervals
    2. A density as a probability measure
    3. The expectation under a density

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Integral ImproperLine.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure ExtendedReal
  ExtendedSup ExtendedSeries Measure LebesgueBorel MeasurableReal MeasurableExtended Integral
  IntegralAdditive
  IntegralScaling Integrable IntegralLinear DominatedConvergence ExtendedIncreasing IndicatorReal
  LebesgueIntervals LebesgueRiemann WithDensity LebesgueHalfLine ExtendedToReal.
From Quince.Probability Require Import ProbabilityMeasure Density LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DensityMeasure.

  Context `{HasTrChoice 0 nat}.

  (** * 1. Pieces on symmetric intervals *)

  Lemma sym_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : - INR n ≤ INR n.
  Proof. pose proof (INR_nonneg n). linarith. Qed.

  Lemma piece_sym_cv `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (x : R)
    : Un_cv (fun n => piece h (- INR n) (INR n) x) (h x).
  Proof.
    intros eps pe. pose proof (archimedes (Rabs x)) as a. strip_truncations.
    destruct a as [N hN]. refine (tr (N; fun n p => _)).
    pose proof (INR_le N n p). pose proof (Rle_abs x). pose proof (Rle_abs (- x)) as q.
    rewrite Rabs_Ropp in q.
    assert (l1 : - INR n ≤ x) by linarith. assert (l2 : x < INR n) by linarith.
    unfold piece. rewrite (rind_in (ico (- INR n) (INR n)) x (l1, l2)).
    unfold Rdist. assert (e : 1 * h x - h x = 0) by cring_paths. rewrite e, Rabs_R0. exact pe.
  Qed.

  Lemma piece_sym_inc `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (hh : forall x, 0 ≤ h x) (n : nat) (x : R)
    : piece h (- INR n) (INR n) x ≤ piece h (- INR (S n)) (INR (S n)) x.
  Proof.
    pose proof (INR_le n (S n) (leq_succ_r (leq_refl n))). unfold piece.
    destruct (LEM (ico (- INR n) (INR n) x) _) as [[l u] | no].
    - assert (l1 : - INR (S n) ≤ x) by linarith. assert (l2 : x < INR (S n)) by linarith.
      rewrite (rind_in _ x (l, u)), (rind_in (ico (- INR (S n)) (INR (S n))) x (l1, l2)).
      exact (Rle_refl _).
    - rewrite (rind_out _ x no). assert (e : 0 * h x = 0) by cring_paths. rewrite e.
      exact (Rmult_le_pos _ _ (rind_nonneg (ico (- INR (S n)) (INR (S n))) x) (hh x)).
  Qed.

  Lemma lebesgue_riemann_sym `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{!IsMeasurableMap h}
    (hi : forall A B, A ≤ B -> Riemann_integrable h A B) (n : nat)
    : RiemannInt h (- INR n) (INR n) (hi _ _ (sym_le n))
      = integral lebesgue (piece h (- INR n) (INR n)).
  Proof. exact (lebesgue_riemann h (locally_bounded_riemann h hi) _ _ _). Qed.

  (** The integrals over [[-n, n)] tend to the improper integral. *)
  Lemma integral_piece_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{!IsMeasurableMap h} (l : R) (hl : is_improper h l)
    : Un_cv (fun n => integral lebesgue (piece h (- INR n) (INR n))) l.
  Proof.
    (* [lebesgue_riemann_sym]'s statement fixes the universes of
       [lebesgue] apart from this one's on the cuts; its proof does not. *)
    refine (Un_cv_ext _ _ _ (fun n => lebesgue_riemann h (locally_bounded_riemann h (fst hl)) _ _ _) _).
    exact (improper_sym_cv h l hl (fun n => fst hl _ _ (sym_le n))).
  Qed.

  (** * 2. A density as a probability measure *)

  Definition dmeasure `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) : (R -> HProp) -> ennreal := with_density lebesgue (dens dd).

  Example dmeasure_at `{lem : ExcludedMiddle} `{ua : Univalence} (dd : Density) (U : R -> HProp)
    : dmeasure dd U = lintegral lebesgue (fun x => of_real (dens dd x * rind U x)) := idpath.

  Global Instance ismeasure_dmeasure `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) `{IsMeasurableMap0 : !IsMeasurableMap (dens dd)} : IsMeasure (dmeasure dd)
    := ismeasure_with_density lebesgue (dens dd).

  Theorem dmeasure_top `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) `{IsMeasurableMap0 : !IsMeasurableMap (dens dd)} : dmeasure dd ⊤ = of_real 1.
  Proof.
    pose (u := fun n x => of_real (piece (dens dd) (- INR n) (INR n) x)).
    pose proof (fun n => measurable_rind (ico (- INR n) (INR n)) (measurable_ico _ _)).
    pose proof (fun n => integrable_piece (dens dd) (locally_bounded_riemann _ (fst (dens_total dd)))
                           (- INR n) (INR n)).
    assert (hp : forall n x, 0 ≤ piece (dens dd) (- INR n) (INR n) x).
    { intros n x. exact (Rmult_le_pos _ _ (rind_nonneg _ x) (dens_nonneg dd x)). }
    assert (e : forall x, of_real (dens dd x * rind ⊤ x) = sup_seq (fun n => u n x)).
    { intros x. rewrite (rind_in ⊤ x tt). refine (_ @ (sup_seq_of_is_sup _ _ _)^).
      2: exact (is_sup_of_real_cv _ (fun n => hp n x)
                  (fun n => piece_sym_inc _ (dens_nonneg dd) n x) _ (piece_sym_cv _ x)).
      apply ap. cring_paths. }
    unfold dmeasure, with_density. rewrite (lintegral_ext lebesgue _ _ e).
    rewrite (lintegral_sup_seq lebesgue u (fun n => _)
               (fun n x => of_real_le _ _ (piece_sym_inc _ (dens_nonneg dd) n x))).
    unfold u.
    rewrite (path_forall _ _ (fun n => lintegral_integral lebesgue _ (hp n))).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _ (fun n => integral_nonneg lebesgue _ (hp n)) _ 1
              (integral_piece_cv _ 1 (dens_total dd))).
    intros n. exact (integral_mono lebesgue _ _ (piece_sym_inc _ (dens_nonneg dd) n)).
  Qed.

  Lemma dmeasure_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) `{IsMeasurableMap0 : !IsMeasurableMap (dens dd)}
      (U : R -> HProp) : dmeasure dd U <> infty.
  Proof.
    refine (finite_le _ _ _ (transport (fun t => t <> infty) (dmeasure_top dd)^ (of_real_ne_infty 1))).
    apply lintegral_mono. intros x. apply of_real_le.
    rewrite (rind_in ⊤ x tt). pose proof (dens_nonneg dd x).
    assert (r : rind U x ≤ 1).
    { unfold rind. destruct (LEM (U x) _); [exact (Rle_refl _) | exact (Rlt_le_incl _ _ Rlt_0_1)]. }
    exact (Rmult_le_compat_l _ _ _ (dens_nonneg dd x) r).
  Qed.

  Definition dprob `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) (U : R -> HProp) : R := to_real (dmeasure dd U).

  Example dprob_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) (U : R -> HProp) : dprob dd U = to_real (dmeasure dd U) := idpath.

  Global Instance isprobabilitymeasure_dprob `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) `{IsMeasurableMap0 : !IsMeasurableMap (dens dd)}
      : IsProbabilityMeasure (dprob dd).
  Proof.
    snapply Build_IsProbabilityMeasure.
    - exact (isfinitemeasure_to_real (dmeasure dd) (dmeasure_finite dd)).
    - exact (ap to_real (dmeasure_top dd) @ to_real_of_real _ (Rlt_le_incl _ _ Rlt_0_1)).
  Qed.

  Lemma pmeasure_dprob `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) `{IsMeasurableMap0 : !IsMeasurableMap (dens dd)}
      : pmeasure (dprob dd) = (dmeasure dd).
  Proof. apply path_forall. intros U. exact (of_real_to_real _ (dmeasure_finite dd U)). Qed.

  (** * 3. The expectation under a density *)

  Theorem expectation_density `{lem : ExcludedMiddle} `{ua : Univalence}
      (dd : Density) `{IsMeasurableMap0 : !IsMeasurableMap (dens dd)}
      (g : R -> R) `{!IsMeasurableMap g}
    `{gi : !IsIntegrable (pmeasure (dprob dd)) g} (m : R) (hm : is_expectation dd g m)
    : expectation (dprob dd) g = m.
  Proof.
    assert (gi' : IsIntegrable (with_density lebesgue (dens dd)) g)
      by exact (transport (fun nu => IsIntegrable nu g) (pmeasure_dprob dd) gi).
    unfold expectation. rewrite (pmeasure_dprob dd). unfold dmeasure.
    rewrite (integral_with_density lebesgue (dens dd) (dens_nonneg dd) g).
    pose proof (integrable_of_with_density lebesgue (dens dd) (dens_nonneg dd) g) as Fi.
    pose (F := fun x => g x * dens dd x).
    pose proof (fun n => measurable_rind (ico (- INR n) (INR n)) (measurable_ico _ _)).
    assert (hb : forall n x, Rabs (piece F (- INR n) (INR n) x) ≤ Rabs (F x)).
    { intros n x. unfold piece. destruct (LEM (ico (- INR n) (INR n) x) _) as [i | no].
      - rewrite (rind_in _ x i). assert (e : 1 * F x = F x) by cring_paths. rewrite e.
        exact (Rle_refl _).
      - rewrite (rind_out _ x no). assert (e : 0 * F x = 0) by cring_paths. rewrite e, Rabs_R0.
        exact (Rabs_pos _). }
    refine (UL_sequence _ _ _ (dominated_convergence lebesgue
                                 (fun n => piece F (- INR n) (INR n)) (fun n => _) F
                                 (piece_sym_cv F) (fun x => Rabs (F x)) hb) _).
    exact (integral_piece_cv F m hm).
  Qed.

End DensityMeasure.
