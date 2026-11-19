(** Measures with a density. For a measure [mu] on [X] and a measurable
    [d : X -> R] with [d ≥ 0], [with_density mu d] gives a subset [U] the
    integral of [d] times its indicator. It is a measure: on a disjoint
    union the partial sums of the indicators increase to the indicator of
    the union, so by monotone convergence and additivity of the integral
    its value is the sum of the values on the pieces. Integrating a
    representation against it is integrating [d] times its value against
    [mu], so by the simple approximants and monotone convergence on both
    sides [∫ g d(d mu) = ∫ d g dmu] for measurable [g : X -> [0, ∞]];
    hence [g : X -> R] is integrable against [d mu] exactly when [g d] is
    against [mu], with the same integral.

    Original; Folland, *Real Analysis*, section 2.2 (Exercise 2.14, the
    measure [U ↦ ∫_U f dmu] and [∫ g d(f mu) = ∫ g f dmu]), for the
    statements.

    Contents:
    1. The measure with a density
    2. Integrals against a measure with a density

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Orders RangeSum
  HPropLattice CompleteLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  FiniteMeasure ExtendedReal ExtendedSup ExtendedSeries ExtendedScaling Measure
  MeasurableReal MeasurableExtended SimpleFunction SimpleApproximation SimpleIntegral
  SimpleRep SimpleStandard Integral IntegralAdditive IntegralScaling Integrable
  IndicatorReal ExtendedToReal.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. The measure with a density *)

Definition with_density `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (d : X -> R) (U : X -> HProp) : ennreal
  := lintegral mu (fun x => of_real (d x * rind U x)).

Example with_density_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (d : X -> R) (U : X -> HProp)
  : with_density mu d U = lintegral mu (fun x => of_real (d x * rind U x)) := idpath.

Section WithDensity.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (d : X -> R)
    (hd : forall x, 0 ≤ d x).

  Lemma measurable_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X -> ennreal) (hu : forall n, IsMeasurableMap (u n))
    (N : nat)
    : IsMeasurableMap (fun x => sum_range (fun n => u n x) N).
  Proof.
    induction N as [| N IH]; [exact (measurable_const_e 0) |].
    pose proof (hu N). exact (measurable_ennreal_plus _ _).
  Qed.

  Lemma lintegral_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : nat -> X -> ennreal) (hu : forall n, IsMeasurableMap (u n))
    (N : nat)
    : lintegral mu (fun x => sum_range (fun n => u n x) N)
      = sum_range (fun n => lintegral mu (u n)) N.
  Proof.
    induction N as [| N IH]; [exact (lintegral_zero mu) |].
    pose proof (measurable_sum_range u hu N). pose proof (hu N).
    exact (lintegral_plus mu _ _ @ ap (fun w => w + _) IH).
  Qed.

  Lemma measurable_density_term `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasurableMap0 : !IsMeasurableMap d} (U : X -> HProp) (mU : is_measurable U)
    : IsMeasurableMap (fun x => of_real (d x * rind U x)).
  Proof.
    pose proof (measurable_rind U mU).
    exact (measurable_of_real (fun x => d x * rind U x)).
  Qed.

  Lemma sum_range_zero_e `{ua : Univalence}
      (u : nat -> ennreal) (k : nat) (h : forall n, (n < k)%nat -> u n = 0)
    : sum_range u k = 0.
  Proof.
    induction k as [| k IH]; [reflexivity |].
    exact (ap011 plus (IH (fun n p => h n _)) (h k _) @ ennreal_plus_zero_r 0).
  Qed.

  (** At each point the partial sums of the terms on a disjoint sequence
      increase to the term on the union. *)
  Lemma density_sup_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : nat -> X -> HProp) (dU : Disjoint U) (x : X)
    : is_sup (sum_range (fun n => of_real (d x * rind (U n) x)))
        (of_real (d x * rind (sup U) x)).
  Proof.
    assert (z : of_real (d x * 0) = 0).
    { refine (ap of_real _ @ of_real_fin 0 (Rle_refl 0)). cring_paths. }
    destruct (LEM ((sup U) x) _) as [w | nw].
    - rewrite (rind_in (sup U) x w). strip_truncations. destruct w as [k uk].
      assert (off : forall n, n <> k -> of_real (d x * rind (U n) x) = 0).
      { intros n nk. rewrite (rind_out (U n) x (fun un => nk (dU n k x un uk))). exact z. }
      assert (lo : forall n, (n < k)%nat -> of_real (d x * rind (U n) x) = 0).
      { intros n p. apply off. intros e. destruct e. exact (lt_irrefl _ p). }
      assert (hi : forall n, (S k <= n)%nat -> of_real (d x * rind (U n) x) = 0).
      { intros n p. apply off. intros e. destruct e. exact (lt_irrefl _ p). }
      refine (transport (is_sup _) _ (is_sup_eventually_zero _ (S k) hi)).
      cbn [sum_range fold_range].
      rewrite (sum_range_zero_e _ k lo), (rind_in (U k) x uk). exact (ennreal_plus_zero_l _).
    - rewrite (rind_out (sup U) x nw), z.
      refine (is_sup_eventually_zero _ 0 (fun n _ => _)).
      rewrite (rind_out (U n) x (fun un => nw (tr (n; un)))). exact z.
  Qed.

  Global Instance ismeasure_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      : IsMeasure (with_density mu d).
  Proof.
    snapply Build_IsMeasure.
    - unfold with_density.
      refine (ap (lintegral mu) (path_forall _ (fun _ => 0) (fun x => _)) @ lintegral_zero mu).
      rewrite (rind_out ⊥ x (fun e => e)). refine (ap of_real _ @ of_real_fin 0 (Rle_refl 0)).
      cring_paths.
    - intros U mU dU.
      pose (u := fun N x => sum_range (fun n => of_real (d x * rind (U n) x)) N).
      assert (hu : forall N, IsMeasurableMap (u N)).
      { intros N. exact (measurable_sum_range _ (fun n => measurable_density_term _ (mU n)) N). }
      assert (e : with_density mu d (sup U) = lintegral mu (fun x => sup_seq (fun N => u N x))).
      { apply (ap (lintegral mu)). apply path_forall. intros x.
        exact (sup_seq_of_is_sup _ _ (density_sup_point U dU x))^. }
      rewrite e, (lintegral_sup_seq mu u hu (fun N x => sum_range_increasing _ N)).
      unfold u. rewrite (path_forall _ _ (fun N => lintegral_sum_range _
                                                  (fun n => measurable_density_term _ (mU n)) N)).
      exact (sup_exists _).2.
  Qed.

  (** * 2. Integrals against a measure with a density *)

  Lemma srep_integral_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      (l : srep X) (ml : srep_measurable l)
    : srep_integral (with_density mu d) l
      = lintegral mu (fun x => of_real (d x * srep_rvalue l x)).
  Proof.
    induction l as [| [c A] l IH].
    - refine ((lintegral_zero mu)^ @ ap (lintegral mu) (path_forall _ _ (fun x => _))).
      refine ((of_real_fin 0 (Rle_refl 0))^ @ ap of_real _). cbn. cring_paths.
    - pose proof (measurable_rind A (fst ml)). pose proof (measurable_srep_rvalue l (snd ml)).
      unfold srep_integral. cbn [srep_integral_on srep_rvalue].
      change (srep_integral_on (with_density mu d) ⊤ l) with (srep_integral (with_density mu d) l).
      rewrite (IH (snd ml)).
      transitivity (lintegral mu (fun x => of_real (c.1 * (d x * rind A x))
                                           + of_real (d x * srep_rvalue l x))).
      + pose proof (measurable_of_real (fun x => c.1 * (d x * rind A x))).
        pose proof (measurable_of_real (fun x => d x * srep_rvalue l x)).
        pose proof (measurable_density_term A (fst ml)).
        rewrite (lintegral_plus mu (fun x => of_real (c.1 * (d x * rind A x))) _),
          (lintegral_ext mu (fun x => of_real (c.1 * (d x * rind A x)))
             (fun x => inl c * of_real (d x * rind A x)) (fun x => of_real_scale c _)),
          (lintegral_scale mu c (fun x => of_real (d x * rind A x))).
        apply (ap (fun w => inl c * w + _)). unfold with_density.
        apply (ap (lintegral mu)). apply path_forall. intros x. apply (ap of_real).
        apply (ap (mult (d x))). unfold rind.
        destruct (LEM ((A ⊓ ⊤) x) _) as [[a _] | n], (LEM (A x) _) as [a' | n'];
          solve [reflexivity | destruct (n (a', tt)) | destruct (n' a)].
      + apply (ap (lintegral mu)). apply path_forall. intros x.
        rewrite <- (of_real_plus _ _ (Rmult_le_pos _ _ c.2 (Rmult_le_pos _ _ (hd x) (rind_nonneg A x)))
                     (Rmult_le_pos _ _ (hd x) (srep_rvalue_nonneg l x))).
        apply (ap of_real). cring_paths.
  Qed.

  Theorem lintegral_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      (g : X -> ennreal) `{!IsMeasurableMap g}
    : lintegral (with_density mu d) g = lintegral mu (fun x => of_real (d x) * g x).
  Proof.
    pose (u := fun n x => of_real (d x * approx (g x) n)).
    assert (e : forall x, of_real (d x) * g x = sup_seq (fun n => u n x)).
    { intros x. unfold u. rewrite (of_real_fin (d x) (hd x)).
      rewrite <- (sup_seq_approx (g x)), <- sup_seq_mult_l. rewrite (sup_seq_approx (g x)).
      apply ap. apply path_forall. intros n. exact (of_real_scale (d x; hd x) _)^. }
    rewrite (lintegral_ext mu _ _ e).
    rewrite (lintegral_sup_seq mu u (fun n => _)
               (fun n x => of_real_le _ _ (Rmult_le_compat_l _ _ _ (hd x) (approx_succ (g x) n)))).
    rewrite (lintegral_approx (with_density mu d) g). apply ap. apply path_forall. intros n.
    pose proof (simple_srep (fun x => approx (g x) n)) as r. strip_truncations.
    destruct r as [l [ml el]].
    rewrite <- (lintegral_ext _ _ _ el), (lintegral_srep _ l ml), (srep_integral_with_density l ml).
    apply (ap (lintegral mu)). apply path_forall. intros x. unfold u. apply (ap of_real).
    apply (ap (mult (d x))). pose proof (el x) as q. rewrite srep_value_real in q.
    refine ((to_real_of_real _ (srep_rvalue_nonneg l x))^ @ ap to_real q @ _).
    exact (to_real_of_real _ (approx_nonneg (g x) n)).
  Qed.

  Theorem integral_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      (g : X -> R) `{!IsMeasurableMap g}
    : integral (with_density mu d) g = integral mu (fun x => g x * d x).
  Proof.
    unfold integral.
    rewrite (lintegral_with_density (fun x => of_real (g x))),
      (lintegral_with_density (fun x => of_real (- g x))).
    rewrite (lintegral_ext mu _ (fun x => of_real (g x * d x))),
      (lintegral_ext mu (fun x => of_real (d x) * of_real (- g x)) (fun x => of_real (- (g x * d x)))).
    - reflexivity.
    - intros x. rewrite (of_real_mult_nonneg _ _ (hd x)). apply ap. cring_paths.
    - intros x. rewrite (of_real_mult_nonneg _ _ (hd x)). apply ap. cring_paths.
  Qed.

  Lemma lintegral_abs_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      (g : X -> R) `{!IsMeasurableMap g}
    : lintegral (with_density mu d) (fun x => of_real (Rabs (g x)))
      = lintegral mu (fun x => of_real (Rabs (g x * d x))).
  Proof.
    rewrite (lintegral_with_density (fun x => of_real (Rabs (g x)))).
    apply (ap (lintegral mu)). apply path_forall. intros x.
    rewrite (of_real_mult_nonneg _ _ (hd x)), Rabs_mult, (Rabs_pos_eq (d x) (hd x)).
    apply ap. cring_paths.
  Qed.

  Lemma integrable_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      (g : X -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable mu (fun x => g x * d x)}
    : IsIntegrable (with_density mu d) g.
  Proof.
    split; [exact _ |]. rewrite (lintegral_abs_with_density g). exact (integrable_finite _).
  Qed.

  Lemma integrable_of_with_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap d}
      (g : X -> R) `{!IsIntegrable (with_density mu d) g}
    : IsIntegrable mu (fun x => g x * d x).
  Proof.
    split; [exact _ |]. rewrite <- (lintegral_abs_with_density g). exact (integrable_finite _).
  Qed.

End WithDensity.
