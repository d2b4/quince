(** The dominated convergence theorem. Let measurable [u n : X -> R]
    converge pointwise to [f], with [|u n| ≤ g] for an integrable [g].
    Then [|f| ≤ g], so [f] is integrable, and the integrals of [u n]
    converge to that of [f]. With [d n = |u n - f| ≤ 2 g], Fatou's lemma
    (IntegralAdditive) for the non-negative [2 g - d n], whose pointwise
    lower limit is [2 g] (ExtendedLimits), gives [∫ 2 g] at most the
    lower limit of [∫ 2 g - ∫ d n]; so [∫ d n] tends to [0], and
    [|∫ u n - ∫ f| ≤ ∫ d n].

    Original; Folland, *Real Analysis*, section 2.3 (the dominated
    convergence theorem 2.24), for the statement.

    Contents:
    1. Non-negative integrable functions
    2. The limit is integrable
    3. The dominated convergence theorem

    Layer: Measure.
    Dependencies: ExtendedLimits, IntegralLinear, Integrable,
    IntegralScaling, IntegralAdditive, Integral, LebesgueHalfLine,
    MeasurableReal, MeasurableExtended, ExtendedSupSet, Borel, Measure,
    SigmaAlgebra, MeasurableMap, ExtendedReal, ExtendedSeries; Analysis
    Sequences; Numbers Linarith; Reals Axioms, Ring, Order, Inequalities,
    Abs, AbsTriangle, Dist; Hierarchy Operations, Notations, Orders,
    OrderedRing; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedSupSet Measure LebesgueHalfLine MeasurableReal MeasurableExtended Integral
  IntegralAdditive IntegralScaling Integrable IntegralLinear ExtendedLimits.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

Section Dominated.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** * 1. Non-negative integrable functions *)

  Lemma lintegral_integral (h : X -> R) `{!IsIntegrable mu h} (hh : forall x, 0 ≤ h x)
    : lintegral mu (fun x => of_real (h x)) = of_real (integral mu h).
  Proof.
    rewrite (integral_nonneg_eq mu h hh). exact (of_real_to_real _ (integrable_pos mu h))^.
  Qed.

  Lemma integral_minus (f g : X -> R) `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    : integral mu (fun x => f x - g x) = integral mu f - integral mu g.
  Proof.
    rewrite (integral_plus mu f (fun x => - g x)), (integral_opp mu g). reflexivity.
  Qed.

  Example integral_minus_self (f : X -> R) `{!IsIntegrable mu f}
    : integral mu (fun x => f x - f x) = 0.
  Proof. rewrite (integral_minus f f). ring_paths. Qed.

  (** * 2. The limit is integrable *)

  Context (u : nat -> X -> R) (hu : forall n, IsMeasurableMap (u n)) (f : X -> R)
    (c : forall x, Un_cv (fun n => u n x) (f x)) (g : X -> R) `{!IsIntegrable mu g}
    (hb : forall n x, Rabs (u n x) ≤ g x).

  Lemma dominated_limit (x : X) : Rabs (f x) ≤ g x.
  Proof.
    assert (r : Rabs (f x) - g x ≤ 0).
    { apply Rle_0_epsilon. intros eps pe.
      pose proof (c x eps pe) as cN. strip_truncations. destruct cN as [N cN].
      pose proof (cN N (leq_refl N)) as d. unfold Rdist in d.
      pose proof (Rabs_triang (u N x) (f x - u N x)) as t.
      pose proof (hb N x).
      assert (e : u N x + (f x - u N x) = f x) by ring_paths. rewrite e in t.
      rewrite Rabs_minus_sym in d. linarith. }
    linarith.
  Qed.

  Lemma integrable_dominated_seq (n : nat) : IsIntegrable mu (u n).
  Proof.
    refine (integrable_dominated mu (u n) g _). intros x.
    exact (Rle_trans _ _ _ (hb n x) (Rle_abs _)).
  Qed.

  Theorem integrable_dominated_limit : IsIntegrable mu f.
  Proof.
    pose proof (measurable_real_lim u hu f c).
    refine (integrable_dominated mu f g _). intros x.
    exact (Rle_trans _ _ _ (dominated_limit x) (Rle_abs _)).
  Qed.

  #[local] Existing Instance integrable_dominated_seq.
  #[local] Existing Instance integrable_dominated_limit.

  (** * 3. The dominated convergence theorem *)

  (** The distance [d n] from [u n] to the limit, and [2 g - d n]. *)
  Definition dist_limit (n : nat) (x : X) : R := Rabs (u n x - f x).

  Definition below_double (n : nat) (x : X) : R := g x + g x - dist_limit n x.

  Example dist_limit_at (n : nat) (x : X) : dist_limit n x = Rabs (u n x - f x) := idpath.

  Example below_double_at (n : nat) (x : X)
    : below_double n x = g x + g x - Rabs (u n x - f x) := idpath.

  Lemma integrable_dist_limit (n : nat) : IsIntegrable mu (dist_limit n).
  Proof. unfold dist_limit. exact _. Qed.

  #[local] Existing Instance integrable_dist_limit.

  Lemma integrable_below_double (n : nat) : IsIntegrable mu (below_double n).
  Proof. unfold below_double. exact _. Qed.

  #[local] Existing Instance integrable_below_double.

  Lemma g_nonneg (x : X) : 0 ≤ g x.
  Proof. exact (Rle_trans _ _ _ (Rabs_pos (u 0%nat x)) (hb 0%nat x)). Qed.

  Lemma dist_limit_nonneg (n : nat) (x : X) : 0 ≤ dist_limit n x.
  Proof. exact (Rabs_pos _). Qed.

  Lemma dist_limit_le (n : nat) (x : X) : dist_limit n x ≤ g x + g x.
  Proof.
    unfold dist_limit. pose proof (Rabs_triang (u n x) (- f x)) as t. rewrite Rabs_Ropp in t.
    pose proof (hb n x). pose proof (dominated_limit x). linarith.
  Qed.

  Lemma below_double_nonneg (n : nat) (x : X) : 0 ≤ below_double n x.
  Proof. unfold below_double. pose proof (dist_limit_le n x). linarith. Qed.

  Lemma below_double_cv (x : X) : Un_cv (fun n => below_double n x) (g x + g x).
  Proof.
    intros eps pe. pose proof (c x eps pe) as cN. strip_truncations. destruct cN as [N cN].
    refine (tr (N; fun n p => _)). unfold Rdist.
    assert (e : below_double n x - (g x + g x) = - dist_limit n x)
      by (unfold below_double; ring_paths).
    rewrite e, Rabs_Ropp. unfold dist_limit. rewrite Rabs_Rabsolu. exact (cN n p).
  Qed.

  Lemma integral_dist_limit_cv : Un_cv (fun n => integral mu (dist_limit n)) 0.
  Proof.
    pose (G := integral mu g + integral mu g).
    assert (iv : forall n, integral mu (below_double n) = G - integral mu (dist_limit n)).
    { intros n. unfold below_double, G.
      rewrite (integral_minus (fun x => g x + g x) (dist_limit n)), (integral_plus mu g g).
      reflexivity. }
    assert (fa : of_real G ≤ liminf_e (fun n => of_real (integral mu (below_double n)))).
    { assert (eG : of_real G = lintegral mu (fun x => of_real (g x + g x))).
      { unfold G. rewrite <- (integral_plus mu g g).
        assert (gn : forall x, 0 ≤ g x + g x) by (intros x; pose proof (g_nonneg x); linarith).
        exact (lintegral_integral (fun x => g x + g x) gn)^. }
      rewrite eG.
      assert (eL : (fun n => of_real (integral mu (below_double n)))
                   = (fun n => lintegral mu (fun x => of_real (below_double n x)))).
      { apply path_forall. intros n.
        exact (lintegral_integral (below_double n) (below_double_nonneg n))^. }
      rewrite eL.
      refine (transitivity _ (fatou mu (fun n x => of_real (below_double n x)) (fun n => _))).
      apply lintegral_mono. intros x. exact (of_real_le_liminf_cv _ _ (below_double_cv x)). }
    intros eps pe.
    pose proof (liminf_ge_of_real _ (fun n => integral_nonneg mu _ (below_double_nonneg n))
                  _ fa eps pe) as t.
    strip_truncations. destruct t as [N t].
    refine (tr (N; fun n p => _)). unfold Rdist.
    pose proof (t (n - N)%nat) as tn. rewrite (nat_add_sub_l_cancel p), iv in tn.
    pose proof (integral_nonneg mu _ (dist_limit_nonneg n)) as q.
    assert (e : integral mu (dist_limit n) - 0 = integral mu (dist_limit n)) by ring_paths.
    rewrite e, (Rabs_pos_eq _ q). linarith.
  Qed.

  Theorem dominated_convergence : Un_cv (fun n => integral mu (u n)) (integral mu f).
  Proof.
    intros eps pe. pose proof (integral_dist_limit_cv eps pe) as t.
    strip_truncations. destruct t as [N t].
    refine (tr (N; fun n p => _)). pose proof (t n p) as tn. unfold Rdist in *.
    pose proof (integral_nonneg mu _ (dist_limit_nonneg n)) as q.
    assert (e : integral mu (dist_limit n) - 0 = integral mu (dist_limit n)) by ring_paths.
    rewrite e, (Rabs_pos_eq _ q) in tn.
    rewrite <- (integral_minus (u n) f).
    exact (Rle_lt_trans _ _ _ (integral_abs_le mu _) tn).
  Qed.

End Dominated.
