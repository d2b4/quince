(** [C¹ [a, b]] is complete, a Banach space ([isbanach_c1ab]).

    The norm of Differential/C1Interval bounds a point's derivative everywhere, since the
    derivative is constant outside [[a, b]] ([c1_der_le_norm]), and so, by the mean value
    inequality from [a], its value at [x] by [‖y‖ (1 + |x - a|)] ([c1_fun_le]). A Cauchy
    sequence is therefore Cauchy at each point, in its values and in its derivatives, and the
    completeness of [R] gives the pointwise limits [c1_lim_fun] and [c1_lim_der]. The
    derivatives converge uniformly on all of [R], so on [[x - 1, x + 1]] for each [x]:
    section 5's theorem on uniform limits of derivatives, applied on that interval, gives
    the derivative of the limit at [x] itself, the ends of [[a, b]] included, and the
    uniform limit is continuous. The limit's derivative is constant outside [[a, b]] as the
    terms' are, so the limit is a point [c1_lim] of [C1ab a b], and the uniform bounds on
    [[a, b]] make it the limit in norm ([c1_lim_is_lim]).

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 1.3.1, pp. 14–15, for the space, there [C¹ ([a, b],
    Rⁿ)], here for [n = 1], read in the author's PDF (dated August 9, 2011) on 2026-11-07.
    Liberzon does not state that it is complete.

    Contents:
    1. Pointwise bounds by the norm
    2. The limit of a Cauchy sequence
    3. The Banach space

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete Continuity Derivatives
  UniformConvergence UniformDerivative DerivativeBound.
From Quince.Topology Require Import FilterConstructions FilterLimit Metric MetricLimit
  CompleteMetric ClosedLimit RealMetric IntervalSup LinearFunctional.
From Quince.Functional Require Import Normed NormedInstances.
From Quince.Differential Require Import C1Interval.
Local Open Scope hierarchy_scope.

Section C1Complete.

  Context `{Funext} (a b : R) (hab : a ≤ b).

  Local Notation nrm := (c1_norm a b hab).

  (** * 1. Pointwise bounds by the norm *)

  Lemma c1_fun_le_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) (x1 : a ≤ x) (x2 : x ≤ b)
    : Rabs (c1_fun u x) ≤ nrm u.
  Proof.
    unfold c1_norm.
    match goal with |- _ ≤ sup_abs ?f _ _ _ ?h1 + sup_abs ?g _ _ _ ?h2 =>
      pose proof (sup_abs_ge f a b hab h1 x x1 x2); pose proof (sup_abs_nonneg g a b hab h2) end.
    linarith.
  Qed.

  Lemma c1_der_le_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) : Rabs (c1_der u x) ≤ nrm u.
  Proof.
    assert (K : forall y, a ≤ y -> y ≤ b -> Rabs (c1_der u y) ≤ nrm u).
    { intros y y1 y2. unfold c1_norm.
      match goal with |- _ ≤ sup_abs ?f _ _ _ ?h1 + sup_abs ?g _ _ _ ?h2 =>
        pose proof (sup_abs_nonneg f a b hab h1); pose proof (sup_abs_ge g a b hab h2 y y1 y2) end.
      linarith. }
    destruct (Rle_lt_dec x a) as [xa | ax].
    { exact (Rle_rewrite_l (ap Rabs (fst (snd u.2) x xa))^ (K a (Rle_refl a) hab)). }
    destruct (Rle_lt_dec x b) as [xb | bx].
    { exact (K x (Rlt_le_incl _ _ ax) xb). }
    exact (Rle_rewrite_l (ap Rabs (snd (snd u.2) x (Rlt_le_incl _ _ bx)))^ (K b hab (Rle_refl b))).
  Qed.

  Lemma c1_fun_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) : Rabs (c1_fun u x) ≤ nrm u * (1 + Rabs (x - a)).
  Proof.
    pose proof (Rle_abs (x - a)) as p1. pose proof (Rle_abs (- (x - a))) as p2.
    rewrite Rabs_Ropp in p2. pose proof (Rabs_pos (x - a)) as p3.
    pose proof (increment_bound (c1_fun u) (c1_der u) (a - Rabs (x - a)) (a + Rabs (x - a))
                  a x (nrm u) (fun y _ _ => fst (fst u.2) y) (fun y _ _ => c1_der_le_norm u y)
                  ltac:(linarith) ltac:(linarith) ltac:(linarith) ltac:(linarith)) as h.
    pose proof (c1_fun_le_norm u a (Rle_refl a) hab) as ha.
    pose proof (Rabs_triang (c1_fun u x - c1_fun u a) (c1_fun u a)) as t.
    assert (e : c1_fun u x - c1_fun u a + c1_fun u a = c1_fun u x) by cring_paths.
    rewrite e in t.
    refine (Rle_trans _ _ _ t _).
    refine (Rle_rewrite_r (_ : nrm u * Rabs (x - a) + nrm u = _) _); [cring_paths | linarith].
  Qed.

  (** * 2. The limit of a Cauchy sequence *)

  Section Limit.

    Lemma cauchy_c1_fun `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : Cauchy_crit (fun n => c1_fun (u n) x).
    Proof.
      intros e he. pose proof (Rabs_pos (x - a)) as p.
      assert (K : 0 ≤ 1 + Rabs (x - a)) by linarith.
      assert (K1 : 0 < 1 + Rabs (x - a) + 1) by linarith.
      refine (Trunc_functor (-1) _ (c (e / (1 + Rabs (x - a) + 1)) (Rdiv_pos _ _ he K1))).
      intros [N hN]. exists N. intros m n hm hn.
      refine (Rle_lt_trans _ _ _ (c1_fun_le (u m - u n) x) _).
      exact (Rlt_rewrite_l (Rmult_comm _ _) (mult_lt_of_lt_div _ _ _ K he (hN m n hm hn))).
    Qed.

    Lemma cauchy_c1_der `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : Cauchy_crit (fun n => c1_der (u n) x).
    Proof.
      intros e he. refine (Trunc_functor (-1) _ (c e he)). intros [N hN]. exists N.
      intros m n hm hn. exact (Rle_lt_trans _ _ _ (c1_der_le_norm (u m - u n) x) (hN m n hm hn)).
    Qed.

    (** The pointwise limits, by the completeness of [R]. *)
    Definition c1_lim_fun `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : R := (R_complete _ (cauchy_c1_fun u c x)).1.

    Definition c1_lim_der `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : R := (R_complete _ (cauchy_c1_der u c x)).1.

    Definition c1_lim_fun_cv `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : Un_cv (fun n => c1_fun (u n) x) (c1_lim_fun u c x)
      := (R_complete _ (cauchy_c1_fun u c x)).2.

    Definition c1_lim_der_cv `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : Un_cv (fun n => c1_der (u n) x) (c1_lim_der u c x)
      := (R_complete _ (cauchy_c1_der u c x)).2.

    Local Lemma dist_le_cv `{lem : ExcludedMiddle} `{ua : Univalence}
        (v : nat -> R) (l p e : R) (N : nat) (cv : Un_cv v l)
      (h : forall m, (N <= m)%nat -> Rdist p (v m) ≤ e)
      : Rdist p l ≤ e.
    Proof. exact (dist_le_of_lim Rdist v l p (fst (Un_cv_iff v l) cv) N e h). Qed.

    (** Past the Cauchy index for [e], the maps are within [e] of the limit on [[a, b]],
        and the derivatives within [e] of theirs on all of [R]. *)
    Lemma c1_fun_unif `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u) (e : R) (he : 0 < e)
      : merely {N : nat & forall n y, (N <= n)%nat -> a ≤ y -> y ≤ b
                          -> Rdist (c1_fun (u n) y) (c1_lim_fun u c y) ≤ e}.
    Proof.
      refine (Trunc_functor (-1) _ (c e he)). intros [N hN]. exists N. intros n y hn y1 y2.
      apply (dist_le_cv _ _ _ _ N (c1_lim_fun_cv u c y)). intros m hm.
      exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (c1_fun_le_norm (u n - u m) y y1 y2)
                                (hN n m hn hm))).
    Qed.

    Lemma c1_der_unif `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u) (e : R) (he : 0 < e)
      : merely {N : nat & forall n y, (N <= n)%nat -> Rdist (c1_der (u n) y) (c1_lim_der u c y) ≤ e}.
    Proof.
      refine (Trunc_functor (-1) _ (c e he)). intros [N hN]. exists N. intros n y hn.
      apply (dist_le_cv _ _ _ _ N (c1_lim_der_cv u c y)). intros m hm.
      exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (c1_der_le_norm (u n - u m) y) (hN n m hn hm))).
    Qed.

    Lemma c1_der_cvu `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (lo hi : R) : cvu (fun n => c1_der (u n)) (c1_lim_der u c) lo hi.
    Proof.
      intros e he. refine (Trunc_functor (-1) _ (c1_der_unif u c (e / 2) (Rhalf_pos e he))).
      intros [N hN]. exists N. intros n y hn _ _.
      exact (Rle_lt_trans _ _ _ (hN n y hn) (Rhalf_lt_self e he)).
    Qed.

    (** The derivatives converge uniformly on every interval, so on [[x - 1, x + 1]] the
        limit of the maps has the limit of the derivatives as derivative at [x]; at the
        ends of [[a, b]] as inside. *)
    Lemma c1_lim_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : derivable_pt_lim (c1_lim_fun u c) x (c1_lim_der u c x).
    Proof.
      exact (derivable_pt_lim_cvu (fun n => c1_fun (u n)) (fun n => c1_der (u n)) (c1_lim_fun u c)
               (c1_lim_der u c) (x - 1) (x + 1) (fun n y _ _ => fst (fst (u n).2) y)
               (fun y _ _ => (c1_lim_fun_cv u c) y) (c1_der_cvu u c _ _) x ltac:(linarith) ltac:(linarith)).
    Qed.

    Lemma c1_lim_cont `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) : continuity_pt (c1_lim_der u c) x.
    Proof.
      exact (cvu_continuity _ _ (x - 1) (x + 1) (c1_der_cvu u c _ _) x
               (fun n => snd (fst (u n).2) x) ltac:(linarith) ltac:(linarith)).
    Qed.

    Lemma c1_lim_left `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) (xa : x ≤ a) : c1_lim_der u c x = (c1_lim_der u c) a.
    Proof.
      apply (UL_sequence (fun n => c1_der (u n) a)).
      - exact (Un_cv_ext _ _ _ (fun n => fst (snd (u n).2) x xa) (c1_lim_der_cv u c x)).
      - exact (c1_lim_der_cv u c a).
    Qed.

    Lemma c1_lim_right `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        (x : R) (bx : b ≤ x) : c1_lim_der u c x = (c1_lim_der u c) b.
    Proof.
      apply (UL_sequence (fun n => c1_der (u n) b)).
      - exact (Un_cv_ext _ _ _ (fun n => snd (snd (u n).2) x bx) (c1_lim_der_cv u c x)).
      - exact (c1_lim_der_cv u c b).
    Qed.

    Definition c1_lim `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u) : C1ab a b
      := ((c1_lim_fun u c, (c1_lim_der u c)); ((c1_lim_deriv u c, (c1_lim_cont u c)), (c1_lim_left u c, (c1_lim_right u c)))).

    (** Each of the two maxima of [c1_lim - u n] is at most [e / 4] for large [n]. *)
    Theorem c1_lim_is_lim `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : nat -> C1ab a b) (c : IsCauchy (norm_dist nrm) u)
        : @is_lim _ _ (open_metric (norm_dist nrm)) u eventually (c1_lim u c).
    Proof.
      apply (snd (is_lim_sequence_metric_iff (norm_dist nrm) u (c1_lim u c))). intros e he.
      pose proof (Rhalf_pos _ he) as h2. pose proof (Rhalf_pos _ h2) as h4.
      pose proof (Rhalf_sum e) as s2. pose proof (Rhalf_sum (e / 2)) as s4.
      pose proof (c1_fun_unif u c _ h4) as A. pose proof (c1_der_unif u c _ h4) as B.
      strip_truncations. destruct A as [N A], B as [M B].
      refine (tr (nat_max N M; fun n hn => _)).
      assert (A' : forall y, a ≤ y -> y ≤ b -> Rabs (c1_fun (c1_lim u c - u n) y) ≤ e / 2 / 2).
      { intros y y1 y2.
        exact (Rle_rewrite_l (Rdist_sym _ _) (A n y (leq_trans (leq_nat_max_l N M) hn) y1 y2)). }
      assert (B' : forall y, a ≤ y -> y ≤ b -> Rabs (c1_der (c1_lim u c - u n) y) ≤ e / 2 / 2).
      { intros y _ _.
        exact (Rle_rewrite_l (Rdist_sym _ _) (B n y (leq_trans (leq_nat_max_r N M) hn))). }
      unfold norm_dist, c1_norm.
      match goal with |- sup_abs ?f _ _ _ ?h1 + sup_abs ?g _ _ _ ?h2 < _ =>
        pose proof (sup_abs_le f a b hab h1 _ A'); pose proof (sup_abs_le g a b hab h2 _ B') end.
      linarith.
    Qed.

  End Limit.

  (** * 3. The Banach space *)

  Global Instance iscomplete_c1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsComplete (norm_dist nrm).
  Proof. intros u c. exact (tr (c1_lim u c; c1_lim_is_lim u c)). Qed.

  Global Instance isbanach_c1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBanach (C1ab a b) nrm.
  Proof. split; exact _. Qed.

  (** A constant sequence has its value as limit. *)
  Example c1_lim_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : C1ab a b) (c : IsCauchy (norm_dist nrm) (fun _ => v))
    : c1_lim (fun _ => v) c = v.
  Proof.
    apply path_c1ab; intro x.
    - exact (UL_sequence _ _ _ (c1_lim_fun_cv _ c x) (Un_cv_const _)).
    - exact (UL_sequence _ _ _ (c1_lim_der_cv _ c x) (Un_cv_const _)).
  Qed.

End C1Complete.
