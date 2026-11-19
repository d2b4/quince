(** The Mills-ratio tail bound for the standard normal density [φ]. If
    [|k| ≤ M], [Φ] is a primitive of [k φ] and [Φ] has the same limit
    [I] at [+∞] and [-∞], then [|Φ (w) - I| (1 + |w|) ≤ 2 M φ (w)]
    ([stein_tail]): for [w ≥ 0], [Φ ± 2 M m] decreases on [[w, ∞)],
    where [m (t) = φ (t) / (1 + t)], because
    [- m' (t) = φ (t) (t² + t + 1) / (1 + t)² ≥ φ (t) / 2]; the case
    [w ≤ 0] is the reflection [t ↦ - t]. Such a [Φ] has a limit at
    [+∞] ([right_limit]). It is the bound behind Stein's equation
    (SteinBounded).

    Original. Ross, Fundamentals of Stein's method, Probability
    Surveys 8 (2011), arXiv 1109.1880v1, Lemma 2.5 (page 9), states
    the bounds on the solution of Stein's equation that this tail
    bound serves (SteinBounded, SteinSolution); Ross gives no proof,
    referring to Chen, Goldstein and Shao, and states no Mills-type
    bound, so this file is a step towards those bounds, not a result
    of that paper.

    Contents:
    1. The tail bound on the right
    2. Both tails
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives ChainRule Reciprocal
  MeanValue LimitAtInfinity.
From Quince.Probability Require Import NormalDensity.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section NormalTail.


  (** * 1. The tail bound on the right *)

  Section Tail.

    Context (k Phi : R -> R) (M : R).

    Lemma M_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) : 0 ≤ M.
    Proof. exact (Rle_trans _ _ _ (Rabs_pos (k 0)) (hk 0)). Qed.

    (** [m (t) = φ (t) / (1 + t)], used for [t ≥ 0]. *)
    Definition mills `{lem : ExcludedMiddle} `{ua : Univalence}
        (t : R) : R := std_normal t / (1 + t).

    Definition mills_rate `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : R
      := std_normal t * (t * t + t + 1) / ((1 + t) * (1 + t)).

    Lemma derivable_mills `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (ht : 0 ≤ t)
      : derivable_pt_lim mills t (- mills_rate t).
    Proof.
      assert (p : 0 < 1 + t) by linarith.
      refine (limit_value _ _ _ _ _
                (derivable_pt_lim_div std_normal (fun u => 1 + u) t _ _ (Rlt_neq _ p)
                   (derivable_std_normal t)
                   (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const 1 t)
                      (derivable_pt_lim_id t)))).
      unfold mills_rate. cfield_paths. apply Rlt_neq; exact p.
    Qed.

    Lemma mills_rate_ge `{lem : ExcludedMiddle} `{ua : Univalence}
        (t : R) (ht : 0 ≤ t) : std_normal t ≤ 2 * mills_rate t.
    Proof.
      assert (p : 0 < 1 + t) by linarith. pose proof (std_normal_pos t) as q.
      assert (e : 2 * mills_rate t - std_normal t
                  = std_normal t * (t * t + 1) * / ((1 + t) * (1 + t))).
      { unfold mills_rate. cfield_paths. apply Rlt_neq; exact p. }
      assert (n : 0 ≤ std_normal t * (t * t + 1) * / ((1 + t) * (1 + t))).
      { pose proof (Rmult_le_pos _ _ ht ht).
        apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rlt_le_incl _ _ q) | linarith] |].
        exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ p p))). }
      rewrite <- e in n. linarith.
    Qed.

    Lemma mills_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        (t : R) (ht : 0 ≤ t) : 0 ≤ mills t.
    Proof.
      assert (p : 0 < 1 + t) by linarith.
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (std_normal_pos t))
               (Rlt_le_incl _ _ (Rinv_pos _ p))).
    Qed.

    Lemma mills_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (t : R) (ht : 0 ≤ t) : mills t ≤ std_normal t.
    Proof.
      assert (p : 0 < 1 + t) by linarith.
      assert (e : std_normal t - mills t = std_normal t * t * / (1 + t)).
      { unfold mills. cfield_paths. apply Rlt_neq; exact p. }
      assert (n : 0 ≤ std_normal t * t * / (1 + t)).
      { exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ (std_normal_pos t)) ht)
                 (Rlt_le_incl _ _ (Rinv_pos _ p))). }
      rewrite <- e in n. linarith.
    Qed.

    Lemma mills_one_side `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (k0 Psi : R -> R) (hk0 : forall t, k0 t ≤ M)
      (hPsi : forall t, derivable_pt_lim Psi t (k0 t * std_normal t))
      (x y : R) (hx : 0 ≤ x) (xy : x ≤ y)
      : Psi y - Psi x ≤ 2 * M * (mills x - mills y).
    Proof.
      set (E := fun t => - (Psi t + 2 * M * mills t)).
      assert (dE : forall t, 0 ≤ t
                   -> derivable_pt_lim E t (- (k0 t * std_normal t + 2 * M * - mills_rate t))).
      { intros t ht. exact (derivable_pt_lim_opp _ t _
          (derivable_pt_lim_plus _ _ t _ _ (hPsi t)
             (derivable_pt_lim_scal (2 * M) _ t _ (derivable_mills t ht)))). }
      refine (_ (derive_increasing_interv E x y
                   (fun t h1 _ => derivable_continuous_pt _ t _ (dE t (Rle_trans _ _ _ hx h1)))
                   (fun t h1 _ => (_; (dE t (Rle_trans _ _ _ hx (Rlt_le_incl _ _ h1)), _)))
                   x y (Rle_refl x) (Rle_refl y) xy)).
      - unfold E. intro h.
        assert (e : 2 * M * (mills x - mills y) = 2 * M * mills x - 2 * M * mills y)
          by cring_paths.
        rewrite e. linarith.
      - pose proof (Rle_trans _ _ _ hx (Rlt_le_incl _ _ h1)) as ht.
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (std_normal_pos t)) (hk0 t)) as a.
        pose proof (Rmult_le_compat_l _ _ _ (M_nonneg hk) (mills_rate_ge t ht)) as b.
        assert (e1 : M * (2 * mills_rate t) = - (2 * M * - mills_rate t)) by cring_paths.
        rewrite e1 in b. linarith.
    Qed.

    (** [Φ ± 2 M m] decreases on [[0, ∞)]. *)
    Lemma mills_increment `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x))
        (x y : R) (hx : 0 ≤ x) (xy : x ≤ y)
      : Rdist (Phi y) (Phi x) ≤ 2 * M * (mills x - mills y).
    Proof.
      assert (hN : forall t, derivable_pt_lim (fun t => - Phi t) t ((- k t) * std_normal t)).
      { intro t. refine (limit_value _ _ _ _ _ (derivable_pt_lim_opp _ t _ (hP t))). cring_paths. }
      pose proof (mills_one_side hk k Phi (fun t => Rle_trans _ _ _ (Rle_abs _) (hk t)) hP x y hx xy).
      pose proof (mills_one_side hk (fun t => - k t) (fun t => - Phi t)
                    (fun t => Rle_trans _ _ _ (Rle_rewrite_r (Rabs_Ropp _) (Rle_abs _)) (hk t))
                    hN x y hx xy).
      cbv beta in *. apply Rabs_le; linarith.
    Qed.

    Lemma stein_right_tail `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x))
        (I : R) (hI : limit_top Phi I) (x : R) (hx : 0 ≤ x)
      : Rdist I (Phi x) ≤ 2 * M * mills x.
    Proof.
      refine (limit_top_bound Phi I x _ hI (fun y xy => _)).
      pose proof (mills_increment hk hP x y hx xy) as h.
      pose proof (mills_nonneg y (Rle_trans _ _ _ hx xy)) as m.
      pose proof (M_nonneg hk) as m0.
      assert (e : 2 * M * (mills x - mills y) = 2 * M * mills x - 2 * M * mills y) by cring_paths.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) m0) m).
      rewrite e in h. linarith.
    Qed.

    Lemma right_limit `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x))
        : {I : R & limit_top Phi I}.
    Proof.
      refine (limit_top_of_cauchy Phi (fun x => 2 * M * mills x)
                (fun x y hx xy => _) (fun eps he => _)).
      - pose proof (mills_increment hk hP x y hx xy) as h.
        pose proof (mills_nonneg y (Rle_trans _ _ _ hx xy)) as m.
        pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) (M_nonneg hk)) m).
        assert (e : 2 * M * (mills x - mills y) = 2 * M * mills x - 2 * M * mills y)
          by cring_paths.
        rewrite e in h. cbv beta. linarith.
      - pose proof (M_nonneg hk) as m0.
        assert (p : 0 < 2 * M + 1) by linarith.
        refine (Trunc_functor (-1) _ (std_normal_vanishes (eps / (2 * M + 1))
                                         (Rmult_lt_0_compat _ _ he (Rinv_pos _ p)))).
        intros [K hK]. exists (Rmax K 0). intros x hx.
        pose proof (Rmax_l K 0) as k1. pose proof (Rmax_r K 0) as k2.
        assert (x0 : 0 ≤ x) by linarith.
        pose proof (hK x (Rle_rewrite_r (Rabs_pos_eq x x0)^ (Rle_trans _ _ _ k1 hx))) as v.
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (std_normal_pos x))) in v.
        pose proof (Rmult_lt_compat_l _ _ _ p v) as a.
        assert (e : (2 * M + 1) * (eps / (2 * M + 1)) = eps).
        { cfield_paths. apply Rlt_neq; exact p. }
        rewrite e in a.
        pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) m0)
                      (mills_le x x0)) as b.
        assert (e2 : (2 * M + 1) * std_normal x = 2 * M * std_normal x + std_normal x)
          by cring_paths.
        rewrite e2 in a. pose proof (std_normal_pos x). cbv beta. linarith.
    Qed.

  End Tail.

  (** * 2. Both tails *)

  (** The reflection [t ↦ - t] carries a primitive of [k φ] to one of
      [- k (- t) φ (t)]. *)
  Lemma derivable_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (k Phi : R -> R)
    (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x)) (x : R)
    : derivable_pt_lim (fun t => Phi (- t)) x ((fun t => - k (- t)) x * std_normal x).
  Proof.
    refine (limit_value _ _ _ _ _ (derivable_pt_lim_reflect Phi x _ (hP (- x)))).
    rewrite std_normal_opp. cring_paths.
  Qed.

  Theorem stein_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      (k Phi : R -> R) (M I : R) (hk : forall x, Rabs (k x) ≤ M)
    (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x))
    (hplus : limit_top Phi I) (hminus : limit_bot Phi I) (x : R)
    : Rdist I (Phi x) * (1 + Rabs x) ≤ 2 * M * std_normal x.
  Proof.
    assert (cancel : forall t, 0 ≤ t -> 2 * M * mills t * (1 + t) = 2 * M * std_normal t).
    { intros t ht. assert (p : 0 < 1 + t) by linarith.
      unfold mills. cfield_paths. apply Rlt_neq; exact p. }
    destruct (Rle_lt_dec 0 x) as [hx | hx].
    - rewrite (Rabs_pos_eq x hx), <- (cancel x hx).
      apply Rmult_le_compat_r; [linarith | exact (stein_right_tail k Phi M hk hP I hplus x hx)].
    - assert (hx' : 0 ≤ - x) by linarith.
      pose proof (stein_right_tail (fun t => - k (- t)) (fun t => Phi (- t)) M
                    (fun t => Rle_rewrite_l (Rabs_Ropp _)^ (hk (- t)))
                    (derivable_reflect k Phi hP) I hminus (- x) hx') as h.
      cbv beta in h. rewrite Ropp_involutive in h.
      rewrite (Rabs_left x hx), <- std_normal_opp, <- (cancel (- x) hx').
      apply Rmult_le_compat_r; [linarith | exact h].
  Qed.

  (** * 3. Examples *)

  Example mills_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : mills t = std_normal t / (1 + t) := idpath.

  Example mills_rate_at `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : mills_rate t = std_normal t * (t * t + t + 1) / ((1 + t) * (1 + t)) := idpath.

End NormalTail.
