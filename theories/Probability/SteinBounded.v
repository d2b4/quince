(** Bounded solutions of Stein's equation for the standard normal law.
    For bounded [k], a solution [g] of [g' (w) = w g (w) + k (w)] is
    [Φ / φ] for a primitive [Φ] of [k φ], [φ] the standard normal
    density, since [φ' (w) = - w φ (w)]. A bounded function times [φ]
    tends to [0] at both ends ([bounded_times_normal]), so for a
    bounded solution [Φ = g φ] does, and the tail bound of NormalTail
    gives [|g (w)| (1 + |w|) ≤ 2 M] when [|k| ≤ M]
    ([bounded_solution]), so [|g| ≤ 2 M], [|w g (w)| ≤ 2 M] and
    [|g'| ≤ 3 M].

    Original, following Ross, Fundamentals of Stein's method,
    Probability Surveys 8 (2011), arXiv 1109.1880v1, Lemma 2.5 (page 9),
    item 1 only, with cruder constants: [|g| ≤ 2 M] and [|g'| ≤ 3 M]
    where Ross has [√(π/2) M] and [2 M], for [M] bounding [|k|], in
    Ross [h] minus its normal expectation. The bounds hold for any bounded solution; its
    existence is in SteinSolution. Item 2 is not proved here.

    Contents:
    1. Bounded functions times the density
    2. Bounded solutions

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import FunctionLimits Derivatives ImproperSubstitution LimitAtInfinity.
From Quince.Probability Require Import NormalDensity NormalTail.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section SteinBounded.


  (** * 1. Bounded functions times the density *)

  (** A bounded function times [φ] tends to [0] at both ends. *)
  Lemma bounded_times_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : R -> R) (G : R) (hu : forall y, Rabs (u y) ≤ G)
    : limit_top (fun y => u y * std_normal y) 0 * limit_bot (fun y => u y * std_normal y) 0.
  Proof.
    pose proof (Rle_trans _ _ _ (Rabs_pos (u 0)) (hu 0)) as g0.
    assert (p : 0 < G + 1) by linarith.
    assert (core : forall eps, 0 < eps -> merely {K : R & forall y, K ≤ Rabs y
                     -> Rdist (u y * std_normal y) 0 < eps}).
    { intros eps he.
      refine (Trunc_functor (-1) _ (std_normal_vanishes (eps / (G + 1))
                                       (Rmult_lt_0_compat _ _ he (Rinv_pos _ p)))).
      intros [K hK]. exists K. intros y hy.
      pose proof (hK y hy) as v. pose proof (std_normal_pos y) as q.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ q)) in v.
      rewrite Rdist_0_r, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ q)).
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ q) (hu y)) as a.
      pose proof (Rmult_lt_compat_l _ _ _ p v) as b.
      assert (e : (G + 1) * (eps / (G + 1)) = eps).
      { cfield_paths. apply Rlt_neq; exact p. }
      assert (e2 : (G + 1) * std_normal y = G * std_normal y + std_normal y) by cring_paths.
      rewrite e, e2 in b. linarith. }
    split; intros eps he; refine (Trunc_functor (-1) _ (core eps he)); intros [K hK];
      exists (Rmax K 0); intros y hy; pose proof (Rmax_l K 0); pose proof (Rmax_r K 0).
    - apply hK. rewrite Rabs_pos_eq; linarith.
    - apply hK. rewrite Rabs_left1; linarith.
  Qed.

  (** * 2. Bounded solutions *)

  Section Bounded.

    Context (g k : R -> R) (M G : R).

    Lemma derivable_solution_normal `{lem : ExcludedMiddle} `{ua : Univalence}
        (hg : forall w, derivable_pt_lim g w (w * g w + k w)) (w : R)
      : derivable_pt_lim (fun v => g v * std_normal v) w (k w * std_normal w).
    Proof.
      refine (limit_value _ _ _ _ _
                (derivable_pt_lim_mult _ _ w _ _ (hg w) (derivable_std_normal w))).
      cring_paths.
    Qed.

    Theorem bounded_solution `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hg : forall w, derivable_pt_lim g w (w * g w + k w))
        (hG : forall w, Rabs (g w) ≤ G) (w : R) : Rabs (g w) * (1 + Rabs w) ≤ 2 * M.
    Proof.
      destruct (bounded_times_normal g G hG) as [ht hb].
      pose proof (stein_tail k (fun v => g v * std_normal v) M 0 hk (derivable_solution_normal hg)
                    ht hb w) as h.
      pose proof (std_normal_pos w) as q.
      rewrite Rdist_sym, Rdist_0_r, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ q)) in h.
      apply (Rmult_le_reg_r _ _ _ q).
      refine (Rle_rewrite_l _ h). cring_paths.
    Qed.

    Corollary solution_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hg : forall w, derivable_pt_lim g w (w * g w + k w))
        (hG : forall w, Rabs (g w) ≤ G) (w : R) : Rabs (g w) ≤ 2 * M.
    Proof.
      pose proof (bounded_solution hk hg hG w) as h.
      pose proof (Rmult_le_pos _ _ (Rabs_pos (g w)) (Rabs_pos w)).
      assert (e : Rabs (g w) * (1 + Rabs w) = Rabs (g w) + Rabs (g w) * Rabs w) by cring_paths.
      rewrite e in h. linarith.
    Qed.

    Corollary solution_mult_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hg : forall w, derivable_pt_lim g w (w * g w + k w))
        (hG : forall w, Rabs (g w) ≤ G) (w : R) : Rabs (w * g w) ≤ 2 * M.
    Proof.
      pose proof (bounded_solution hk hg hG w) as h. rewrite Rabs_mult.
      pose proof (Rabs_pos (g w)).
      assert (e : Rabs (g w) * (1 + Rabs w) = Rabs (g w) + Rabs w * Rabs (g w)) by cring_paths.
      rewrite e in h. linarith.
    Qed.

    Corollary solution_deriv_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hk : forall x, Rabs (k x) ≤ M) (hg : forall w, derivable_pt_lim g w (w * g w + k w))
        (hG : forall w, Rabs (g w) ≤ G) (w : R) : Rabs (w * g w + k w) ≤ 3 * M.
    Proof.
      pose proof (Rabs_triang (w * g w) (k w)). pose proof (solution_mult_bound hk hg hG w).
      pose proof (hk w). linarith.
    Qed.

  End Bounded.

End SteinBounded.

(** The bound at a constant solution [g = 0], [k = 0]. *)
Example bounded_solution_zero `{lem : ExcludedMiddle} `{ua : Univalence} (w : R)
  : Rabs ((fun _ : R => 0) w) * (1 + Rabs w) ≤ 2 * 0.
Proof.
  refine (bounded_solution (fun _ => 0) (fun _ => 0) 0 0 _ _ _ w).
  - intros x. rewrite Rabs_R0. apply Rle_refl.
  - intros v. refine (limit_value _ _ _ _ _ (derivable_pt_lim_const 0 v)). cring_paths.
  - intros v. rewrite Rabs_R0. apply Rle_refl.
Qed.
