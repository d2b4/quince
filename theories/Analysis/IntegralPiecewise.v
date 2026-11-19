(** Changing a function at the ends of an interval does not change its
    integral. If [f] vanishes on the open interval [(u, v)], then for
    any [δ ≤ (v - u) / 2] the three pieces [[u, u + δ]],
    [[u + δ, v - δ]] and [[v - δ, v]] carry the bounds [± K], [0] and
    [± K] with [K = |f u| + |f v|], so lower and upper sums around [0]
    differ by [4 K δ], as small as wanted: [f] is integrable on [[u, v]]
    with integral [0]. Hence a function agreeing on [(u, v)] with an
    integrable [g] is integrable with the same integral. Piecewise
    defined functions, such as densities with a jump, are integrated
    piece by piece this way.

    Original.

    Contents:
    1. Vanishing on an open interval
    2. Agreeing on an open interval

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Abs AbsTriangle.
From Quince.Analysis Require Import Sequences IntermediateValue DarbouxSums DarbouxAlgebra Integral
  IntegralLinear.
Local Open Scope hierarchy_scope.

(** * 1. Vanishing on an open interval *)

Section Vanish.

  Context (f : R -> R) (u v : R) (uv : u < v) (h : forall x, u < x -> x < v -> f x = 0).

  Let K `{lem : ExcludedMiddle} `{ua : Univalence} : R := Rabs (f u) + Rabs (f v).

  Lemma K_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ K.
  Proof. exact (Rle_rewrite_l (Rplus_0_l 0) (Rplus_le_compat _ _ _ _ (Rabs_pos _) (Rabs_pos _))). Qed.

  Lemma bound_u `{lem : ExcludedMiddle} `{ua : Univalence} : prod (- K ≤ f u) (f u ≤ K).
  Proof.
    split.
    - refine (Rle_trans _ _ _ (Ropp_le_contravar _ _ _) (Rabs_opp_le (f u))).
      exact (Rle_plus_nonneg _ _ (Rabs_pos _)).
    - exact (Rle_trans _ _ _ (Rle_abs _) (Rle_plus_nonneg _ _ (Rabs_pos _))).
  Qed.

  Lemma bound_v `{lem : ExcludedMiddle} `{ua : Univalence} : prod (- K ≤ f v) (f v ≤ K).
  Proof.
    split.
    - refine (Rle_trans _ _ _ (Ropp_le_contravar _ _ _) (Rabs_opp_le (f v))).
      exact (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg _ _ (Rabs_pos _))).
    - exact (Rle_trans _ _ _ (Rle_abs _)
               (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg _ _ (Rabs_pos _)))).
  Qed.

  Lemma bound_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : u < y) (hy' : y < v) : prod (- K ≤ f y) (f y ≤ K).
  Proof.
    rewrite (h y hy hy'). pose proof K_nonneg as k0.
    exact (Rle_rewrite_r Ropp_0 (Ropp_le_contravar _ _ k0), k0).
  Qed.

  Lemma half_gap_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < (v - u) / 2.
  Proof. exact (Rhalf_pos _ (Rlt_minus_pos _ _ uv)). Qed.

  Theorem squeezed_zero_open `{lem : ExcludedMiddle} `{ua : Univalence} : squeezed f u v 0.
  Proof.
    intros eps he.
    pose proof K_nonneg as k0.
    pose proof (Rle_lt_trans _ _ _ k0 (Rlt_plus_pos K 1 Rlt_0_1)) as k1.
    pose proof Rlt_0_2 as p2. pose proof (Rmult_lt_0_compat _ _ p2 p2) as p4.
    set (d := Rmin ((v - u) / 2) (eps / (2 * 2 * (K + 1)))).
    pose proof (Rmin_pos _ _ half_gap_pos (Rdiv_pos _ _ he (Rmult_lt_0_compat _ _ p4 k1))) as pd.
    assert (d1 : u + d < v).
    { refine (Rle_lt_trans _ _ _ (Rplus_le_compat_l u _ _ (Rmin_l _ _)) _).
      refine (Rlt_rewrite_r _ (Rplus_lt_compat_l u _ _ (Rhalf_lt_self _ (Rlt_minus_pos _ _ uv)))).
      cring_paths. }
    assert (d2 : u < v - d).
    { refine (Rlt_le_trans _ (v - (v - u) / 2) _ _
                (Rplus_le_compat_l v _ _ (Ropp_le_contravar _ _ (Rmin_l _ _)))).
      refine (Rlt_rewrite_l _ (Rplus_lt_compat_l v _ _ (Ropp_lt_contravar _ _
                (Rhalf_lt_self _ (Rlt_minus_pos _ _ uv))))).
      cring_paths. }
    assert (d3 : u + d ≤ v - d).
    { refine (Rle_trans _ (u + (v - u) / 2) _ (Rplus_le_compat_l u _ _ (Rmin_l _ _)) _).
      refine (Rle_rewrite_l (x := v - (v - u) / 2) _
                (Rplus_le_compat_l v _ _ (Ropp_le_contravar _ _ (Rmin_l _ _)))).
      cfield_paths. exact (Rlt_neq _ p2). }
    pose proof (Rlt_plus_pos u d pd) as l1. pose proof (Rminus_lt_self v d pd) as l2.
    (* bounds on the three pieces *)
    assert (b1 : forall y, u ≤ y -> y ≤ u + d -> prod (- K ≤ f y) (f y ≤ K)).
    { intros y [hy | hy] hy'.
      - exact (bound_zero y hy (Rle_lt_trans _ _ _ hy' d1)).
      - exact (transport (fun z => prod (- K ≤ f z) (f z ≤ K)) hy bound_u). }
    assert (b2 : forall y, u + d ≤ y -> y ≤ v - d -> prod (0 ≤ f y) (f y ≤ 0)).
    { intros y hy hy'.
      rewrite (h y (Rlt_le_trans _ _ _ l1 hy) (Rle_lt_trans _ _ _ hy' l2)).
      exact (Rle_refl 0, Rle_refl 0). }
    assert (b3 : forall y, v - d ≤ y -> y ≤ v -> prod (- K ≤ f y) (f y ≤ K)).
    { intros y hy [hy' | hy'].
      - exact (bound_zero y (Rlt_le_trans _ _ _ d2 hy) hy').
      - exact (transport (fun z => prod (- K ≤ f z) (f z ≤ K)) hy'^ bound_v). }
    pose proof (Rlt_le_incl _ _ l1) as m1. pose proof (Rlt_le_incl _ _ l2) as m3.
    apply tr.
    exists ((- K) * (u + d - u) + (0 * (v - d - (u + d)) + (- K) * (v - (v - d)))).
    exists (K * (u + d - u) + (0 * (v - d - (u + d)) + K * (v - (v - d)))).
    refine (((lower_sum_concat f u (u + d) v _ _
                (lower_sum_one f u (u + d) _ m1 (fun y k1 k2 => fst (b1 y k1 k2)))
                (lower_sum_concat f (u + d) (v - d) v _ _
                   (lower_sum_one f _ _ _ d3 (fun y k1 k2 => fst (b2 y k1 k2)))
                   (lower_sum_one f _ _ _ m3 (fun y k1 k2 => fst (b3 y k1 k2))))),
             (upper_sum_concat f u (u + d) v _ _
                (upper_sum_one f u (u + d) _ m1 (fun y k1 k2 => snd (b1 y k1 k2)))
                (upper_sum_concat f (u + d) (v - d) v _ _
                   (upper_sum_one f _ _ _ d3 (fun y k1 k2 => snd (b2 y k1 k2)))
                   (upper_sum_one f _ _ _ m3 (fun y k1 k2 => snd (b3 y k1 k2)))))), _).
    pose proof (Rmult_le_pos _ _ k0 (Rlt_le_incl _ _ (Rplus_lt_0_compat _ _ pd pd))) as kd.
    refine ((_, _), _).
    - refine (Rle_rewrite_l (x := - (K * (d + d))) _ _); [cring_paths |].
      exact (Rle_rewrite_r Ropp_0 (Ropp_le_contravar _ _ kd)).
    - refine (Rle_rewrite_r (y := K * (d + d)) _ kd). cring_paths.
    - refine (Rlt_rewrite_l (x := 2 * 2 * K * d) _ _); [cring_paths |].
      refine (Rlt_le_trans _ (2 * 2 * (K + 1) * d) _ _ _).
      + exact (Rmult_lt_compat_r _ _ _ pd (Rmult_lt_compat_l _ _ _ p4 (Rlt_plus_pos K 1 Rlt_0_1))).
      + pose proof (Rmult_lt_0_compat _ _ p4 k1) as pk.
        refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pk) (Rmin_r _ _)) _).
        right. cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

End Vanish.

(** * 2. Agreeing on an open interval *)

Lemma squeezed_degenerate `{ua : Univalence} (f : R -> R) (u : R) : squeezed f u u 0.
Proof.
  intros eps he. apply tr. exists 0, 0.
  refine ((lower_nil u, upper_nil u), ((Rle_refl 0, Rle_refl 0), _)).
  refine (Rlt_rewrite_l _ he). cring_paths.
Qed.

Lemma squeezed_zero_open_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (u v : R) (uv : u ≤ v)
  (h : forall x, u < x -> x < v -> f x = 0) : squeezed f u v 0.
Proof.
  destruct uv as [lt | e].
  - exact (squeezed_zero_open f u v lt h).
  - destruct e. exact (squeezed_degenerate f u).
Qed.

Theorem squeezed_agree_open `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (u v : R) (uv : u ≤ v)
  (h : forall x, u < x -> x < v -> f x = g x) (pg : Riemann_integrable g u v)
  : squeezed f u v (RiemannInt g u v pg).
Proof.
  assert (z : squeezed (fun y => f y - g y) u v 0).
  { refine (squeezed_zero_open_le _ u v uv (fun x h1 h2 => _)).
    rewrite (h x h1 h2). exact (Rplus_opp_r _). }
  pose proof (squeezed_plus _ _ u v _ _ z (integrable_squeezed g u v pg)) as s.
  refine (squeezed_ext _ f u v _ (fun y => _) (transport (squeezed _ u v) (Rplus_0_l _) s)).
  cring_paths.
Qed.

Corollary Riemann_integrable_agree_open `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (u v : R) (uv : u ≤ v)
  (h : forall x, u < x -> x < v -> f x = g x) (pg : Riemann_integrable g u v)
  : Riemann_integrable f u v.
Proof. exact (squeeze_integrable f u v _ (squeezed_agree_open f g u v uv h pg)). Qed.

Corollary RiemannInt_agree_open `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (u v : R) (uv : u ≤ v)
  (h : forall x, u < x -> x < v -> f x = g x) (pf : Riemann_integrable f u v)
  (pg : Riemann_integrable g u v)
  : RiemannInt f u v pf = RiemannInt g u v pg.
Proof. exact (RiemannInt_squeeze f u v _ pf (squeezed_agree_open f g u v uv h pg)). Qed.
