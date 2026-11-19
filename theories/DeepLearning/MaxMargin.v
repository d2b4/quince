(** The maximum-margin separator of separable data. For points
    [xᵢ] (labels folded in), the hard-margin problem minimises [‖w‖²]
    over the set [{w : ⟨xᵢ, w⟩ ≥ 1 ∀ i}] ([margin_set]). That set is
    convex, closed (an intersection of the superlevel sets
    [{⟨xᵢ, w⟩ ≥ 1}] of the bounded functionals [⟨xᵢ, -⟩]), and, for
    separable data, inhabited: a separator [w*] scaled by
    [Σᵢ 1/⟨xᵢ, w*⟩]. So its nearest point to [0], from section 12's
    [NearestExists.nearest_point], is the solution [ŵ]
    ([max_margin_exists]), unique by [NearestPoint.nearest_unique]
    ([max_margin_unique]). No direction has a larger margin
    ([max_margin_optimal]): if every [⟨xᵢ, w⟩ ≥ γ > 0] then
    [w / γ] is feasible, so [γ² ‖ŵ‖² ≤ ‖w‖²]. With one point, [ŵ ≠ 0]
    ([max_margin_pos]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: the hard-margin SVM problem, eq. 4 in
    Theorem 3, p. 4, which the paper takes as given. The existence is
    under [ExcludedMiddle] and [HasTrChoice 0 nat].

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations
  OrderedSquares Projective CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Convex.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Topology Require Import Compact InnerNorm Hilbert NearestPoint
  NearestExists LinearFunctional MetricClosed.
From Quince.DeepLearning Require Import LogisticSeparable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section MaxMargin.

  Definition margin_set `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d) : HProp
    := Build_HProp (forall i, 1 ≤ dot (X i) w).

  Example margin_set_at `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d)
    : margin_set X w = Build_HProp (forall i, 1 ≤ dot (X i) w)
    := idpath.

  Lemma convex_margin_set `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) : IsConvex R (margin_set X).
  Proof.
    intros x y t hx hy h0 h1 i. cbn in hx, hy |- *. rewrite dot_plus_r, !dot_scalar_r.
    pose proof (hx i) as a. pose proof (hy i) as b.
    assert (k1 : t * 1 ≤ t * dot (X i) x) by (apply Rmult_le_compat_l; assumption).
    assert (k2 : (1 - t) * 1 ≤ (1 - t) * dot (X i) y)
      by (apply Rmult_le_compat_l; [linarith | assumption]).
    rewrite !Rmult_1_r in k1, k2. linarith.
  Qed.

  Lemma closed_margin_set `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      : closed (H0 := open_V dot) (margin_set X).
  Proof.
    exact (closed_forall (inner_dist dot) (fun i w => Build_HProp (1 ≤ dot (X i) w))
             (fun i => closed_superlevel (inner_dist dot) _
                         (continuous_of_bounded dot (dot (X i)) (isbounded_inner dot (X i))) 1)).
  Qed.

  (** A separator [w*] scaled by [Σᵢ 1/⟨xᵢ, w*⟩] has every margin at
      least [1]. *)
  Lemma margin_set_inhabited `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      (sep : IsSeparable X) : {w : fvec (R := R) d & (margin_set X) w}.
  Proof.
    destruct sep as [ws hs]. set (c := sum_fin N (fun i => / dot (X i) ws)).
    exists (scalar c ws). intro i. cbn. rewrite dot_scalar_r. pose proof (hs i) as g.
    assert (hc : / dot (X i) ws ≤ c)
      by exact (sum_fin_term_le N _ (fun k => Rlt_le_incl _ _ (Rinv_pos _ (hs k))) i).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ g) hc) as k.
    assert (e : / dot (X i) ws * dot (X i) ws = 1) by (cfield_paths; repeat split; positivity).
    rewrite e in k. exact k.
  Qed.

  (** [ŵ] solves the hard-margin problem [min ‖w‖² s.t. ⟨xᵢ, w⟩ ≥ 1]. *)
  Definition IsMaxMargin `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) : Type
    := margin_set X wh * (forall w, (margin_set X) w -> dot wh wh ≤ dot w w).

  Example ismaxmargin_at `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
    : IsMaxMargin X wh
      = ((forall i, 1 ≤ dot (X i) wh)
         * (forall w, (forall i, 1 ≤ dot (X i) w) -> dot wh wh ≤ dot w w))%type
    := idpath.

  Lemma norm_le_iff_dot `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (v w : fvec (R := R) d)
    : inner_norm dot v ≤ inner_norm dot w <-> dot v v ≤ dot w w.
  Proof.
    rewrite <- (inner_norm_square dot v), <- (inner_norm_square dot w). split; intro h.
    - exact (square_le _ _ (inner_norm_nonneg dot v) h).
    - exact (le_of_square_le _ _ (inner_norm_nonneg dot w) h).
  Qed.

  Lemma max_margin_nearest `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
    : IsMaxMargin X wh <-> IsNearest dot (margin_set X) 0 wh.
  Proof.
    assert (e : forall v : fvec (R := R) d, inner_dist dot 0 v = inner_norm dot v).
    { intro v. unfold inner_dist.
      assert (z : (0 : fvec (R := R) d) - v = - v)
        by (apply path_forall; intro j; exact (Rplus_0_l _)).
      rewrite z. exact (inner_norm_neg dot v). }
    split.
    - intros [hm ho]. refine (hm, _). intros z hz. rewrite !e.
      exact (snd (norm_le_iff_dot wh z) (ho z hz)).
    - intros [hm ho]. refine (hm, _). intros z hz. apply (fst (norm_le_iff_dot wh z)).
      rewrite <- !e. exact (ho z hz).
  Qed.

  Theorem max_margin_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      `{HasTrChoice 0 nat} (sep : IsSeparable X)
    : {wh : fvec (R := R) d & (IsMaxMargin X) wh}.
  Proof.
    destruct (nearest_point dot (margin_set X) (convex_margin_set X) (closed_margin_set X)
                (tr (margin_set_inhabited X sep)) 0) as [wh hwh].
    exact (wh; snd (max_margin_nearest X wh) hwh).
  Qed.

  Theorem max_margin_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh wh' : fvec (R := R) d)
    : IsMaxMargin X wh -> (IsMaxMargin X) wh' -> wh = wh'.
  Proof.
    intros h h'. exact (nearest_unique dot (margin_set X) (convex_margin_set X) 0 wh wh'
                          (fst (max_margin_nearest X wh) h) (fst (max_margin_nearest X wh') h')).
  Qed.

  (** With one point, [ŵ ≠ 0]: [1 ≤ ⟨x, ŵ⟩² ≤ ‖x‖² ‖ŵ‖²]. *)
  Lemma max_margin_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      (i0 : Fin N) (wh : fvec (R := R) d) (hwh : IsMaxMargin X wh)
    : 0 < dot wh wh.
  Proof.
    set (x := X i0). pose proof (fst hwh i0 : 1 ≤ dot x wh) as h1.
    pose proof (inner_cauchy_schwarz dot x wh) as cs.
    pose proof (square_le _ _ (Rlt_le_incl _ _ Rlt_0_1) h1) as sq. rewrite Rmult_1_l in sq.
    assert (nx : 0 ≤ dot x x) by (rewrite <- (inner_norm_square dot x);
      exact (Rmult_le_pos _ _ (inner_norm_nonneg dot x) (inner_norm_nonneg dot x))).
    assert (nw : 0 ≤ dot wh wh) by (rewrite <- (inner_norm_square dot wh);
      exact (Rmult_le_pos _ _ (inner_norm_nonneg dot wh) (inner_norm_nonneg dot wh))).
    apply (pos_of_mult_pos_l (dot x x + 1)); [pose proof Rlt_0_1; linarith|].
    rewrite Rmult_plus_distr_r, Rmult_1_l. pose proof Rlt_0_1. linarith.
  Qed.

  (** No direction has a larger margin: if every [⟨xᵢ, w⟩ ≥ γ > 0]
      then [γ² ‖ŵ‖² ≤ ‖w‖²]. *)
  Theorem max_margin_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      (wh : fvec (R := R) d) (hwh : IsMaxMargin X wh)
    (w : fvec (R := R) d) (g : R) (hg : 0 < g) (hw : forall i, g ≤ dot (X i) w)
    : g * g * dot wh wh ≤ dot w w.
  Proof.
    assert (gi : 0 < / g) by exact (Rinv_pos _ hg).
    assert (hm : margin_set X (scalar (/ g) w)).
    { intro i. cbn. rewrite dot_scalar_r.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ gi) (hw i)) as k.
      assert (e : / g * g = 1) by (cfield_paths; repeat split; positivity).
      rewrite e in k. exact k. }
    pose proof (snd hwh _ hm) as k. rewrite dot_scalar_l, dot_scalar_r in k.
    assert (gg : 0 ≤ g * g) by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hg hg)).
    pose proof (Rmult_le_compat_l _ _ _ gg k) as k2.
    assert (e : g * g * (/ g * (/ g * dot w w)) = dot w w)
      by (cfield_paths; repeat split; positivity).
    rewrite e in k2. exact k2.
  Qed.

End MaxMargin.
