(** A [C¹] map [F : Rⁿ → Rⁿ] on an open [W] is Lipschitz on a ball about each point [x₀] of
    [W] ([c1_lipschitz_near]), and that ball, read as the region [R × B_d(x₀)] of
    Differential/PicardLocal, carries [F] as a continuous, locally Lipschitz autonomous field
    ([c1_region]), so Picard–Lindelöf on an open region applies to [y' = F(y)] near [x₀].

    The derivative of [F] is the matrix [D z] of its partials, whose rows are continuous
    (Differential/C1On). Near [x₀] each row of [D z] stays within [1] of the row of [D x₀], so
    [‖D z v‖ ≤ √B ‖v‖] with [B = Σᵢ (2 + 2 ‖D x₀ i‖²)] ([rows_bounded_near]), and the mean value
    inequality (Differential/MeanValueIneq) on the segments of the ball gives the Lipschitz
    bound [√B].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012), the
    remark after Theorem 2.2 and Problem 2.5, p. 38 (rendered 2026-11-20): [f ∈ C¹] is locally
    Lipschitz, with [|f(y) - f(x)| ≤ sup_{ε ∈ [0, 1]} ‖∂f/∂x (x + ε(y - x))‖ |x - y|]. Here [F]
    is autonomous, and the bound [√B] stands for the supremum on a ball about each point.

    Contents:
    1. A bound on the derivative near a point
    2. The Lipschitz bound on a ball
    3. The ball as an open region
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FiniteTypes FiniteDecidable.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt FrechetDerivative OpenVec VectorBounds.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Functional Require Import NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv FDerivEuclid MeanValueIneq CkOn C1On PicardBox
  PicardUnique PicardLocal UniformDerivAlong InverseFunctionRn.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. A bound on the derivative near a point *)

Section Bounds.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {m p : nat}.

  (** [matrix_bound A ≤ B] gives [‖A v‖ ≤ √B ‖v‖]. *)
  Lemma matrix_apply_norm_le (A : matrix (R := R) m p) (B : R) (B0 : 0 ≤ B)
      (hB : matrix_bound A ≤ B) (v : fvec (R := R) p)
    : inner_norm dot (matrix_apply A v) ≤ sqrt B * inner_norm dot v.
  Proof.
    pose proof (sqrt_pos B) as ps. pose proof (inner_norm_nonneg dot v) as nv.
    apply le_of_square_le.
    - exact (Rmult_le_pos _ _ ps nv).
    - assert (e : sqrt B * inner_norm dot v * (sqrt B * inner_norm dot v)
                  = (sqrt B * sqrt B) * (inner_norm dot v * inner_norm dot v))
        by cring_paths.
      rewrite e, (sqrt_sqrt B B0), !dot_norm_square.
      refine (Rle_trans _ _ _ (matrix_apply_bound A v) _).
      exact (Rmult_le_compat_r _ _ _ (dot_self_nonneg v) hB).
  Qed.

  (** Rows continuous at [x₀] keep [matrix_bound (D z)] below a fixed [B] near [x₀]. *)
  Lemma rows_bounded_near (D : fvec (R := R) p -> matrix (R := R) m p) (x0 : fvec (R := R) p)
      (hc : forall i, continuous_at_vec (fun z => D z i) x0)
    : merely {q : R & prod (0 < q)
                (forall z, dot (z - x0) (z - x0) < q
                 -> matrix_bound (D z) ≤ sum_fin m (fun i => 2 + 2 * dot (D x0 i) (D x0 i)))}.
  Proof.
    pose proof (finite_choice _ (fun _ => tt) (fun i => hc i 1 Rlt_0_1)) as hd.
    strip_truncations. apply tr.
    destruct (fin_common_radius m (fun i => (hd i).1) (fun i => fst (hd i).2)) as [q [pq hq]].
    refine (q; (pq, fun z hz => sum_fin_le m _ _ (fun i => _))).
    assert (ez : x0 + (z - x0) = z).
    { apply path_forall; intro k. change (x0 k + (z k + - x0 k) = z k). cring_paths. }
    pose proof (snd (hd i).2 (z - x0) (Rlt_le_trans _ _ _ hz (hq i))) as k.
    rewrite ez in k.
    assert (eu : (D z i - D x0 i) + D x0 i = D z i).
    { apply path_forall; intro j. change (D z i j + - D x0 i j + D x0 i j = D z i j). cring_paths. }
    pose proof (dot_plus_le (D z i - D x0 i) (D x0 i)) as h. rewrite eu in h.
    change (dot (D z i) (D z i) ≤ 2 + 2 * dot (D x0 i) (D x0 i)).
    refine (Rle_trans _ _ _ h _). apply Rplus_le_compat_r.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ _ (Rlt_le_incl _ _ k)) _);
      [linarith | right; cring_paths].
  Qed.

End Bounds.

Section LipschitzC1.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 2. The Lipschitz bound on a ball *)

  Theorem c1_lipschitz_near (W : V -> HProp) (oW : IsOpenVec W) (F : V -> V)
      (hF : IsCkMapOn W 1 F) (x0 : V) (w0 : W x0)
    : merely {d : R & {K : R & prod (prod (prod (0 < d) (0 ≤ K)) (forall z, nV (z - x0) < d -> W z))
                (forall u w, nV (u - x0) < d -> nV (w - x0) < d
                 -> nV (F u - F w) ≤ K * nV (u - w))}}.
  Proof.
    refine (Trunc_rec _ (deriv_of_isckmapon W oW 0 F hF)). intros [D [hd hc]].
    refine (Trunc_rec _ (rows_bounded_near D x0 (hc x0 w0))). intros [q [pq hq]].
    refine (Trunc_rec _ (oW x0 w0)). intros [r0 [pr0 hr0]].
    apply tr.
    pose proof (Rmin_glb_lt q r0 0 pq pr0) as pm.
    pose proof (Rmin_l q r0) as mq. pose proof (Rmin_r q r0) as mr.
    set (B := sum_fin n (fun i => 2 + 2 * dot (D x0 i) (D x0 i))) in *.
    assert (B0 : 0 ≤ B).
    { refine (sum_fin_nonneg n _ (fun i => _)). pose proof (dot_self_nonneg (D x0 i)). linarith. }
    assert (inW : forall z, nV (z - x0) < sqrt (Rmin q r0) -> prod (W z) (dot (z - x0) (z - x0) < q)).
    { intros z hz. pose proof (dot_lt_of_norm_lt (z - x0) (Rmin q r0) pm hz) as k. split.
      - assert (e : x0 + (z - x0) = z).
        { apply path_forall; intro j. change (x0 j + (z j + - x0 j) = z j). cring_paths. }
        rewrite <- e. apply hr0. linarith.
      - linarith. }
    refine (sqrt (Rmin q r0); (sqrt B; (sqrt_lt_pos (Rmin q r0) pm, sqrt_pos B, fun z hz => fst (inW z hz), _))).
    intros u w hu hw.
    pose proof (fun t t0 t1 => inW _ (segment_ball nV x0 u w (sqrt (Rmin q r0)) t hu hw t0 t1)) as seg.
    exact (mean_value_ineq nV nV F (fun z => matrix_apply (D z)) w u (sqrt B)
             (fun t t0 t1 => snd (fderiv_iff_deriv F _ _) (hd _ (fst (seg t t0 t1))))
             (fun t v t0 t1 => matrix_apply_norm_le _ B B0 (hq _ (snd (seg t t0 t1))) v)).
  Qed.

  (** * 3. The ball as an open region *)

  (** The region [R × B_d(x₀)]. *)
  Definition ball_region (x0 : V) (d : R) : R -> V -> Type := fun _ y => nV (y - x0) < d.

  Example ball_region_at (x0 y : V) (d t : R) : ball_region x0 d t y = (nV (y - x0) < d)
    := idpath.

  Lemma isopenregion_ball (x0 : V) (d : R) : IsOpenRegion (ball_region x0 d).
  Proof.
    intros t y hy. apply tr.
    refine ((d - nV (y - x0)) / 2; (_, fun s z _ hz => _)).
    - apply Rdiv_pos; [|exact Rlt_0_2]. unfold ball_region in hy. linarith.
    - unfold ball_region in *. pose proof (vec_norm_sub_tri z y x0) as tr.
      pose proof (Rhalf_lt_self (d - nV (y - x0))) as h.
      assert (p : 0 < d - nV (y - x0)) by linarith.
      pose proof (h p). linarith.
  Qed.

  (** A field Lipschitz on the whole ball is Lipschitz on every box inside it. *)
  Lemma islocallylipschitzfield_ball (x0 : V) (d K : R) (K0 : 0 ≤ K) (F : V -> V)
      (hL : forall u w, nV (u - x0) < d -> nV (w - x0) < d -> nV (F u - F w) ≤ K * nV (u - w))
    : IsLocallyLipschitzField (ball_region x0 d) (fun _ => F).
  Proof.
    intros c e z rho hbox. apply tr. refine (K; (K0, fun t y w t0 t1 hy hw => _)).
    exact (hL y w (hbox t y t0 t1 hy) (hbox t w t0 t1 hw)).
  Qed.

  Lemma continuousfield_ball (x0 : V) (d K : R) (K0 : 0 ≤ K) (F : V -> V)
      (hL : forall u w, nV (u - x0) < d -> nV (w - x0) < d -> nV (F u - F w) ≤ K * nV (u - w))
    (t : R) (y : V) (hy : ball_region x0 d t y)
    : IsContinuousFieldAt (fun _ => F) t y.
  Proof.
    unfold ball_region in hy. intros e pe. apply tr.
    assert (p1 : 0 < d - nV (y - x0)) by linarith.
    assert (pK : 0 < K + 1) by linarith.
    pose proof (Rdiv_pos e (K + 1) pe pK) as p2.
    pose proof (Rmin_glb_lt _ _ 0 p1 p2) as pm.
    refine (Rmin (d - nV (y - x0)) (e / (K + 1)); (pm, fun s z _ hz => _)).
    pose proof (Rmin_l (d - nV (y - x0)) (e / (K + 1))) as m1.
    pose proof (Rmin_r (d - nV (y - x0)) (e / (K + 1))) as m2.
    pose proof (vec_norm_sub_tri z y x0) as tr. rewrite (vec_norm_sub_sym z y) in tr.
    pose proof (hL y z hy ltac:(linarith)) as k.
    assert (k2 : K * nV (y - z) ≤ K * (e / (K + 1)))
      by (apply Rmult_le_compat_l; [exact K0 | linarith]).
    assert (k3 : K * (e / (K + 1)) < e).
    { assert (q : K * (e / (K + 1)) = e - e / (K + 1))
        by (cfield_paths; exact (Rlt_neq _ pK)).
      rewrite q. linarith. }
    linarith.
  Qed.

  (** A [C¹] map gives, about each point of its domain, a ball on which Picard–Lindelöf
      on an open region applies. *)
  Theorem c1_region (W : V -> HProp) (oW : IsOpenVec W) (F : V -> V)
      (hF : IsCkMapOn W 1 F) (x0 : V) (w0 : W x0)
    : merely {d : R & (0 < d) * (forall z, nV (z - x0) < d -> W z)
                * IsOpenRegion (ball_region x0 d)
                * (forall t y, ball_region x0 d t y -> IsContinuousFieldAt (fun _ => F) t y)
                * IsLocallyLipschitzField (ball_region x0 d) (fun _ => F)}%type.
  Proof.
    refine (Trunc_functor (-1) _ (c1_lipschitz_near W oW F hF x0 w0)).
    intros [d [K [[[pd K0] sW] hL]]].
    exact (d; (pd, sW, isopenregion_ball x0 d, continuousfield_ball x0 d K K0 F hL,
               islocallylipschitzfield_ball x0 d K K0 F hL)).
  Qed.

End LipschitzC1.

(** * 4. Examples *)

(** The centre lies in its ball. *)
Example ball_region_center `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (x0 : fvec (R := R) n) (d t : R) (pd : 0 < d) : ball_region x0 d t x0.
Proof.
  unfold ball_region. rewrite (group_inv_r (op := plus) x0), (inner_norm_zero dot). exact pd.
Qed.
