(** A [C¹] field is Lipschitz in [x] on every closed box inside its domain, Teschl's Problem
    2.5. Let [U ⊆ Rⁿ⁺¹] be open and [field_map f] of class [C¹] on [U]
    (Differential/FieldMap). On each box [[c, d] × B̄_ρ(z)] inside [U] the field [f] is
    Lipschitz in [x] ([islocallylipschitzfield_of_c1]), so [f] meets the hypotheses of
    Picard–Lindelöf on an open region ([c1_field_hypotheses]).

    The box is compact ([time_box_compact]): it is the image under [(y, t) ↦ (y, t)] of the
    product of a closed ball (Differential/ClosedBall) and [[c, d]] (Topology/CompactProduct,
    CompactBox). Near each of its points the rows of the matrix [D] of partials stay bounded
    (Differential/LipschitzC1), finitely many such balls cover the box, and so one [M] bounds
    [matrix_bound D] on it ([matrix_bound_on_box]). The segment between [(w, t)] and [(y, t)]
    stays in the box, and the mean value inequality (Differential/MeanValueIneq) gives
    [‖f(t, y) - f(t, w)‖ ≤ √M ‖y - w‖].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    Problem 2.5, pp. 38–39 (rendered 2026-11-20): [|f(y) - f(x)| ≤ sup_{ε ∈ [0, 1]}
    ‖∂f/∂x (x + ε(y - x))‖ |x - y|], and "a function [f ∈ C¹(U, Rⁿ)], [U ⊆ Rⁿ⁺¹], is locally
    Lipschitz continuous in the second argument, uniformly with respect to the first, and thus
    satisfies the hypothesis of Theorem 2.2". Here the bound is [√M] with [M] a bound on the
    sum of squares of the partials over the box, which bounds Teschl's supremum, and the
    local Lipschitz condition is the one of Differential/PicardLocal, a constant for each
    closed box inside [U].

    Contents:
    1. The closed box is compact
    2. A bound on the derivative over the box
    3. Lipschitz on every closed box
    4. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSnoc Notations Subsets OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt FrechetDerivative OpenVec VectorBounds.
From Quince.Topology Require Import InnerNorm Metric RealMetric SupMetric Compact CompactInterval
  CompactProduct CompactBox EuclideanCompact.
From Quince.Differential Require Import FDerivEuclid MeanValueIneq CkOn C1On Chart ClosedBall
  PicardBox PicardLocal UniformDerivAlong LipschitzC1 FieldMap.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section FieldLipschitz.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation W := (fvec (R := R) n.+1).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. The closed box is compact *)

  (** [[c, d] × B̄_ρ(z)] in [Rⁿ⁺¹], time last. *)
  Definition time_box (c d : R) (z : V) (rho : R) : W -> HProp
    := fun w => Build_HProp ((c ≤ w (inr tt)) * (w (inr tt) ≤ d)
                             * (dot ((fun i => w (inl i)) - z) ((fun i => w (inl i)) - z) ≤ rho * rho))%type.

  Lemma time_box_compact (c d : R) (z : V) (rho : R)
    : @IsCompact W (open_fvec n.+1) (time_box c d z rho).
  Proof.
    assert (cB : @IsCompact V (open_metric sup_dist) (vec_closed_ball z rho)).
    { refine (compact_of_coarser (open_fvec n) _ _ _ (vec_closed_ball_compact z rho)).
      intros U oU. exact (snd (isopenvec_iff_open U) (fst (open_sup_iff_inner U) oU)). }
    pose proof (compact_prod sup_dist Rdist _ _ cB (compact_interval c d)) as cK.
    pose proof (@compact_image _ (open_metric (max_dist sup_dist Rdist)) _ (open_metric sup_dist)
                  vec_snoc _ _ cK) as cI.
    refine (compact_of_coarser (open_metric sup_dist) _ _ _ (compact_ext _ _ cI _ _)).
    - intros U oU. exact (snd (open_sup_iff_inner U) (fst (isopenvec_iff_open U) oU)).
    - intros w k. strip_truncations. destruct k as [[y t] [[ky [kt1 kt2]] p]]. destruct p.
      exact (kt1, kt2, ky).
    - intros w [[k1 k2] k3]. refine (tr ((fun i => w (inl i), w (inr tt)); ((k3, (k1, k2)), _))).
      apply path_forall. intros [i | []]; reflexivity.
  Qed.

  (** For [ρ ≥ 0], [‖v‖ ≤ ρ] is [v · v ≤ ρ²]. *)
  Lemma norm_le_radius_iff_dot (rho : R) (r0 : 0 ≤ rho) (v : V) : nV v ≤ rho <-> dot v v ≤ rho * rho.
  Proof.
    pose proof (inner_norm_nonneg dot v) as p. rewrite <- (dot_norm_square v). split; intro h.
    - exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ p h) (Rmult_le_compat_r _ _ _ r0 h)).
    - exact (le_of_square_le _ _ r0 h).
  Qed.

  (** The box holds the segment between two of its points at one time. *)
  Lemma segment_time_box (c d : R) (z : V) (rho t : R) (y w : V) (r0 : 0 ≤ rho)
      (t1 : c ≤ t) (t2 : t ≤ d) (hy : nV (y - z) ≤ rho) (hw : nV (w - z) ≤ rho)
      (s : R) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    : time_box c d z rho (fin_snoc w t + scalar s (fin_snoc y t - fin_snoc w t)).
  Proof.
    rewrite snoc_minus.
    assert (e : fin_snoc w t + scalar s (fin_snoc (y - w) (t - t))
                = fin_snoc (w + scalar s (y - w)) t).
    { apply path_forall; intros [j | []];
        [reflexivity | change (t + s * (t + - t) = t); cring_paths]. }
    rewrite e. refine (t1, t2, fst (norm_le_radius_iff_dot rho r0 _) _).
    apply Rle_of_lt_plus. intros eps peps.
    exact (segment_ball nV z y w (rho + eps) s ltac:(linarith) ltac:(linarith) s0 s1).
  Qed.

  (** * 2. A bound on the derivative over the box *)

  (** Rows continuous on [U] keep [matrix_bound (D w)] below one [M] on a closed box inside
      [U]: each point has a ball with a bound, and finitely many balls cover the box. *)
  Lemma matrix_bound_on_box (U : W -> HProp) (D : W -> matrix (R := R) n n.+1)
      (hc : forall w, U w -> forall i, continuous_at_vec (fun z => D z i) w)
      (c d : R) (z : V) (rho : R) (sub : subset (time_box c d z rho) U)
    : merely {M : R & (0 ≤ M) * (forall w, time_box c d z rho w -> matrix_bound (D w) ≤ M)}%type.
  Proof.
    pose (I := {p : W & {r : R & {B : R & ((0 < r)
                 * (forall w, vec_open_ball p r w -> matrix_bound (D w) ≤ B))%type}}}).
    assert (cov : covers (fun i : I => vec_open_ball i.1 i.2.1) (time_box c d z rho)).
    { intros w kw. refine (Trunc_functor (-1) _ (rows_bounded_near D w (hc w (sub w kw)))).
      intros [q [pq hq]].
      pose proof (Rmin_pos _ _ Rlt_0_1 pq) as pr.
      pose proof (Rmin_l 1 q) as m1. pose proof (Rmin_r 1 q) as m2.
      assert (rr : Rmin 1 q * Rmin 1 q ≤ q).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pr) m1) _).
        assert (e : Rmin 1 q * 1 = Rmin 1 q) by cring_paths. rewrite e. exact m2. }
      refine ((w; (Rmin 1 q; (_; (pr, fun y hy => hq y (Rlt_le_trans _ _ _ hy rr))))); _).
      change (dot (w - w) (w - w) < Rmin 1 q * Rmin 1 q).
      assert (e : w - w = 0) by (apply path_forall; intro j; change (w j + - w j = 0); cring_paths).
      rewrite e, dot_zero_l. exact (Rmult_lt_0_compat _ _ pr pr). }
    pose proof (time_box_compact c d z rho I _ (fun i => isopenvec_open_ball i.1 i.2.1) cov) as h.
    strip_truncations. destruct h as [l hl].
    pose proof (list_common_bound
                  (fun (i : I) M => forall w, vec_open_ball i.1 i.2.1 w -> matrix_bound (D w) ≤ M)
                  (fun i x y xy hx w hw => Rle_trans _ _ _ (hx w hw) xy)
                  (fun i => tr (i.2.2.1; snd i.2.2.2)) l) as hM.
    strip_truncations. destruct hM as [M hM].
    apply tr. refine (Rmax 0 M; (Rmax_l _ _, fun w kw => _)).
    refine (Trunc_rec _ (hl w kw)). intros [i [il hw]].
    exact (Rle_trans _ _ _ (hM i il w hw) (Rmax_r _ _)).
  Qed.

  (** * 3. Lipschitz on every closed box *)

  Context (U : W -> HProp) (oU : IsOpenVec U) (f : R -> V -> V)
    (hf : IsCkMapOn U 1 (field_map f)).

  (** Teschl's Problem 2.5: a [C¹] field is Lipschitz in [x] on every closed box inside [U]. *)
  Theorem islocallylipschitzfield_of_c1
    : IsLocallyLipschitzField (fun t y => U (fin_snoc y t)) f.
  Proof.
    intros c d z rho hbox.
    destruct (Rle_lt_dec 0 rho) as [r0 | r0].
    2: { apply tr. refine (0; (Rle_refl 0, fun t y w _ _ hy _ => _)).
         pose proof (inner_norm_nonneg dot (y - z)). apply Empty_rec. linarith. }
    assert (sub : subset (time_box c d z rho) U).
    { intros w [[k1 k2] k3].
      assert (e : fin_snoc (fun i => w (inl i)) (w (inr tt)) = w)
        by (apply path_forall; intros [i | []]; reflexivity).
      rewrite <- e. exact (hbox _ _ k1 k2 (snd (norm_le_radius_iff_dot rho r0 _) k3)). }
    refine (Trunc_rec _ (deriv_of_isckmapon U oU 0 _ hf)). intros [D [hd hc]].
    refine (Trunc_functor (-1) _ (matrix_bound_on_box U D hc c d z rho sub)). intros [M [M0 hM]].
    refine (sqrt M; (sqrt_pos M, fun t y w t1 t2 hy hw => _)).
    pose proof (segment_time_box c d z rho t y w r0 t1 t2 hy hw) as inK.
    rewrite <- (norm_snoc_same_time y w t).
    exact (mean_value_ineq (inner_norm (dot (n := n.+1))) nV (field_map f)
             (fun p => matrix_apply (D p)) (fin_snoc w t) (fin_snoc y t) (sqrt M)
             (fun s s0 s1 => snd (fderiv_iff_deriv _ _ _) (hd _ (sub _ (inK s s0 s1))))
             (fun s v s0 s1 => matrix_apply_norm_le _ M M0 (hM _ (inK s s0 s1)) v)).
  Qed.

  (** The hypotheses of Picard–Lindelöf on an open region (Differential/PicardLocal). *)
  Theorem c1_field_hypotheses
    : IsOpenRegion (fun t y => U (fin_snoc y t))
      * (forall t y, U (fin_snoc y t) -> IsContinuousFieldAt f t y)
      * IsLocallyLipschitzField (fun t y => U (fin_snoc y t)) f.
  Proof.
    exact (isopenregion_of_isopenvec U oU, continuousfield_of_c1 U oU f hf,
           islocallylipschitzfield_of_c1).
  Qed.

End FieldLipschitz.

(** * 4. Example *)

(** The box [[0, 1] × B̄_1(0)] of [R²] holds the point [x = 0] at time [t = 1/2]. *)
Example time_box_point `{lem : ExcludedMiddle} `{ua : Univalence}
  : time_box (n := 1) 0 1 0 1 (fin_snoc (fun _ => 0) (1 / 2)).
Proof.
  assert (h : 0 < 1 / 2) by (apply Rdiv_pos; [exact Rlt_0_1 | exact Rlt_0_2]).
  refine (Rlt_le_incl _ _ h, Rlt_le_incl _ _ (Rhalf_lt_self 1 Rlt_0_1), _).
  change ((0 : R) + (0 + - 0) * (0 + - 0) ≤ 1 * 1). pose proof Rlt_0_1. linarith.
Qed.
