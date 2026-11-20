(** Picard–Lindelöf: a local solution of [x' = f (t, x)], [x a = x₀], by the Banach fixed-point
    theorem on a closed ball of [C([a, b], Rⁿ)].

    The ball [‖x - x₀‖ ≤ δ] in the sup norm, around the constant map [x₀] ([picard_center]), is
    Functional/NormBall's [cball] in the Banach space of Functional/ContinuousMapsComplete, so
    it is complete; its points are the maps with [‖x t - x₀‖ ≤ δ] on [[a, b]]
    ([inball_cball]). Where [|f| ≤ M] and [f] is [L]-Lipschitz in its second argument there,
    Differential/PicardBounds' estimates make the Picard map [K] a map of the ball when
    [n M (b - a) ≤ δ] and a contraction of it, with constant [n L (b - a)], when that is below
    [1] ([iscontraction_picard_ball]). Its fixed point ([picard_fixed_point]) solves the
    initial value problem and stays in the ball ([picard_lindelof_ball]).

    For [f] bounded by [M] and [L]-Lipschitz on [[t₀, t₀ + T] × B̄_δ (x₀)], the time
    [T₀ = min {T, δ / (n M + 1), 1 / (n L + 1)}] ([picard_time]) is positive and meets both
    conditions, so a solution exists on [[t₀, t₀ + T₀]] ([picard_lindelof]). Teschl's
    [T₀ = min {T, δ / M}] needs no factor [n] and drops the condition [L T₀ < 1] by a
    weighted norm (his section 2.3); this file keeps his first proof. The field is continuous
    on all of [R × Rⁿ], where Teschl's is continuous on an open [U ⊆ Rⁿ⁺¹], and only times
    after [t₀] are treated.

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.2, Theorem 2.2
    (Picard–Lindelöf), p. 38, existence on [[t₀, t₀ + T₀]], with [T₀ < L⁻¹].

    Contents:
    1. The closed ball
    2. The contraction and its fixed point
    3. The local solution
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedRing OrderedField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import RealMetric CompactInterval CompactSubspace
  ContinuousMap CompleteMetric InnerNorm Hilbert Contraction.
From Quince.Functional Require Import Normed NormedInstances ContinuousMaps ContinuousMapsComplete
  NormBall.
From Quince.Differential Require Import PicardMap PicardBounds.

Local Open Scope hierarchy_scope.

Section PicardBall.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).
  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI nV).

  #[local] Instance isnormed_V : IsNormed V nV := isnormed_inner dot.
  #[local] Instance iscomplete_V : IsComplete (norm_dist nV) := iscomplete_dot.

  Local Notation nC := (sup_norm Rabs dI nV (compact_c_interval a b)).

  #[local] Instance isbanach_C : IsBanach C nC
    := isbanachmodule_cmap Rabs dI nV (compact_c_interval a b).

  Context (f : R -> V -> V) (cf : IsContinuousField f) (x0 : V).

  Local Notation K := (picard a b hab f x0 cf).

  (** * 1. The closed ball *)

  Definition picard_center : C := cmap_const Rabs dI nV x0.

  Context (delta : R) (delta0 : 0 ≤ delta).

  Local Notation Ball := (cball nC picard_center delta).

  Lemma inball_cball (x : C) : InBall a b x0 delta x <-> nC (x - picard_center) ≤ delta.
  Proof.
    split.
    - intro hx. exact (sup_norm_least Rabs dI nV (compact_c_interval a b) _ delta delta0 hx).
    - intros hx t.
      exact (Rle_trans _ _ _ (sup_norm_ge Rabs dI nV (compact_c_interval a b) _ t) hx).
  Qed.

  (** * 2. The contraction and its fixed point *)

  Context (M L : R) (M0 : 0 ≤ M) (L0 : 0 ≤ L)
    (hM : forall t y, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (f t y) ≤ M)
    (hL : forall t y z, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (z - x0) ≤ delta
          -> nV (f t y - f t z) ≤ L * nV (y - z))
    (hT : of_nat n * (M * (b - a)) ≤ delta) (hk : of_nat n * (L * (b - a)) < 1).

  (** [K] restricted to the ball. *)
  Definition picard_ball (p : Ball) : Ball
    := (K p.1; snd (cball_pred_iff nC picard_center delta _) (fst (inball_cball (K p.1))
                 (picard_maps_ball a b hab f x0 delta M L M0 L0 cf hM hT p.1
                    (snd (inball_cball p.1) (fst (cball_pred_iff nC picard_center delta _) p.2))))).

  #[local] Instance iscontraction_picard_ball
    : IsContraction (cball_dist nC picard_center delta) (of_nat n * (L * (b - a))) picard_ball.
  Proof.
    assert (ba : 0 ≤ b - a) by linarith.
    constructor.
    - exact (Rmult_le_pos _ _ (of_nat_nonneg n) (Rmult_le_pos _ _ L0 ba)).
    - exact hk.
    - intros p q.
      exact (picard_sup_lipschitz a b hab f x0 delta M L M0 L0 cf hL p.1 q.1
               (snd (inball_cball p.1) (fst (cball_pred_iff nC picard_center delta _) p.2))
               (snd (inball_cball q.1) (fst (cball_pred_iff nC picard_center delta _) q.2))).
  Qed.

  Theorem picard_fixed_point : {x : C & (K x = x) * InBall a b x0 delta x}%type.
  Proof.
    destruct (banach_fixed_point (cball_dist nC picard_center delta) _ picard_ball
                (tr (cball_center nC picard_center delta delta0))) as [[x hx] e].
    exact (x; (ap pr1 e, snd (inball_cball x) (fst (cball_pred_iff nC picard_center delta x) hx))).
  Qed.

  (** * 3. The local solution *)

  (** Teschl's Theorem 2.2 on [[a, b]], with [n L (b - a) < 1]. *)
  Theorem picard_lindelof_ball
    : {X : R -> V & solves_ivp f a b x0 X
                    * (forall t, a ≤ t -> t ≤ b -> nV (X t - x0) ≤ delta)}%type.
  Proof.
    destruct picard_fixed_point as [x [e hx]].
    refine (picard_sol a b hab f x0 cf x; (picard_fixed_solves a b hab f x0 cf x e, _)).
    intros t t1 t2. rewrite (picard_sol_at a b hab f x0 cf x e (t; (t1, t2))).
    exact (hx (t; (t1, t2))).
  Qed.

End PicardBall.

Section PicardTime.

  Context {n : nat} (T delta M L : R) (T0 : 0 < T) (delta0 : 0 < delta) (M0 : 0 ≤ M) (L0 : 0 ≤ L).

  (** The time [T₀]. *)
  Definition picard_time `{lem : ExcludedMiddle} `{ua : Univalence} : R
    := Rmin T (Rmin (delta / (of_nat n * M + 1)) (1 / (of_nat n * L + 1))).

  Lemma picard_time_le `{lem : ExcludedMiddle} `{ua : Univalence} : picard_time ≤ T.
  Proof. exact (Rmin_l _ _). Qed.

  Lemma picard_time_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < picard_time.
  Proof.
    pose proof (Rmult_le_pos _ _ (of_nat_nonneg (A := R) n) M0).
    pose proof (Rmult_le_pos _ _ (of_nat_nonneg (A := R) n) L0).
    refine (Rmin_pos _ _ T0 (Rmin_pos _ _ _ _)).
    - exact (Rdiv_pos _ _ delta0 (ltac:(linarith) : 0 < of_nat n * M + 1)).
    - exact (Rdiv_pos _ _ Rlt_0_1 (ltac:(linarith) : 0 < of_nat n * L + 1)).
  Qed.

  (** [N T₀ ≤ N (c / (N + 1)) < c] for [0 ≤ N] and [0 < c]. *)
  Lemma picard_time_scaled `{lem : ExcludedMiddle} `{ua : Univalence}
      (N c : R) (N0 : 0 ≤ N) (c0 : 0 < c) (h : picard_time ≤ c / (N + 1))
    : N * picard_time < c.
  Proof.
    assert (k1 : N * picard_time ≤ N * (c / (N + 1))) by exact (Rmult_le_compat_l _ _ _ N0 h).
    assert (k2 : (N + 1) * (c / (N + 1)) = c).
    { cfield_paths. repeat split; positivity. }
    assert (k3 : N * (c / (N + 1)) < (N + 1) * (c / (N + 1))).
    { refine (Rmult_lt_compat_r _ _ _ (Rdiv_pos _ _ c0 (ltac:(linarith) : 0 < N + 1)) _). linarith. }
    linarith.
  Qed.

  Lemma picard_time_ball `{lem : ExcludedMiddle} `{ua : Univalence} : of_nat n * (M * picard_time) ≤ delta.
  Proof.
    rewrite Rmult_assoc.
    refine (Rlt_le_incl _ _ (picard_time_scaled _ _ _ delta0 _)).
    - exact (Rmult_le_pos _ _ (of_nat_nonneg n) M0).
    - exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _)).
  Qed.

  Lemma picard_time_contraction `{lem : ExcludedMiddle} `{ua : Univalence} : of_nat n * (L * picard_time) < 1.
  Proof.
    rewrite Rmult_assoc.
    refine (picard_time_scaled _ _ (Rmult_le_pos _ _ (of_nat_nonneg n) L0) Rlt_0_1 _).
    exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _)).
  Qed.

End PicardTime.

(** The existence part of Teschl's Theorem 2.2, as his section 2.2 proves it: for [f] bounded by
    [M] and [L]-Lipschitz on [[t₀, t₀ + T] × B̄_δ (x₀)], a solution on [[t₀, t₀ + T₀]] that stays
    in [B̄_δ (x₀)]. It differs from the theorem in three ways: [T₀] is [picard_time], smaller
    than his [min {T, δ / M}], so that [n L T₀ < 1]; [f] is continuous on all of [R × Rⁿ], his
    case [U = Rⁿ⁺¹]; and only the interval forward of [t₀] is treated. *)
Theorem picard_lindelof `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat}
  (f : R -> fvec (R := R) n -> fvec (R := R) n) (cf : IsContinuousField f) (t0 : R)
  (x0 : fvec (R := R) n) (T delta M L : R) (T0 : 0 < T) (delta0 : 0 < delta) (M0 : 0 ≤ M)
  (L0 : 0 ≤ L)
  (hM : forall t y, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
        -> inner_norm dot (f t y) ≤ M)
  (hL : forall t y z, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
        -> inner_norm dot (z - x0) ≤ delta
        -> inner_norm dot (f t y - f t z) ≤ L * inner_norm dot (y - z))
  : {X : R -> fvec (R := R) n
     & solves_ivp f t0 (t0 + picard_time (n := n) T delta M L) x0 X
       * (forall t, t0 ≤ t -> t ≤ t0 + picard_time (n := n) T delta M L
          -> inner_norm dot (X t - x0) ≤ delta)}%type.
Proof.
  pose proof (picard_time_pos (n := n) T delta M L T0 delta0 M0 L0) as p0.
  pose proof (picard_time_le (n := n) T delta M L) as p1.
  assert (e : t0 + picard_time (n := n) T delta M L - t0 = picard_time (n := n) T delta M L)
    by cring_paths.
  assert (hab : t0 ≤ t0 + picard_time (n := n) T delta M L) by linarith.
  refine (picard_lindelof_ball t0 _ hab f cf x0 delta (Rlt_le_incl _ _ delta0) M L M0 L0
            (fun t y t1 t2 => hM t y t1 _) (fun t y z t1 t2 => hL t y z t1 _) _ _).
  - linarith.
  - linarith.
  - rewrite e. apply (picard_time_ball T delta M L); assumption.
  - rewrite e. apply (picard_time_contraction T delta M L); assumption.
Qed.

(** * 4. Examples *)

Example picard_center_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (a b : R) (x0 : fvec (R := R) n)
  (t : {s : R & closed_interval a b s})
  : picard_center a b x0 t = x0
  := idpath.

Example picard_time_at `{lem : ExcludedMiddle} `{ua : Univalence} (T delta M L : R)
  : picard_time (n := 0) T delta M L = Rmin T (Rmin (delta / (of_nat 0 * M + 1)) (1 / (of_nat 0 * L + 1)))
  := idpath.
