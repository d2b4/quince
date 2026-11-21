(** A time-dependent field [f : R × Rⁿ → Rⁿ] read as a map [field_map f] of [Rⁿ⁺¹], time
    last, and what its regularity there gives in the form of Differential/PicardLocal. An
    open set [U] of [Rⁿ⁺¹] (Analysis/OpenVec) is an open region of [R × Rⁿ]
    ([isopenregion_of_isopenvec]); continuity of [field_map f] at [(y, t)] is joint continuity
    of [f] at [(t, y)] ([continuousfield_of_continuous]); a derivative [L] of [field_map f] at
    [(y, t)] gives the derivative [v ↦ L (v, 0)] of [f t] at [y] ([deriv_x_of_deriv]). For
    [f ∈ C¹(U)] these give continuity at the points of [U] ([continuousfield_of_c1]) and the
    partial derivative in [x] from the matrix of partials, whose rows are continuous on [U]
    ([deriv_x_of_c1]). A point [(y, t)] of [Rⁿ⁺¹] is [fin_snoc y t].

    Written here, for the setting of G. Teschl, *Ordinary Differential Equations and
    Dynamical Systems*, the author's preliminary version of the AMS book (preface dated April
    2012), Theorem 2.2 and Problem 2.5, pp. 38–39 (rendered 2026-11-20): [f ∈ C(U, Rⁿ)] for an
    open [U ⊆ Rⁿ⁺¹], with [∂f/∂x] the Jacobian in the second argument. None of the results
    here is numbered in Teschl. Teschl puts time first; here it is the last coordinate.

    Contents:
    1. The field as a map of [Rⁿ⁺¹]
    2. Open sets of [Rⁿ⁺¹] as open regions
    3. Continuity
    4. The derivative in [x]
    5. A [C¹] field
    6. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSnoc Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import FrechetDerivative OpenVec VecChainRule.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import FDerivEuclid CkOn CkOnCompose C1On PicardBox PicardLocal
  InverseFunctionRn CurveNormBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section FieldMap.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation W := (fvec (R := R) n.+1).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. The field as a map of [Rⁿ⁺¹] *)

  (** [f(t, x)] read at [w = (x, t)], time last. *)
  Definition field_map (f : R -> V -> V) (w : W) : V := f (w (inr tt)) (fun i => w (inl i)).

  Example field_map_snoc (f : R -> V -> V) (t : R) (y : V) : field_map f (fin_snoc y t) = f t y
    := idpath.

  Lemma dot_snoc (y : V) (t : R) : dot (fin_snoc y t) (fin_snoc y t) = dot y y + t * t.
  Proof. reflexivity. Qed.

  Lemma snoc_minus (z y : V) (s t : R) : fin_snoc z s - fin_snoc y t = fin_snoc (z - y) (s - t).
  Proof. apply path_forall; intros [j|[]]; reflexivity. Qed.

  Lemma snoc_plus (y v : V) (t a : R) : fin_snoc y t + fin_snoc v a = fin_snoc (y + v) (t + a).
  Proof. apply path_forall; intros [j|[]]; reflexivity. Qed.

  Lemma snoc_shift (z y : V) (s t : R) : fin_snoc y t + fin_snoc (z - y) (s - t) = fin_snoc z s.
  Proof.
    rewrite snoc_plus. apply path_forall; intros [j|[]];
      [change (y j + (z j + - y j) = z j) | change (t + (s + - t) = s)]; cring_paths.
  Qed.

  (** Points at one time are as far apart as their positions. *)
  Lemma norm_snoc_same_time (y w : V) (t : R)
    : inner_norm dot (fin_snoc y t - fin_snoc w t) = nV (y - w).
  Proof.
    rewrite snoc_minus. unfold inner_norm, InnerProductNorm.ip_norm. apply ap.
    rewrite dot_snoc. cring_paths.
  Qed.

  (** Within [r ≤ 1] of [(y, t)] in each coordinate is within [2r] in [dot]. *)
  Lemma dot_snoc_le (v : V) (a r : R) (r1 : r ≤ 1) (hv : nV v ≤ r) (ha : Rabs a ≤ r)
    : dot (fin_snoc v a) (fin_snoc v a) ≤ r + r.
  Proof.
    rewrite dot_snoc, <- (dot_norm_square v), <- (Rabs_square a).
    pose proof (inner_norm_nonneg dot v) as p1. pose proof (Rabs_pos a) as p2.
    assert (q1 : nV v * nV v ≤ nV v * 1) by (apply Rmult_le_compat_l; linarith).
    assert (q2 : Rabs a * Rabs a ≤ Rabs a * 1) by (apply Rmult_le_compat_l; linarith).
    assert (e : forall x : R, x * 1 = x) by (intro; cring_paths).
    rewrite e in q1, q2. linarith.
  Qed.

  (** * 2. Open sets of [Rⁿ⁺¹] as open regions *)

  Lemma isopenregion_of_isopenvec (U : W -> HProp) (oU : IsOpenVec U)
    : IsOpenRegion (fun t y => U (fin_snoc y t)).
  Proof.
    intros t y u. pose proof (oU _ u) as h. strip_truncations. destruct h as [r0 [p0 h0]].
    pose proof (Rdiv_pos r0 4 p0 ltac:(linarith)) as p4.
    apply tr. refine (Rmin 1 (r0 / 4); (Rmin_pos _ _ Rlt_0_1 p4, fun s z hs hz => _)).
    pose proof (Rmin_l 1 (r0 / 4)) as m1. pose proof (Rmin_r 1 (r0 / 4)) as m2.
    rewrite <- (snoc_shift z y s t). apply h0.
    pose proof (dot_snoc_le (z - y) (s - t) _ m1 hz hs). linarith.
  Qed.

  (** * 3. Continuity *)

  Lemma continuousfield_of_continuous (f : R -> V -> V) (t : R) (y : V)
      (hf : continuous_at_vec (field_map f) (fin_snoc y t))
    : IsContinuousFieldAt f t y.
  Proof.
    intros e pe. pose proof (hf (e * e) (Rmult_lt_0_compat _ _ pe pe)) as h.
    strip_truncations. destruct h as [d [pd hd]].
    pose proof (Rdiv_pos d 4 pd ltac:(linarith)) as p4.
    apply tr. refine (Rmin 1 (d / 4); (Rmin_pos _ _ Rlt_0_1 p4, fun s z hs hz => _)).
    pose proof (Rmin_l 1 (d / 4)) as m1. pose proof (Rmin_r 1 (d / 4)) as m2.
    unfold Rdist in hs. rewrite Rabs_minus_sym in hs. rewrite norm_minus_sym in hz.
    pose proof (dot_snoc_le (z - y) (s - t) _ m1 (Rlt_le_incl _ _ hz) (Rlt_le_incl _ _ hs)).
    pose proof (hd (fin_snoc (z - y) (s - t)) ltac:(linarith)) as q.
    rewrite snoc_shift in q. rewrite norm_minus_sym. exact (norm_lt_of_dot_lt _ e pe q).
  Qed.

  (** * 4. The derivative in [x] *)

  (** [v ↦ (v, 0)], the derivative of [y ↦ (y, t)]. *)
  #[local] Instance ismodulehom_snoc_zero : IsModuleHom (R := R) (fun v : V => fin_snoc v 0).
  Proof.
    constructor.
    - intros u v. apply path_forall; intros [j | []];
        [reflexivity | change ((0 : R) = 0 + 0); cring_paths].
    - intros r v. apply path_forall; intros [j | []];
        [reflexivity | change ((0 : R) = r * 0); cring_paths].
  Qed.

  Lemma deriv_snoc (t : R) (y : V) : HasDerivativeAt (fun z => fin_snoc z t) y (fun v => fin_snoc v 0).
  Proof.
    split; [exact _ |]. intros eps peps. apply tr. refine (1; (Rlt_0_1, fun h _ => _)).
    assert (e : remainder (fun z : V => fin_snoc z t) y (fun v => fin_snoc v 0) h = 0).
    { apply path_forall; intros [j | []];
        [change (y j + h j + - y j + - h j = 0) | change (t + - t + - 0 = (0 : R))]; cring_paths. }
    rewrite e. change (dot (n := n.+1) 0 0 ≤ eps * dot h h). rewrite dot_zero_l.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ peps) (dot_self_nonneg h)).
  Qed.

  (** A derivative [L] of [f] as a map of [Rⁿ⁺¹] at [(y, t)] gives the partial derivative
      [v ↦ L (v, 0)] of [f t] at [y]. *)
  Lemma deriv_x_of_deriv (f : R -> V -> V) (t : R) (y : V) (L : W -> V)
      (hL : HasDerivativeAt (field_map f) (fin_snoc y t) L)
    : HasDerivativeAt (f t) y (fun v => L (fin_snoc v 0)).
  Proof. exact (deriv_compose _ (field_map f) y _ L (deriv_snoc t y) hL). Qed.

  (** * 5. A [C¹] field *)

  Context (U : W -> HProp) (oU : IsOpenVec U) (f : R -> V -> V)
    (hf : IsCkMapOn U 1 (field_map f)).

  Theorem continuousfield_of_c1 (t : R) (y : V) (u : U (fin_snoc y t))
    : IsContinuousFieldAt f t y.
  Proof. exact (continuousfield_of_continuous f t y (isckmapon_continuous U oU 0 _ hf _ u)). Qed.

  (** The partial derivative [∂f/∂x (t, y) v = D(y, t) (v, 0)], from the matrix [D] of
      partials of [f] on [Rⁿ⁺¹], whose rows are continuous on [U]. *)
  Theorem deriv_x_of_c1
    : merely {D : W -> matrix (R := R) n n.+1
        & (forall t y, U (fin_snoc y t)
           -> HasDerivativeAt (f t) y (fun v => matrix_apply (D (fin_snoc y t)) (fin_snoc v 0)))
          * (forall w, U w -> forall i, continuous_at_vec (fun z => D z i) w)}%type.
  Proof.
    refine (Trunc_functor (-1) _ (deriv_of_isckmapon U oU 0 _ hf)). intros [D [hd hc]].
    exact (D; (fun t y u => deriv_x_of_deriv f t y _ (hd _ u), hc)).
  Qed.

End FieldMap.

(** * 6. Example *)

(** The field [f(t, x) = t x] on [R¹], read at [(2, 3)]: [f(3, 2) = 6]. *)
Example field_map_mult
  : field_map (n := 1) (fun t y i => t * y i) (fin_snoc (fun _ => 2) 3) (inr tt) = 3 * 2
  := idpath.
