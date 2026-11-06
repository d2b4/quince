(** The Jacobian at a boundary point of a map keeping the boundary. For [f] from
    an open subset of the half-space into the half-space, sending the boundary to
    itself, the Jacobian at a boundary point has top row [(λ, 0, …, 0)]: for
    [j ≠ 0] the entry is a partial along the boundary of a function vanishing there
    ([halfjacobian_top_zero]), and [λ ≥ 0] since [f₀ ≤ 0] on the way in along
    [- e₀] ([halfjacobian_top_nonneg]). So [det J = λ · det J'], with [J'] the rest
    of [J] ([det_halfjacobian]), and if [det J > 0] both factors are positive
    ([halfjacobian_factors_pos]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, Lemma 10.10 (p. 129), which reads [λ > 0] off [- e₁].

    Contents:
    1. A derivative with a maximum from the left
    2. The Jacobian at a boundary point

    Layer: Differential.
    Dependencies: C1On, CkOn, HalfSpace, HalfJacobian, VecInsert, DetFirstRow; Tensor
    WedgeOne; Analysis Sequences, Derivatives, FrechetDerivative, PartialIncrement,
    Rolle, DirectionalDerivative; LinearAlgebra DotProduct, Determinant; Algebra
    Module, FreeModule, Matrix, MatrixRing; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Hierarchy FinSets, Operations, Notations, Subsets;
    HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct Determinant.
From Quince.Tensor Require Import WedgeOne.
From Quince.Analysis Require Import Sequences Derivatives FrechetDerivative PartialIncrement Rolle
  DirectionalDerivative.
From Quince.Differential Require Import CkOn C1On HalfSpace HalfJacobian VecInsert DetFirstRow.

Local Open Scope hierarchy_scope.

Section TopRow.

  Context `{ExcludedMiddle} `{Funext}.

  (** * 1. A derivative with a maximum from the left *)

  Lemma deriv_nonneg_left_max (f : R -> R) (c l d : R) (Hd : derivable_pt_lim f c l) (pd : 0 < d)
    (hm : forall t, 0 < t -> t < d -> f (c + - t) ≤ f c) : 0 ≤ l.
  Proof.
    destruct (Rle_lt_dec 0 l) as [h | h]; [exact h |].
    assert (nl : 0 < - l) by linarith.
    refine (Trunc_rec _ (Hd (- l) nl)). intros [d1 [pd1 H1]].
    set (m := Rmin d1 d). pose proof (Rmin_pos _ _ pd1 pd) as pm. pose proof (Rhalf_pos m pm) as pk.
    pose proof (Rlt_rewrite_l (Rabs_Ropp (m / 2) @ Rabs_pos_eq _ (Rlt_le_incl _ _ pk))^ (Rhalf_lt_self m pm))
      as km.
    assert (nz : - (m / 2) <> 0).
    { intro e. exact (Rlt_neq _ pk ((Ropp_involutive _)^ @ ap neg e @ Ropp_0)). }
    pose proof (Rlt_le_trans _ _ _ (Rhalf_lt_self m pm) (Rmin_r d1 d)) as ld.
    pose proof (hm (m / 2) pk ld) as fm.
    pose proof (Rlt_rewrite_l (Rdist_0_r (- (m / 2)))^ km) as km'.
    destruct (Rdist_lt_bounds _ _ _ (H1 (- (m / 2)) nz (Rlt_le_trans _ _ _ km' (Rmin_l _ _))))
      as [_ q].
    refine (Empty_rec (Rlt_not_le _ _ (Rlt_rewrite_r (_ : l + - l = 0) q) _)); [ring_paths |].
    assert (e : (f (c + - (m / 2)) - f c) / - (m / 2) = (f c - f (c + - (m / 2))) * / (m / 2)).
    { field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | split].
      - exact (Rlt_Req_neq' _ pm).
      - intro k. apply (Rlt_Req_neq' _ pm). apply paths_Req. exact (Ropp_eq_0 _ (Req_paths _ _ k)). }
    rewrite e. refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pk))).
    refine (Rle_rewrite_l _ (Rplus_le_compat_r _ _ (- f (c + - (m / 2))) fm)). ring_paths.
  Qed.

  (** * 2. The Jacobian at a boundary point *)

  (** Along a line from [y], points staying in the half-space lie in [A], and
      there the map [F] with derivative [J] agrees with [f]. *)
  Lemma halfjacobian_line {n m : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
    (F f : fvec (R := R) n.+1 -> fvec (R := R) m) (y : fvec (R := R) n.+1) (ay : A y) (r : R)
    (pr : 0 < r) (eF : forall k, dot k k < r -> A (y + k) -> F (y + k) = f (y + k)) (j : Fin n.+1)
    : merely {d : R & prod (0 < d) (forall t : R, Rabs t < d
        -> y fin_zero + t * fbasis n.+1 j fin_zero ≤ 0
        -> prod (A (y + scalar t (fbasis n.+1 j)))
             (F (y + scalar t (fbasis n.+1 j)) = f (y + scalar t (fbasis n.+1 j))))}.
  Proof.
    pose proof (snd oA y ay) as hs. strip_truncations. destruct hs as [s [ps hs]].
    assert (pa : 0 < Rmin r s) by exact (Rmin_pos _ _ pr ps).
    apply tr. exists (Rmin 1 (Rmin r s)). refine (Rmin_pos _ _ Rlt_0_1 pa, _).
    intros t ht hh.
    pose proof (sq_lt_of_abs_lt t _ pa ht) as hq.
    assert (hd : dot (scalar t (fbasis n.+1 j)) (scalar t (fbasis n.+1 j)) = t * t)
      by exact (dot_scalar_basis t j).
    pose proof (Rmin_l r s) as a1. pose proof (Rmin_r r s) as a2.
    assert (u1 : dot (scalar t (fbasis n.+1 j)) (scalar t (fbasis n.+1 j)) < r)
      by (rewrite hd; linarith).
    assert (u2 : dot (scalar t (fbasis n.+1 j)) (scalar t (fbasis n.+1 j)) < s)
      by (rewrite hd; linarith).
    pose proof (hs _ u2 hh) as az. exact (az, eF _ u1 az).
  Qed.

  Lemma fskip_basis_zero {n : nat} (q : Fin n)
    : fbasis (R := R) n.+1 (fskip n fin_zero q) fin_zero = 0.
  Proof.
    rewrite fbasis_at. exact (kronecker_neq _ _ _ (fun e => fskip_neq n fin_zero q e^)).
  Qed.

  Context {n : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
    (f : fvec (R := R) n.+1 -> fvec (R := R) n.+1)
    (hb : forall z, A z -> z fin_zero = 0 -> f z fin_zero = 0)
    (hA : forall z, A z -> f z fin_zero ≤ 0)
    (y : fvec (R := R) n.+1) (ay : A y) (y0 : y fin_zero = 0)
    (J : matrix (R := R) n.+1 n.+1) (hJ : HasHalfJacobian A f y J).

  (** [J₀ⱼ = 0] for [j ≠ 0]: along the boundary [f₀] stays [0]. *)
  Theorem halfjacobian_top_zero (q : Fin n) : J fin_zero (fskip n fin_zero q) = 0.
  Proof.
    strip_truncations. destruct hJ as [F [r [pr [eF dF]]]].
    pose proof (halfjacobian_line A oA F f y ay r pr eF (fskip n fin_zero q)) as hl.
    strip_truncations. destruct hl as [d [pd hl]].
    assert (val : forall t : R, Rabs t < d
              -> F (y + scalar t (fbasis n.+1 (fskip n fin_zero q))) fin_zero = 0).
    { intros t ht.
      assert (e0 : y fin_zero + t * fbasis n.+1 (fskip n fin_zero q) fin_zero = 0).
      { rewrite y0, fskip_basis_zero. ring_paths. }
      destruct (hl t ht (transport (fun c => c ≤ 0) e0^ (Rle_refl 0))) as [az eq].
      rewrite eq. exact (hb _ az e0). }
    refine (deriv_local_max (fun t => F (y + scalar t (fbasis n.+1 (fskip n fin_zero q))) fin_zero)
              0 _ d (rpartial_of_deriv F J y dF fin_zero (fskip n fin_zero q)) pd _).
    intros t ht.
    assert (ha : Rabs t < d).
    { unfold Rdist in ht. assert (e0 : t - 0 = t) by ring_paths. rewrite e0 in ht. exact ht. }
    assert (a0 : Rabs 0 < d) by (rewrite Rabs_R0; exact pd).
    cbn beta. rewrite (val t ha), (val 0 a0). exact (Rle_refl 0).
  Qed.

  (** [J₀₀ ≥ 0]: going in along [- e₀], [f₀ ≤ 0 = f₀ y]. *)
  Theorem halfjacobian_top_nonneg : 0 ≤ J fin_zero fin_zero.
  Proof.
    strip_truncations. destruct hJ as [F [r [pr [eF dF]]]].
    pose proof (halfjacobian_line A oA F f y ay r pr eF fin_zero) as hl.
    strip_truncations. destruct hl as [d [pd hl]].
    assert (b0 : fbasis (R := R) n.+1 fin_zero fin_zero = 1) by exact (kronecker_refl _ _).
    refine (deriv_nonneg_left_max (fun t => F (y + scalar t (fbasis n.+1 fin_zero)) fin_zero)
              0 _ (Rmin 1 d) (rpartial_of_deriv F J y dF fin_zero fin_zero) (Rmin_pos _ _ Rlt_0_1 pd) _).
    intros t pt td.
    assert (a0 : Rabs 0 < d) by (rewrite Rabs_R0; exact pd).
    assert (h0 : y fin_zero + 0 * fbasis n.+1 fin_zero fin_zero ≤ 0).
    { rewrite y0. assert (e0 : (0 : R) + 0 * fbasis n.+1 fin_zero fin_zero = 0) by ring_paths.
      rewrite e0. exact (Rle_refl 0). }
    destruct (hl 0 a0 h0) as [_ e0].
    assert (z0 : y + scalar 0 (fbasis n.+1 fin_zero) = y) by exact (add_scalar_zero y _).
    assert (at0 : (fun t => F (y + scalar t (fbasis n.+1 fin_zero)) fin_zero) 0 = 0).
    { cbn beta. rewrite e0, z0. exact (hb y ay y0). }
    assert (ez : (0 : R) + - t = - t) by ring_paths.
    assert (ha : Rabs (- t) < d).
    { rewrite Rabs_Ropp, (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)).
      exact (Rlt_le_trans _ _ _ td (Rmin_r _ _)). }
    assert (h1 : y fin_zero + - t * fbasis n.+1 fin_zero fin_zero ≤ 0).
    { rewrite y0, b0. assert (e1 : (0 : R) + - t * 1 = - t) by ring_paths. rewrite e1. linarith. }
    destruct (hl (- t) ha h1) as [az e1].
    refine (transport (fun c => _ ≤ c) at0^ _). cbn beta. rewrite ez, e1. exact (hA _ az).
  Qed.

  Theorem det_halfjacobian
    : det J = J fin_zero fin_zero * det (fun l k => J (fskip n fin_zero l) (fskip n fin_zero k)).
  Proof. exact (det_first_row J halfjacobian_top_zero). Qed.

  (** If [det J > 0], both factors are positive. *)
  Theorem halfjacobian_factors_pos (p : 0 < det J)
    : prod (0 < J fin_zero fin_zero)
        (0 < det (fun l k => J (fskip n fin_zero l) (fskip n fin_zero k))).
  Proof.
    pose proof det_halfjacobian as e. pose proof halfjacobian_top_nonneg as h.
    rewrite e in p.
    set (D := det (fun l k => J (fskip n fin_zero l) (fskip n fin_zero k))) in *.
    destruct (Rle_lt_dec D 0) as [a | a].
    { pose proof (Rmult_le_compat_l _ _ _ h a) as b.
      assert (e0 : J fin_zero fin_zero * 0 = 0) by ring_paths. rewrite e0 in b.
      exact (Empty_rec (Rlt_not_le _ _ p b)). }
    refine (_, a).
    destruct (Rle_lt_dec (J fin_zero fin_zero) 0) as [b | b]; [| exact b].
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ a) b) as c.
    assert (e0 : 0 * D = 0) by ring_paths. rewrite e0 in c.
    exact (Empty_rec (Rlt_not_le _ _ p c)).
  Qed.

End TopRow.
