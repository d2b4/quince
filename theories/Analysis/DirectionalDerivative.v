(** Directional and partial derivatives of maps [Rⁿ → Rᵐ]. The
    derivative of the [i]-th coordinate of [f] at [x] in the direction
    [v] is section 5's derivative at [0] of [t ↦ f (x + t v) i]; the
    partial derivative in the [j]-th coordinate is the direction of the
    basis vector [e j]. If [f] has the linear map [L] as its derivative
    at [x] (Analysis/FrechetDerivative), then every directional
    derivative exists and is [L v i]: the difference quotient minus
    [L v i] is [r (t v) i / t], whose square is at most [ε |v|²] by the
    remainder bound and Analysis/VectorBounds' [coord_sq_le]. So the
    derivative is unique, its matrix is the matrix of partial
    derivatives (the Jacobian), and a linear map [A] has the partials
    [A i j].

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (partial
    derivatives, theorem 2-7), for the statements; Mathlib's
    [HasFDerivAt.hasLineDerivAt] and [HasFDerivAt.unique] for the
    shapes.

    Contents:
    1. Directional and partial derivatives
    2. Squares and absolute values
    3. A derivative gives the directional derivatives
    4. Uniqueness and the Jacobian

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences FunctionLimits Derivatives VectorBounds
  FrechetDerivative.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Directional and partial derivatives *)

Definition directional `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x v : fvec n)
  (i : Fin m) (l : R) : Type
  := derivable_pt_lim (fun t => f (x + scalar t v) i) 0 l.

Definition partial `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (j : Fin n) (i : Fin m) (l : R) : Type
  := directional f x (fbasis n j) i l.

Example directional_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x v : fvec n)
  (i : Fin m) (l : R)
  : directional f x v i l = derivable_pt_lim (fun t => f (x + scalar t v) i) 0 l
  := idpath.

Example partial_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (j : Fin n) (i : Fin m) (l : R)
  : partial f x j i l = derivable_pt_lim (fun t => f (x + scalar t (fbasis n j)) i) 0 l
  := idpath.

(** * 2. Squares and absolute values *)

Lemma abs_le_of_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (hb : 0 ≤ b) (h : a * a ≤ b * b) : Rabs a ≤ b.
Proof.
  apply le_of_square_le; [exact hb |].
  refine (Rle_rewrite_l _ h).
  exact ((Rabs_pos_eq _ (Rle_0_sqr a))^ @ Rabs_mult a a).
Qed.

(** A real within [min 1 a] of [0] has square below [a]. *)
Lemma sq_lt_of_abs_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    (t a : R) (pa : 0 < a) (ht : Rabs t < Rmin 1 a) : t * t < a.
Proof.
  pose proof (Rabs_pos t) as p0.
  pose proof (Rlt_le_trans _ _ _ ht (Rmin_l _ _)) as h1.
  pose proof (Rlt_le_trans _ _ _ ht (Rmin_r _ _)) as h2.
  refine (Rle_lt_trans _ (Rabs t) _ _ h2).
  refine (Rle_rewrite_l ((Rabs_mult t t)^ @ Rabs_pos_eq _ (Rle_0_sqr t)) _).
  exact (Rle_rewrite_r (Rmult_1_r _) (Rmult_le_compat_l _ _ _ p0 (Rlt_le_incl _ _ h1))).
Qed.

(** * 3. A derivative gives the directional derivatives *)

Section Directional.

  Lemma add_scalar_zero `{ua : Univalence}
      `{H : Funext} {n : nat} (x v : fvec (R := R) n) : x + scalar 0 v = x.
  Proof. apply path_forall; intro i. change (x i + 0 * v i = x i). cring_paths. Qed.

  Theorem deriv_directional `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L) (v : fvec n) (i : Fin m)
    : directional f x v i (L v i).
  Proof.
    destruct hf as [lf sf]. intros eta pe.
    set (V := dot v v). pose proof (dot_self_nonneg v) as pV. change (0 ≤ V) in pV.
    assert (pV1 : 0 < V + 1) by linarith.
    pose (eps := eta * eta / (4 * (V + 1))).
    assert (pe' : 0 < eps).
    { refine (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ pe pe) _). linarith. }
    refine (Trunc_functor (-1) _ (sf eps pe')). intros [d [pd hd]].
    pose proof (Rdiv_pos _ _ pd pV1) as pa.
    exists (Rmin 1 (d / (V + 1))). refine (Rmin_pos _ _ Rlt_0_1 pa, fun t nt ht => _).
    rewrite Rdist_0_r in ht.
    set (h := scalar t v).
    (* the step [h] is inside the radius *)
    pose proof (sq_lt_of_abs_lt t _ pa ht) as tt1.
    assert (hh : dot h h < d).
    { unfold h. rewrite dot_scalar_l, dot_scalar_r. change (t * (t * V) < d).
      pose proof (Rmult_lt_compat_r _ _ _ pV1 tt1) as q.
      assert (q1 : d / (V + 1) * (V + 1) = d).
      { cfield_paths. exact (Rlt_neq _ pV1). }
      assert (q2 : t * t * (V + 1) = t * (t * V) + t * t) by cring_paths.
      rewrite q1, q2 in q. pose proof (Rle_0_sqr t). linarith. }
    pose proof (hd h hh) as b.
    set (r := remainder f x L h) in b.
    (* the quotient minus [L v i] is [r i / t] *)
    assert (eq : (f (x + scalar (0 + t) v) i - f (x + scalar 0 v) i) / t - L v i = r i / t).
    { rewrite add_scalar_zero, Rplus_0_l.
      unfold r, remainder. change (scalar t v) with h.
      assert (lh : L h i = t * L v i).
      { unfold h. rewrite (modulehom_scalar L). reflexivity. }
      change ((f (x + h) i - f x i) / t - L v i = (f (x + h) i - f x i - L h i) / t).
      rewrite lh. cfield_paths. exact nt. }
    unfold Rdist. rewrite eq.
    (* the square of [r i / t] is at most [(eta / 2)²] *)
    pose proof (coord_sq_le r i) as ci.
    assert (dh : dot h h = t * t * V).
    { unfold h. rewrite dot_scalar_l, dot_scalar_r. change (t * (t * V) = t * t * V).
      cring_paths. }
    rewrite dh in b.
    pose proof (Rsqr_pos t nt) as pt.
    assert (sq : (r i / t) * (r i / t) ≤ (eta / 2) * (eta / 2)).
    { refine (Rmult_le_reg_r _ _ (t * t) pt _).
      assert (k1 : r i / t * (r i / t) * (t * t) = r i * r i).
      { cfield_paths. exact nt. }
      assert (k2 : eps * (t * t * V) + eps * (t * t) = eta / 2 * (eta / 2) * (t * t)).
      { unfold eps. cfield_paths.
        exact (Rlt_neq 4 ltac:(pose proof Rlt_0_1; linarith), (Rlt_neq _ pV1, Rlt_neq _ Rlt_0_2)). }
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe') (Rlt_le_incl _ _ pt)) as k3.
      rewrite k1, <- k2. linarith. }
    pose proof (abs_le_of_sq_le _ _ (Rlt_le_incl _ _ (Rhalf_pos eta pe)) sq) as fin.
    linarith.
  Qed.

  (** * 4. Uniqueness and the Jacobian *)

  Corollary deriv_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L L' : fvec n -> fvec m) (hL : HasDerivativeAt f x L) (hL' : HasDerivativeAt f x L')
    : L = L'.
  Proof.
    apply path_forall; intro v. apply path_forall; intro i.
    exact (uniqueness_limite _ 0 _ _ (deriv_directional f x L hL v i)
             (deriv_directional f x L' hL' v i)).
  Qed.

  Corollary deriv_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L) (j : Fin n) (i : Fin m)
    : partial f x j i (matrix_of_hom L i j).
  Proof. exact (deriv_directional f x L hf (fbasis n j) i). Qed.

  (** A derivative is the matrix of the partial derivatives. *)
  Theorem deriv_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L) (J : matrix (R := R) m n)
    (hJ : forall i j, partial f x j i (J i j))
    : forall v, L v = matrix_apply J v.
  Proof.
    intro v. pose proof (fst hf) as lf.
    assert (e : matrix_of_hom L = J).
    { apply path_forall; intro i. apply path_forall; intro j.
      exact (uniqueness_limite _ 0 _ _ (deriv_partial f x L hf j i) (hJ i j)). }
    destruct e. exact (matrix_of_hom_apply L v).
  Qed.

  Corollary partial_matrix_apply `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (A : matrix (R := R) m n) (x : fvec n)
    (j : Fin n) (i : Fin m)
    : partial (matrix_apply A) x j i (A i j).
  Proof.
    refine (transport (partial (matrix_apply A) x j i) _
              (deriv_partial _ x _ (deriv_linear (matrix_apply A) x) j i)).
    exact (ap (fun B => B i j) (matrix_apply_of_hom A)).
  Qed.

End Directional.
