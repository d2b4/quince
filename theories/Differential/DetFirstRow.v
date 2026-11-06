(** The determinant of a matrix with first row [(λ, 0, …, 0)] is [λ] times the
    determinant of the rest ([det_first_row]). Transposed, the rows after the
    first are [(0, B q)], and the determinant is multilinear and alternating in
    [B] with the first row fixed, so [Tensor/AlternatingDet] gives it as [det B]
    times its value at the basis ([det_prepend_zero]), which is the first entry
    of the first row, since every other entry is the coefficient of a matrix with
    a repeated row.

    Original, over [Tensor/AlternatingDet] and [Differential/PrependAlternating].

    Contents:
    1. Rows after the first starting with [0]
    2. The first row

    Layer: Differential.
    Dependencies: VecInsert, VecPrepend, PrependAlternating; Tensor Multilinear,
    Alternating, AlternatingDet, WedgeOne; LinearAlgebra Determinant; Algebra
    Module, FreeModule, Matrix, MatrixTranspose; Combinatorics ListSum, FiniteSum; Reals
    Axioms, Ring;
    Hierarchy FinSets, Operations, Notations, Update; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Update.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixTranspose.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Tensor Require Import Multilinear Alternating AlternatingDet WedgeOne.
From Quince.Differential Require Import VecInsert VecPrepend PrependAlternating.

Local Open Scope hierarchy_scope.

Section DetFirstRow.

  Context `{Funext}.

  (** * 1. Rows after the first starting with [0] *)

  Lemma fprepend_basis {k : nat} (q : Fin k)
    : fprepend 0 (fbasis k q) = fbasis k.+1 (fskip k fin_zero q).
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - rewrite fprepend_zero, fbasis_at.
      exact (kronecker_neq _ _ _ (fun e => fskip_neq k fin_zero q e^))^.
    - intro r. rewrite fprepend_skip, !fbasis_at.
      destruct (dec_paths r q) as [e | ne].
      + destruct e. rewrite !kronecker_refl. reflexivity.
      + rewrite (kronecker_neq _ _ _ ne).
        exact (kronecker_neq _ _ _ (fun e => ne (fskip_inj k fin_zero r q e)))^.
  Qed.

  Lemma map_update {V W : Type} {k : nat} (g : V -> W) (v : Fin k -> V) (i : Fin k) (x : V)
    : (fun q => g (update (X := fun _ => V) v i x q))
      = update (X := fun _ => W) (fun q => g (v q)) i (g x).
  Proof.
    apply path_forall; intro j.
    destruct (dec_paths i j) as [p | n].
    - destruct p. rewrite !update_same. reflexivity.
    - rewrite !(update_other _ _ i j _ n). reflexivity.
  Qed.

  Local Instance ismultilinear_prepend_rows {n : nat} (a : fvec (R := R) n.+1)
    : IsMultilinear (R := R) (M := fun _ => fvec (R := R) n)
        (fun B : Fin n -> fvec (R := R) n => det (fprepend a (fun q => fprepend 0 (B q)))).
  Proof.
    pose proof (multilinear_fprepend_fixed (V := fvec (R := R) n.+1) (det (n := n.+1)) a) as hb.
    constructor.
    - intros v i x y. cbn beta.
      rewrite !(map_update (fun t => fprepend (0 : R) t)), fprepend_plus.
      exact (multilinear_plus (IsMultilinear := hb) _ i _ _).
    - intros v i r x. cbn beta.
      rewrite !(map_update (fun t => fprepend (0 : R) t)), fprepend_scalar.
      exact (multilinear_scalar (IsMultilinear := hb) _ i r _).
  Qed.

  Local Instance isalternating_prepend_rows {n : nat} (a : fvec (R := R) n.+1)
    : IsAlternating (fun B : Fin n -> fvec (R := R) n
                     => det (fprepend a (fun q => fprepend (0 : R) (B q)))).
  Proof.
    intros B p q np e.
    refine (alternating_fprepend_fixed (V := fvec (R := R) n.+1) (det (n := n.+1)) a _ p q np _).
    exact (ap (fprepend 0) e).
  Qed.

  Lemma det_prepend_basis {n : nat} (a : fvec (R := R) n.+1)
    : det (fprepend a (fun q => fbasis n.+1 (fskip n fin_zero q))) = a fin_zero.
  Proof.
    rewrite (multilinear_fprepend det a), sum_fin_first.
    assert (e0 : fprepend (fbasis n.+1 fin_zero) (fun q => fbasis n.+1 (fskip n fin_zero q))
                 = identity_matrix n.+1).
    { apply path_forall. refine (fskip_cases n fin_zero _ _ _).
      - rewrite fprepend_zero. apply path_forall; intro j. exact (kronecker_symm _ _ _).
      - intro q. rewrite fprepend_skip. apply path_forall; intro j. exact (kronecker_symm _ _ _). }
    rewrite e0, det_identity.
    assert (z : forall q, a (fskip n fin_zero q)
                  * det (fprepend (fbasis n.+1 (fskip n fin_zero q))
                           (fun r => fbasis n.+1 (fskip n fin_zero r))) = 0).
    { intro q.
      rewrite (alternating_eq det (fprepend (fbasis n.+1 (fskip n fin_zero q))
                                     (fun r => fbasis n.+1 (fskip n fin_zero r)))
                 fin_zero (fskip n fin_zero q) (fun e => fskip_neq n fin_zero q e^)
                 (fprepend_zero _ _ @ (fprepend_skip _ _ q)^)).
      ring_paths. }
    rewrite (sum_fin_ext _ _ (fun _ => 0) z), sum_fin_zero.
    ring_paths.
  Qed.

  (** Rows after the first of the form [(0, B q)]. *)
  Theorem det_prepend_zero {n : nat} (a : fvec (R := R) n.+1) (B : matrix (R := R) n n)
    : det (fprepend a (fun q => fprepend 0 (B q))) = a fin_zero * det B.
  Proof.
    refine (alternating_det (fun B : Fin n -> fvec (R := R) n
                             => det (fprepend a (fun q => fprepend (0 : R) (B q)))) B @ _).
    assert (e : (fun q => fprepend (0 : R) (fbasis n q)) = fun q => fbasis n.+1 (fskip n fin_zero q))
      by exact (path_forall _ _ fprepend_basis).
    cbn beta. rewrite e, det_prepend_basis.
    exact (Rmult_comm _ _).
  Qed.

  (** * 2. The first row *)

  (** Michor's [det du = λ det(du | 0 × R^{m-1})]. *)
  Theorem det_first_row {n : nat} (A : matrix (R := R) n.+1 n.+1)
    (z : forall q, A fin_zero (fskip n fin_zero q) = 0)
    : det A = A fin_zero fin_zero * det (fun l k => A (fskip n fin_zero l) (fskip n fin_zero k)).
  Proof.
    refine ((det_transpose A)^ @ _).
    assert (e : (fun i j => A j i)
                = fprepend (fun j => A j fin_zero)
                    (fun q => fprepend (0 : R) (fun k => A (fskip n fin_zero k) (fskip n fin_zero q)))).
    { apply path_forall. refine (fskip_cases n fin_zero _ _ _).
      - rewrite fprepend_zero. reflexivity.
      - intro q. rewrite fprepend_skip. apply path_forall.
        refine (fskip_cases n fin_zero _ _ _).
        + rewrite fprepend_zero. exact (z q).
        + intro k. rewrite fprepend_skip. reflexivity. }
    rewrite e, det_prepend_zero.
    refine (ap (fun c => A fin_zero fin_zero * c) _).
    exact (det_transpose _).
  Qed.

End DetFirstRow.

(** The hypothesis on the first row cannot be dropped: [(1 1; 1 1)] has first
    entry [1] and rest [1], and determinant [0]. In dimension [1] there is
    nothing after the first entry. *)
Example det_first_row_one `{Funext} (A : matrix (R := R) 1 1)
  : det A = A fin_zero fin_zero * det (fun l k => A (fskip 0 fin_zero l) (fskip 0 fin_zero k))
  := det_first_row A (fun q => Empty_rec q).
