(** Vectors in two blocks. A finite sum over [Fin (a + b)%nat] is the
    sum over the first block, read through [fin_l], plus the sum over
    the second, read through [fin_r], and so is a dot product. Families
    of rows join by [fin_app] in the same way, which stacks matrices.
    Joining two vectors by [fin_app] commutes with sums, scalar
    multiples and zero, and the square matrix [block A B C D] with
    blocks [[A, B], [C, D]] maps [(u, v)] to [(A u + B v, C u + D v)]
    ([block_apply]; moved here from DeepLearning/InContextGD.v
    2026-11-21).
    [fin_app], [fin_l], [fin_r] and their laws are Hierarchy/FinBlocks.v
    (moved there 2026-10-30).

    Original over section 9's FreeModule and MatrixRing and section
    11's DotProduct.

    Contents:
    1. Sums and dot products over two blocks
    2. Block vectors and block matrices
    3. Examples

    Layer: LinearAlgebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks Operations Notations
  Monoid Ring CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.Algebra Require Import Matrix.
From Quince.Algebra Require Import MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.

(** * 1. Sums and dot products over two blocks *)

Local Open Scope hierarchy_scope.

Section Blocks.

  Context {R : Type} `{IsCommutativeRing R} `{Funext}.

  Lemma sum_fin_split (a b : nat) (f : Fin (a + b)%nat -> R)
    : sum_fin (a + b)%nat f
      = sum_fin a (fun i => f (fin_l a b i)) + sum_fin b (fun j => f (fin_r a b j)).
  Proof.
    induction a as [| a IH].
    - exact (monoid_unit_l (op := plus) _)^.
    - change (sum_fin (a + b)%nat (fun k => f (inl k)) + f (inr tt)
              = (sum_fin a (fun i => f (inl (fin_l a b i))) + f (inr tt))
                + sum_fin b (fun j => f (inl (fin_r a b j)))).
      rewrite (IH (fun k => f (inl k))). cring_paths.
  Qed.

  Example sum_fin_split_zero (b : nat) (f : Fin b -> R)
    : sum_fin (0 + b)%nat f = sum_fin b f := idpath.

  Lemma dot_split (a b : nat) (u v : fvec (R := R) (a + b)%nat)
    : dot u v = dot (fun i => u (fin_l a b i)) (fun i => v (fin_l a b i))
                + dot (fun j => u (fin_r a b j)) (fun j => v (fin_r a b j)).
  Proof. exact (sum_fin_split a b _). Qed.

  Lemma dot_app (a b : nat) (u u' : fvec (R := R) a) (v v' : fvec (R := R) b)
    : dot (fin_app a b u v) (fin_app a b u' v') = dot u u' + dot v v'.
  Proof.
    refine (dot_split a b _ _ @ _).
    refine (ap011 plus (ap011 dot _ _) (ap011 dot _ _));
      apply path_forall; intro k; first [exact (fin_app_l _ _ _ _ k) | exact (fin_app_r _ _ _ _ k)].
  Qed.

  (** A row in two blocks against any vector. *)
  Lemma dot_app_l (a b : nat) (u : fvec (R := R) a) (v : fvec (R := R) b) (z : fvec (a + b)%nat)
    : dot (fin_app a b u v) z
      = dot u (fun i => z (fin_l a b i)) + dot v (fun j => z (fin_r a b j)).
  Proof.
    refine (ap (dot _) (path_forall _ _ (fun k => (fin_app_eta a b z k)^)) @ _).
    exact (dot_app a b _ _ _ _).
  Qed.

  (** * 2. Block vectors and block matrices *)

  Lemma fin_app_plus {a b : nat} (u u' : fvec (R := R) a) (v v' : fvec (R := R) b)
    : fin_app a b u v + fin_app a b u' v' = fin_app a b (u + u') (v + v').
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - change (fin_app a b u v (fin_l a b i) + fin_app a b u' v' (fin_l a b i)
              = fin_app a b (u + u') (v + v') (fin_l a b i)).
      rewrite !fin_app_l. reflexivity.
    - change (fin_app a b u v (fin_r a b j) + fin_app a b u' v' (fin_r a b j)
              = fin_app a b (u + u') (v + v') (fin_r a b j)).
      rewrite !fin_app_r. reflexivity.
  Qed.

  Lemma fin_app_scalar {a b : nat} (c : R) (u : fvec (R := R) a) (v : fvec (R := R) b)
    : scalar c (fin_app a b u v) = fin_app a b (scalar c u) (scalar c v).
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - change (c * fin_app a b u v (fin_l a b i)
              = fin_app a b (scalar c u) (scalar c v) (fin_l a b i)).
      rewrite !fin_app_l. reflexivity.
    - change (c * fin_app a b u v (fin_r a b j)
              = fin_app a b (scalar c u) (scalar c v) (fin_r a b j)).
      rewrite !fin_app_r. reflexivity.
  Qed.

  Lemma fin_app_zero {a b : nat} : fin_app a b (0 : fvec (R := R) a) (0 : fvec (R := R) b) = 0.
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - exact (fin_app_l a b _ _ i).
    - exact (fin_app_r a b _ _ j).
  Qed.

  (** The square matrix of side [a + b] with blocks [[A, B], [C, D]]. *)
  Definition block {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) : matrix (a + b) (a + b)
    := fin_app a b (fun i => fin_app a b (A i) (B i)) (fun j => fin_app a b (C j) (D j)).

  (** A block matrix against a vector in two blocks. *)
  Lemma block_apply {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) (u : fvec (R := R) a)
    (v : fvec (R := R) b)
    : matrix_apply (block A B C D) (fin_app a b u v)
      = fin_app a b (matrix_apply A u + matrix_apply B v) (matrix_apply C u + matrix_apply D v).
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - change (dot (block A B C D (fin_l a b i)) (fin_app a b u v)
              = fin_app a b (matrix_apply A u + matrix_apply B v)
                  (matrix_apply C u + matrix_apply D v) (fin_l a b i)).
      unfold block. rewrite !fin_app_l, dot_app. reflexivity.
    - change (dot (block A B C D (fin_r a b j)) (fin_app a b u v)
              = fin_app a b (matrix_apply A u + matrix_apply B v)
                  (matrix_apply C u + matrix_apply D v) (fin_r a b j)).
      unfold block. rewrite !fin_app_r, dot_app. reflexivity.
  Qed.

  (** * 3. Examples *)

  (** The top-left block of [block A B C D] is [A]. *)
  Example block_top_left {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) (i j : Fin a)
    : block A B C D (fin_l a b i) (fin_l a b j) = A i j.
  Proof. unfold block. rewrite !fin_app_l. reflexivity. Qed.

End Blocks.
