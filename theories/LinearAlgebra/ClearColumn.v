(** Clearing a column below a pivot in one step. Left multiplication
    by the matrix of a linear map [g] applies [g] to every column. The
    map [v ↦ (i ↦ v i - c i · v k)] subtracts [c i] times row [k] from
    each row [i]; when [c k = 0] it is undone by adding the multiples
    back, so its matrix is invertible. Elimination uses it to clear all
    the entries below a pivot at once, where UniMath composes one row
    operation per row. Products of invertible matrices are invertible.

    Original over section 11's LinearMap and VectorSpace; the clearing
    step is that of UniMath.Algebra.GaussianElimination.Elimination
    ([gauss_clear_column], Daniel Skantz, 2022), done here by one
    matrix.

    Contents:
    1. Linear maps on columns
    2. Products of invertible matrices
    3. Clearing a column

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap; Algebra Module, ModuleHom,
    FreeModule, Matrix, MatrixRing, CRingTactic; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap.

Local Open Scope hierarchy_scope.

Section ClearColumn.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Linear maps on columns *)

  Theorem matrix_mult_of_hom {m n k : nat} (g : fvec (R := R) m -> fvec (R := R) k)
    `{!IsModuleHom (R := R) g} (D : matrix (R := R) m n) (i : Fin k) (j : Fin n)
    : matrix_mult (matrix_of_hom g) D i j = g (matrix_col D j) i.
  Proof. exact (ap (fun w => w i) (matrix_of_hom_apply g (matrix_col D j)))^. Qed.

  (** * 2. Products of invertible matrices *)

  Theorem matrix_inverse_mult {n : nat} (E E' G G' : matrix (R := R) n n)
    (p : matrix_inverse E E') (q : matrix_inverse G G')
    : matrix_inverse (matrix_mult G E) (matrix_mult E' G').
  Proof.
    split.
    - refine ((matrix_mult_assoc _ _ _)^ @ _ @ fst q). apply ap.
      refine (matrix_mult_assoc _ _ _ @ _ @ matrix_mult_identity_l G').
      exact (ap (fun X => matrix_mult X G') (fst p)).
    - refine ((matrix_mult_assoc _ _ _)^ @ _ @ snd p). apply ap.
      refine (matrix_mult_assoc _ _ _ @ _ @ matrix_mult_identity_l E).
      exact (ap (fun X => matrix_mult X E) (snd q)).
  Qed.

  Example matrix_inverse_identity_mult (n : nat)
    : matrix_inverse (matrix_mult (identity_matrix (R := R) n) (identity_matrix n))
        (matrix_mult (identity_matrix n) (identity_matrix n))
    := matrix_inverse_mult _ _ _ _ (matrix_inverse_identity n) (matrix_inverse_identity n).

  (** * 3. Clearing a column *)

  Definition clear_map {m : nat} (c : Fin m -> R) (k : Fin m) (v : fvec (R := R) m) : fvec m
    := fun i => v i - c i * v k.

  Definition unclear_map {m : nat} (c : Fin m -> R) (k : Fin m) (v : fvec (R := R) m) : fvec m
    := fun i => v i + c i * v k.

  Example clear_map_at {m : nat} (c : Fin m -> R) (k : Fin m) (v : fvec m) (i : Fin m)
    : clear_map c k v i = v i - c i * v k := idpath.

  Global Instance ismodulehom_clear_map {m : nat} (c : Fin m -> R) (k : Fin m)
    : IsModuleHom (R := R) (clear_map c k).
  Proof.
    constructor; intros; apply path_forall; intro i.
    - change ((m0 i + m' i) - c i * (m0 k + m' k) = (m0 i - c i * m0 k) + (m' i - c i * m' k)).
      cring_paths.
    - change (r * m0 i - c i * (r * m0 k) = r * (m0 i - c i * m0 k)). cring_paths.
  Defined.

  Global Instance ismodulehom_unclear_map {m : nat} (c : Fin m -> R) (k : Fin m)
    : IsModuleHom (R := R) (unclear_map c k).
  Proof.
    constructor; intros; apply path_forall; intro i.
    - change ((m0 i + m' i) + c i * (m0 k + m' k) = (m0 i + c i * m0 k) + (m' i + c i * m' k)).
      cring_paths.
    - change (r * m0 i + c i * (r * m0 k) = r * (m0 i + c i * m0 k)). cring_paths.
  Defined.

  Lemma clear_unclear {m : nat} (c : Fin m -> R) (k : Fin m) (h : c k = 0) (v : fvec m)
    : clear_map c k (unclear_map c k v) = v.
  Proof.
    apply path_forall; intro i.
    change ((v i + c i * v k) - c i * (v k + c k * v k) = v i). rewrite h. cring_paths.
  Qed.

  Lemma unclear_clear {m : nat} (c : Fin m -> R) (k : Fin m) (h : c k = 0) (v : fvec m)
    : unclear_map c k (clear_map c k v) = v.
  Proof.
    apply path_forall; intro i.
    change ((v i - c i * v k) + c i * (v k - c k * v k) = v i). rewrite h. cring_paths.
  Qed.

  Definition clear_matrix {m : nat} (c : Fin m -> R) (k : Fin m) : matrix (R := R) m m
    := matrix_of_hom (clear_map c k).

  Example clear_matrix_at {m : nat} (c : Fin m -> R) (k i j : Fin m)
    : clear_matrix c k i j = kronecker m i j - c i * kronecker m k j := idpath.

  Theorem clear_matrix_inverse {m : nat} (c : Fin m -> R) (k : Fin m) (h : c k = 0)
    : matrix_inverse (clear_matrix c k) (matrix_of_hom (unclear_map c k)).
  Proof.
    split.
    - exact ((matrix_of_hom_compose (clear_map c k) (unclear_map c k))^
               @ matrix_of_hom_ext _ idmap (clear_unclear c k h)).
    - exact ((matrix_of_hom_compose (unclear_map c k) (clear_map c k))^
               @ matrix_of_hom_ext _ idmap (unclear_clear c k h)).
  Qed.

  Theorem clear_matrix_mult {m n : nat} (c : Fin m -> R) (k : Fin m) (D : matrix (R := R) m n)
    (i : Fin m) (j : Fin n) : matrix_mult (clear_matrix c k) D i j = D i j - c i * D k j.
  Proof. exact (matrix_mult_of_hom (clear_map c k) D i j). Qed.

End ClearColumn.
