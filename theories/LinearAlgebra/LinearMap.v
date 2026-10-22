(** Linear maps between spaces of vectors, and matrices as linear maps.
    A linear map is a module homomorphism; being one is a proposition.
    A linear map is injective exactly when only zero goes to zero, so a
    family is linearly independent exactly when its combination map is
    injective. Section 9 sends a linear map [g] to the matrix of the
    images of the basis vectors; this takes composites to products and
    the identity to the identity matrix, and it is an equivalence
    between [m × n] matrices and linear maps from vectors of length [n]
    to vectors of length [m]. A square matrix has a two-sided inverse
    exactly when its linear map is an equivalence, and the inverse is
    the matrix of the inverse map. All of this holds over any
    commutative ring, a field in particular.

    Original over section 9's ModuleHom, MatrixRing and FreeModuleRec,
    with Mathlib [LinearMap.toMatrix'], [Matrix.toLin'_mul],
    [LinearMap.ker_eq_bot] and [Matrix.invertibleEquivDetInvertible] as
    the statement list only.

    Contents:
    1. Linear maps
    2. Matrices of composites
    3. Matrices are linear maps
    4. Invertible matrices

    Layer: LinearAlgebra.
    Dependencies: VectorSpace; Algebra GroupHom, Module, ModuleHom,
    FreeModule, FreeModuleRec, Matrix, MatrixRing; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.
From Quince.Algebra Require Import GroupHom Module ModuleHom FreeModule FreeModuleRec Matrix
  MatrixRing.
From Quince.LinearAlgebra Require Import VectorSpace.

Local Open Scope hierarchy_scope.

(** * 1. Linear maps *)

Section LinearMaps.

  Context {R : Type} `{IsRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  Global Instance ishprop_ismodulehom `{Funext} (f : M -> N) : IsHProp (IsModuleHom (R := R) f).
  Proof.
    apply hprop_allpath. intros [p s] [p' s'].
    destruct (path_ishprop p p'), (path_ishprop s s'). reflexivity.
  Qed.

  Theorem modulehom_injective (f : M -> N) `{!IsModuleHom (R := R) f}
    : (forall m, f m = 0 -> m = 0) <-> IsInjective f.
  Proof.
    split.
    - intros h m m' p. apply (group_cancel_r (op := plus) (- m')).
      refine (_ @ (group_inv_r (op := plus) m')^). apply h.
      rewrite (modulehom_plus f), (modulehom_neg f), p. exact (group_inv_r (op := plus) _).
    - intros i m p. apply i. exact (p @ (modulehom_zero f)^).
  Qed.

End LinearMaps.

(** A family is independent exactly when its combination map is injective. *)
Corollary lin_indep_injective `{Funext} {R : Type} `{IsRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} {k : nat}
  (vs : Fin k -> M) : lin_indep vs <-> IsInjective (fvec_rec k vs).
Proof. exact (modulehom_injective (fvec_rec k vs)). Qed.

Section Matrices.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 2. Matrices of composites *)

  Example matrix_of_hom_idmap (n : nat)
    : matrix_of_hom (idmap : fvec (R := R) n -> fvec n) = identity_matrix n := idpath.

  Theorem matrix_of_hom_compose {m n k : nat} (g : fvec (R := R) n -> fvec (R := R) m)
    `{!IsModuleHom (R := R) g} (f : fvec (R := R) k -> fvec (R := R) n)
    : matrix_of_hom (g o f) = matrix_mult (matrix_of_hom g) (matrix_of_hom f).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    exact (ap (fun w => w i) (matrix_of_hom_apply g (f (fbasis k j)))).
  Qed.

  Theorem matrix_of_hom_ext {m n : nat} (g g' : fvec (R := R) n -> fvec (R := R) m)
    (p : forall v, g v = g' v) : matrix_of_hom g = matrix_of_hom g'.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. exact (ap (fun w => w i) (p _)).
  Qed.

  (** * 3. Matrices are linear maps *)

  Definition equiv_matrix_hom (m n : nat)
    : matrix (R := R) m n
      <~> {g : fvec (R := R) n -> fvec (R := R) m & IsModuleHom (R := R) g}.
  Proof.
    snapply equiv_adjointify.
    - exact (fun A => (matrix_apply A; ismodulehom_matrix_apply A)).
    - exact (fun g => matrix_of_hom g.1).
    - intros [g hg]. apply path_sigma_hprop. apply path_forall; intro v.
      exact (matrix_of_hom_apply g v)^.
    - exact matrix_apply_of_hom.
  Defined. (* data: its value is computed with *)

  Example equiv_matrix_hom_apply (m n : nat) (A : matrix (R := R) m n)
    : (equiv_matrix_hom m n A).1 = matrix_apply A := idpath.

  (** * 4. Invertible matrices *)

  Definition matrix_inverse {n : nat} (A B : matrix (R := R) n n) : Type
    := ((matrix_mult A B = identity_matrix n) * (matrix_mult B A = identity_matrix n))%type.

  Example matrix_inverse_identity (n : nat)
    : matrix_inverse (identity_matrix (R := R) n) (identity_matrix n)
    := (matrix_mult_identity_l _, matrix_mult_identity_l _).

  Theorem isequiv_matrix_apply {n : nat} (A B : matrix (R := R) n n) (p : matrix_inverse A B)
    : IsEquiv (matrix_apply A).
  Proof.
    snapply isequiv_adjointify.
    - exact (matrix_apply B).
    - intro v. refine ((matrix_apply_mult A B v)^ @ _).
      exact (ap (fun C => matrix_apply C v) (fst p) @ matrix_apply_identity v).
    - intro v. refine ((matrix_apply_mult B A v)^ @ _).
      exact (ap (fun C => matrix_apply C v) (snd p) @ matrix_apply_identity v).
  Qed.

  Theorem matrix_inverse_of_equiv {n : nat} (A : matrix (R := R) n n)
    `{!IsEquiv (matrix_apply A)} : matrix_inverse A (matrix_of_hom (matrix_apply A)^-1).
  Proof.
    split.
    - refine (ap (fun C => matrix_mult C _) (matrix_apply_of_hom A)^ @ _).
      refine ((matrix_of_hom_compose (matrix_apply A) _)^ @ _).
      exact (matrix_of_hom_ext _ idmap (eisretr (matrix_apply A))).
    - refine (ap (matrix_mult _) (matrix_apply_of_hom A)^ @ _).
      refine ((matrix_of_hom_compose _ (matrix_apply A))^ @ _).
      exact (matrix_of_hom_ext _ idmap (eissect (matrix_apply A))).
  Qed.

  Corollary matrix_invertible_iff {n : nat} (A : matrix (R := R) n n)
    : {B : matrix n n & matrix_inverse A B} <-> IsEquiv (matrix_apply A).
  Proof.
    split.
    - intros [B p]. exact (isequiv_matrix_apply A B p).
    - intro e. exact (_; matrix_inverse_of_equiv A).
  Qed.

End Matrices.
