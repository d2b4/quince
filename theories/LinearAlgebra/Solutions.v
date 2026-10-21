(** The solutions of a linear system [A v = b]. Given one solution
    [v0], subtracting it is an equivalence from the solutions onto the
    kernel, the solutions of [A v = 0]: the solutions are [v0] plus the
    kernel. The matrix kernel is the total space of Algebra/KernelImage's
    [kernel] of [v ↦ A v], which Algebra/Submodule makes a submodule.
    The solutions are the fibre of [v ↦ A v] over [b], so when [A] is
    invertible there is exactly one. An invertible left factor
    keeps the solutions.

    Original over section 11's LinearMap and RowSwitch; the statements
    are the textbook ones (the general solution of an inhomogeneous
    system as a particular solution plus the homogeneous solutions;
    Mathlib [Matrix.mulVec] and [LinearMap.ker] for the shapes).

    Contents:
    1. Solutions and the kernel
    2. One solution plus the kernel
    3. Exactly one solution

    Layer: LinearAlgebra.
    Dependencies: LinearMap, RowSwitch; Algebra KernelImage, Module,
    ModuleHom, Submodule, FreeModule, Matrix, MatrixRing, CRingTactic;
    Hierarchy Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import KernelImage Module ModuleHom Submodule FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import LinearMap RowSwitch.

Local Open Scope hierarchy_scope.

Section Solutions.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Solutions and the kernel *)

  Definition solutions {m n : nat} (A : matrix (R := R) m n) (b : fvec (R := R) m) : Type
    := {v : fvec n & matrix_apply A v = b}.

  (** [KernelImage]'s kernel of [v ↦ A v], as a type. *)

  Definition matrix_kernel {m n : nat} (A : matrix (R := R) m n) : Type
    := {v : fvec n & kernel (eB := 0) (matrix_apply A) v}.

  Example matrix_kernel_solutions {m n : nat} (A : matrix (R := R) m n)
    : matrix_kernel A = solutions A 0 := idpath.

  Example issubmodule_matrix_kernel {m n : nat} (A : matrix (R := R) m n)
    : IsSubmodule (R := R) (kernel (eB := 0) (matrix_apply A)) := _.

  Lemma matrix_apply_zero {m n : nat} (A : matrix (R := R) m n)
    : matrix_apply A (0 : fvec n) = 0.
  Proof. exact (modulehom_zero (R := R) (matrix_apply A)). Qed.

  Example matrix_kernel_zero {m n : nat} (A : matrix (R := R) m n) : matrix_kernel A
    := (0; matrix_apply_zero A).

  (** * 2. One solution plus the kernel *)

  Lemma matrix_apply_minus {m n : nat} (A : matrix (R := R) m n) (v w : fvec n)
    : matrix_apply A (v - w) = matrix_apply A v - matrix_apply A w.
  Proof.
    exact (matrix_apply_plus A v (- w) @ ap (plus _) (modulehom_neg (R := R) (matrix_apply A) w)).
  Qed.

  Definition equiv_solutions_kernel {m n : nat} (A : matrix (R := R) m n) (b : fvec m)
    (v0 : solutions A b) : solutions A b <~> matrix_kernel A.
  Proof.
    snapply equiv_adjointify.
    - intros [v e]. refine (v - v0.1; _).
      exact (matrix_apply_minus A v v0.1 @ ap011 (fun x y => x - y) e v0.2 @ group_inv_r b).
    - intros [w e]. refine (w + v0.1; _).
      exact (matrix_apply_plus A w v0.1 @ ap (fun x => x + _) e @ monoid_unit_l (op := plus) _
               @ v0.2).
    - intros [w e]. apply path_sigma_hprop.
      apply path_forall; intro i. change (w i + v0.1 i - v0.1 i = w i). cring_paths.
    - intros [v e]. apply path_sigma_hprop.
      apply path_forall; intro i. change (v i - v0.1 i + v0.1 i = v i). cring_paths.
  Defined. (* data: its value is computed with *)

  Example equiv_solutions_kernel_at {m n : nat} (A : matrix (R := R) m n) (b : fvec m)
    (v0 : solutions A b) (v : solutions A b) : (equiv_solutions_kernel A b v0 v).1 = v.1 - v0.1
    := idpath.

  (** * 3. Exactly one solution *)

  Theorem contr_solutions_invertible {n : nat} (A B : matrix (R := R) n n)
    (p : matrix_inverse A B) (b : fvec n) : Contr (solutions A b).
  Proof. pose proof (isequiv_matrix_apply A B p). exact (contr_map_isequiv (matrix_apply A) b). Qed.

  Theorem equiv_solutions_mult {m n : nat} (E E' : matrix (R := R) m m) (p : matrix_inverse E E')
    (A : matrix m n) (b : fvec m)
    : solutions A b <~> solutions (matrix_mult E A) (matrix_apply E b).
  Proof.
    apply equiv_functor_sigma_id; intro v.
    exact (equiv_iff_hprop_uncurried (matrix_inverse_solutions E E' p A v b)).
  Defined. (* data: an equivalence, whose inverse the decision of LinearSystem applies and its examples reduce *)

End Solutions.
