(** The dual of [Rⁿ] as a module, over a commutative ring. Dual's
    [dual_space n] is Functionals' [functionals (fvec n)] by definition,
    so it carries that module structure. The dual basis of the columns
    of an invertible [V], the rows of [V]'s inverse [W], is a basis of
    it, so it has dimension [n], and over a field with decidable paths
    no other. The matrix of the dual map with respect to two dual bases
    is the transpose of the map's matrix with respect to the bases.

    Original, following Axler, Linear Algebra Done Right, 4th ed.
    (2024): 3.111 (p. 105), [dim V′ = dim V], for [V = Rⁿ] over a
    commutative ring, by 3.116's dual basis (p. 107) rather than
    Axler's 3.72; 3.116, a dual basis is a basis of [V′], for the
    columns of an invertible matrix; 3.132 (p. 113), [M(T′) = (M(T))ᵗ],
    for [T] the map of an [m × n] matrix [A] and any bases of [Rⁿ] and
    [Rᵐ], given as the columns of invertible [V] and [V'] with inverses
    [W] and [W'], where [M(T)] is [W' A V]; the statement needs only [W],
    so [V'] is not named. Dual states these results for functions
    [fvec n -> R].

    Contents:
    1. The dual space as a module
    2. The dual basis is a basis
    3. The matrix of the dual map
    4. Over the two-element field

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Ring Field.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module ModuleHom FreeModule FreeModuleRec Matrix MatrixRing
  MatrixTranspose.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap DotProduct Dual Functionals
  Dimension.

Local Open Scope hierarchy_scope.

Section DualDimension.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. The dual space as a module *)

  Example dual_space_functionals (n : nat) : dual_space n = functionals (fvec (R := R) n)
    := idpath.

  (** The functional of the [i]-th row of [W], in the module. *)
  Definition dual_functional {n : nat} (W : matrix (R := R) n n) (i : Fin n)
    : functionals (fvec (R := R) n)
    := (dual_basis W i; ismodulehom_dual_basis W i).

  Example dual_functional_at {n : nat} (W : matrix (R := R) n n) (i : Fin n) (v : fvec n)
    : (dual_functional W i).1 v = matrix_apply W v i := idpath.

  (** A combination of functionals, evaluated at [v]. *)
  Lemma functionals_fvec_rec_at {n k : nat} (phis : Fin k -> functionals (fvec (R := R) n))
    (c : fvec (R := R) k) (v : fvec n)
    : (fvec_rec k phis c).1 v = sum_fin k (fun i => c i * (phis i).1 v).
  Proof.
    exact (sum_fin_hom (fun phi : functionals (fvec (R := R) n) => phi.1 v) idpath
      (fun _ _ => idpath) k _).
  Qed.

  (** Through [equiv_dual], [Dual]'s dual map is [Functionals]' [A′]. *)
  Example dual_hom_matrix {m n : nat} (A : matrix (R := R) m n) (psi : functionals (fvec (R := R) m))
    : (dual_hom (matrix_apply A) psi).1 = dual_map A psi.1 := idpath.

  (** * 2. The dual basis is a basis *)

  (** Axler 3.116, for the columns of an invertible [V]. *)
  Theorem is_basis_dual_functional {n : nat} (V W : matrix (R := R) n n)
    (p : matrix_inverse V W)
    : is_basis (F := R) (fun _ : functionals (fvec (R := R) n) => Unit) (dual_functional W).
  Proof.
    split.
    - intros c z. apply (dual_basis_indep V W p c). intro v.
      exact ((functionals_fvec_rec_at _ c v)^ @ ap (fun phi => phi.1 v) z).
    - intro phi. split; [intros _ | intros _; exact tt].
      refine (tr (fun i => phi.1 (matrix_col V i); _)).
      apply path_functionals. intro v.
      refine (functionals_fvec_rec_at _ _ v @ _).
      exact (dual_basis_expand (IsModuleHom0 := phi.2) V W p phi.1 v)^.
  Qed.

  (** Axler 3.111 for [Rⁿ]: its dual has dimension [n]. *)
  Theorem has_dim_dual (n : nat)
    : has_dim (F := R) (fun _ : functionals (fvec (R := R) n) => Unit) n.
  Proof.
    exact (tr (_; is_basis_dual_functional _ _ (matrix_inverse_identity n))).
  Qed.

  (** * 3. The matrix of the dual map *)

  Lemma matrix_apply_col {m n k : nat} (B : matrix (R := R) m n) (C : matrix (R := R) n k)
    (j : Fin k) : matrix_apply B (matrix_col C j) = matrix_col (matrix_mult B C) j.
  Proof.
    refine (ap (matrix_apply B) (matrix_apply_fbasis C j)^ @ _).
    exact ((matrix_apply_mult B C _)^ @ matrix_apply_fbasis _ j).
  Qed.

  (** Axler 3.132: for [V] invertible with inverse [W], and [W'] the
      inverse of an invertible [V'], the matrix of [A] in the bases of
      the columns of [V] and [V'] is [W' A V], and the dual map sends the
      [i]-th dual functional of [V'] to the combination of those of [V]
      whose coefficients are the [i]-th column of its transpose. The
      proof uses no hypothesis on [W']. *)
  Theorem dual_hom_matrix_transpose {m n : nat} (A : matrix (R := R) m n)
    (V W : matrix (R := R) n n) (p : matrix_inverse V W) (W' : matrix (R := R) m m) (i : Fin m)
    : dual_hom (matrix_apply A) (dual_functional W' i)
      = fvec_rec n (dual_functional W)
          (matrix_col (matrix_transpose (matrix_mult W' (matrix_mult A V))) i).
  Proof.
    apply path_functionals. intro v.
    refine (_ @ (functionals_fvec_rec_at _ _ v)^).
    refine (dual_basis_expand V W p (fun u => dual_basis W' i (matrix_apply A u)) v @ _).
    apply sum_fin_ext; intro j. apply (ap (fun x => x * _)).
    refine (ap (fun u => matrix_apply W' u i) (matrix_apply_col A V j) @ _).
    exact (ap10 (matrix_apply_col W' (matrix_mult A V) j) i).
  Qed.

End DualDimension.

(** Over a field with decidable paths the dual of [Fⁿ] has no other
    dimension. *)
Corollary has_dim_dual_unique `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}
  (n d : nat) (h : has_dim (F := F) (fun _ : functionals (fvec (R := F) n) => Unit) d)
  : d = n.
Proof. exact (has_dim_unique _ d n h (has_dim_dual n)). Qed.

(** * 4. Over the two-element field *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Context `{Funext}.

  (** The second dual functional of the standard basis reads off the
      second entry. *)
  Example dual_functional_bool
    : (dual_functional (identity_matrix 2) (inr tt)).1 (fbasis 2 (inr tt)) = true := idpath.

End Bool.
