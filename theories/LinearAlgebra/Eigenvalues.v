(** Eigenvalues and eigenvectors of a square matrix. Over a
    commutative ring a vector [v] is an eigenvector of [A] for the
    scalar [c] when [A v = c v]; zero is one for every [c], and the
    eigenvectors for [c] are a submodule, the kernel of [c I − A]. The
    determinant of [c I − A] is the characteristic polynomial at [c]
    (section 11's CharPoly). So over a decidable field with decidable
    paths, [c] is an eigenvalue, a non-zero eigenvector for it merely
    existing, exactly when it is a root of the characteristic
    polynomial (KernelNonzero), being an eigenvalue is decidable, and
    an eigenvector for a root is computed. Eigenvectors of pairwise
    distinct eigenvalues are linearly independent: applying
    [cₖ I − A] to a vanishing combination of [k + 1] of them kills the
    last and scales the others by the non-zero [cₖ − cⱼ].
    Original over section 11's VectorSpace, CharPoly and KernelNonzero.
    The definitions follow agda-unimath's eigenelements of a linear
    endomap, the kernel of [v ↦ f v − c v] (agda-unimath, commit
    75518656f287c203b41cb7f71df46e02b987a084,
    [spectral-theory.eigenvalues-eigenelements-linear-endomaps-left-modules-commutative-rings]
    and [spectral-theory.eigenvalues-eigenvectors-linear-endomaps-vector-spaces]);
    the theorems' shapes are Mathlib's
    [Module.End.hasEigenvalue_iff_isRoot_charpoly] and
    [Module.End.eigenvectors_linearIndependent'] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [LinearAlgebra.Eigenspace.Charpoly] and [Eigenspace.Basic]).
    Contents:
    1. Eigenvectors
    2. Eigenvalues and the characteristic polynomial
    3. Distinct eigenvalues
    4. Over the two-element field
    Layer: LinearAlgebra.
    Dependencies: VectorSpace, Invertible (an example's matrix),
    Determinant, CharPoly, KernelNonzero; Combinatorics ListSum,
    FiniteSum, FiniteSumRing; Algebra IntPower, Module, ModuleHom,
    Submodule, FreeModule, FreeModuleRec, Matrix, MatrixRing,
    Polynomial, PolyEval, CRingTactic; Hierarchy Operations, Notations,
    Monoid, Group, Ring, Field, DecField, FinSets; HoTT Basics, Types,
    Truncations.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid
  Group Ring Field DecField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import IntPower Module ModuleHom Submodule FreeModule FreeModuleRec
  Matrix MatrixRing Polynomial PolyEval CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace Invertible Determinant CharPoly KernelNonzero.

Local Open Scope hierarchy_scope.

Section Eigenvectors.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Eigenvectors *)

  Definition is_eigenvector {n : nat} (A : matrix (R := R) n n) (c : R) (v : fvec n) : Type
    := matrix_apply A v = scalar c v.

  Global Instance ishprop_is_eigenvector {n : nat} (A : matrix (R := R) n n) (c : R)
    (v : fvec n) : IsHProp (is_eigenvector A c v)
    := _.

  (** The matrix [c I − A], the characteristic matrix at [c]. *)
  Definition eigen_matrix {n : nat} (A : matrix (R := R) n n) (c : R) : matrix (R := R) n n
    := fun i j => kronecker n i j * c - A i j.

  Lemma eigen_matrix_apply {n : nat} (A : matrix (R := R) n n) (c : R) (v : fvec n)
    : matrix_apply (eigen_matrix A c) v = scalar c v - matrix_apply A v.
  Proof.
    apply path_forall; intro i. unfold matrix_apply, eigen_matrix.
    refine (sum_fin_ext n _ _ (fun l => ring_distr_r _ _ _) @ sum_fin_plus n _ _ @ _).
    refine (ap011 (plus (A := R)) _ _).
    - refine (sum_fin_ext n _ (fun l => c * (v l * kronecker n i l)) (fun l => _) @ _).
      + cring_paths.
      + exact ((sum_fin_mult_l c n _)^ @ ap (mult c) (sum_kronecker n v i)).
    - refine (sum_fin_ext n _ _ (fun l => ring_neg_mult_l _ _) @ _).
      exact (sum_fin_neg n _).
  Qed.

  (** [c I − A] as a difference of matrices. *)
  Lemma eigen_matrix_shift {n : nat} (A : matrix (R := R) n n) (c : R)
    : eigen_matrix A c = scalar c (identity_matrix n) - A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    change (kronecker n i j * c - A i j = c * kronecker n i j - A i j). cring_paths.
  Qed.

  Theorem eigenvector_iff_kernel {n : nat} (A : matrix (R := R) n n) (c : R) (v : fvec n)
    : is_eigenvector A c v <-> matrix_apply (eigen_matrix A c) v = 0.
  Proof.
    unfold is_eigenvector. rewrite eigen_matrix_apply. split; intro e.
    - rewrite e. exact (group_inv_r (op := plus) _).
    - symmetry. apply (group_cancel_r (op := plus) (- matrix_apply A v)).
      exact (e @ (group_inv_r (op := plus) _)^).
  Qed.

  Example is_eigenvector_zero {n : nat} (A : matrix (R := R) n n) (c : R)
    : is_eigenvector A c 0
    := modulehom_zero (matrix_apply A) @ (scalar_zero_r c)^.

  Global Instance issubmodule_eigenvector {n : nat} (A : matrix (R := R) n n) (c : R)
    : IsSubmodule (R := R) (is_eigenvector A c).
  Proof.
    refine (issubmodule_criterion _ _ _ _).
    - exact (is_eigenvector_zero A c).
    - intros v w ev ew. unfold is_eigenvector in *.
      rewrite matrix_apply_plus, ev, ew. exact (scalar_plus_r c v w)^.
    - intros r v ev. unfold is_eigenvector in *.
      rewrite (modulehom_scalar (matrix_apply A) r v), ev.
      rewrite <- !scalar_mult. exact (ap (fun s => scalar s v) (cring_mult_comm r c)).
  Qed.

  (** [det (c I − A)] is the characteristic polynomial at [c]. *)
  Lemma det_eigen_matrix {n : nat} (A : matrix (R := R) n n) (c : R)
    : det (eigen_matrix A c) = eval (charpoly A) c.
  Proof. exact (eval_charpoly A c)^. Qed.

End Eigenvectors.

Section Eigenvalues.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 2. Eigenvalues and the characteristic polynomial *)

  Definition eigenvector_nonzero {n : nat} (A : matrix (R := F) n n) (c : F) : Type
    := {v : fvec n & (is_eigenvector A c v * (v <> 0))%type}.

  Definition is_eigenvalue {n : nat} (A : matrix (R := F) n n) (c : F) : Type
    := merely (eigenvector_nonzero A c).

  Lemma eigenvector_kernel {n : nat} (A : matrix (R := F) n n) (c : F)
    : eigenvector_nonzero A c <-> kernel_nonzero (eigen_matrix A c).
  Proof.
    split; intros [v [e nv]]; exists v; split; try exact nv.
    - exact (fst (eigenvector_iff_kernel A c v) e).
    - exact (snd (eigenvector_iff_kernel A c v) e).
  Qed.

  Definition eigenvector_of_root {n : nat} (A : matrix (R := F) n n) (c : F)
    (r : eval (charpoly A) c = 0) : eigenvector_nonzero A c.
  Proof.
    destruct (det_zero_kernel (eigen_matrix A c) (det_eigen_matrix A c @ r)) as [v [e nv]].
    exact (v; (snd (eigenvector_iff_kernel A c v) e, nv)).
  Defined. (* data: its value is computed with *)

  Theorem eigenvalue_iff_root {n : nat} (A : matrix (R := F) n n) (c : F)
    : is_eigenvalue A c <-> eval (charpoly A) c = 0.
  Proof.
    split.
    - apply Trunc_rec. intro k.
      exact ((det_eigen_matrix A c)^ @ kernel_det_zero _ (fst (eigenvector_kernel A c) k)).
    - intro r. exact (tr (eigenvector_of_root A c r)).
  Qed.

  Definition eigenvalue_dec {n : nat} (A : matrix (R := F) n n) (c : F)
    : Decidable (is_eigenvalue A c).
  Proof.
    destruct (dec_paths (eval (charpoly A) c) 0) as [r | r].
    - left. exact (snd (eigenvalue_iff_root A c) r).
    - right. intro e. exact (r (fst (eigenvalue_iff_root A c) e)).
  Defined. (* data: its value is computed with *)

  (** * 3. Distinct eigenvalues *)

  Lemma eigen_matrix_eigenvector {n : nat} (A : matrix (R := F) n n) (c d : F) (v : fvec n)
    (e : is_eigenvector A d v) : matrix_apply (eigen_matrix A c) v = scalar (c - d) v.
  Proof.
    rewrite eigen_matrix_apply, e. apply path_forall; intro i.
    change (c * v i + - (d * v i) = (c - d) * v i). cring_paths.
  Qed.

  Theorem eigenvectors_lin_indep {n k : nat} (A : matrix (R := F) n n) (cs : Fin k -> F)
    (vs : Fin k -> fvec n) (hc : forall i j, cs i = cs j -> i = j)
    (he : forall j, is_eigenvector A (cs j) (vs j)) (hn : forall j, vs j <> 0)
    : lin_indep (R := F) vs.
  Proof.
    revert cs vs hc he hn. induction k as [| k IH]; intros cs vs hc he hn.
    - exact (lin_indep_empty vs).
    - intros c z.
      pose (d := cs (inr tt)).
      assert (zi : forall j, c (inl j) = 0).
      { refine (fun j => _).
        assert (s : forall j, (d - cs (inl j)) * c (inl j) = 0).
        { refine (ap10 (IH (cs o inl) (vs o inl) (fun i j q => _) (fun j => he (inl j))
                         (fun j => hn (inl j)) (fun j => (d - cs (inl j)) * c (inl j)) _)).
          - exact (path_sum_inl _ (hc (inl i) (inl j) q)).
          - refine (_ @ ap (matrix_apply (eigen_matrix A d)) z
                       @ modulehom_zero (matrix_apply (eigen_matrix A d))). symmetry.
            unfold fvec_rec. rewrite (grouphom_sum_fin (op := plus) (opB := plus)
                                        (matrix_apply (eigen_matrix A d))).
            simpl. rewrite (modulehom_scalar (matrix_apply (eigen_matrix A d))).
            rewrite (eigen_matrix_eigenvector A d d _ (he (inr tt))).
            rewrite (group_inv_r (op := plus) d), scalar_zero_l, scalar_zero_r,
              (monoid_unit_r (op := plus)).
            apply sum_fin_ext; intro l.
            rewrite (modulehom_scalar (matrix_apply (eigen_matrix A d))).
            rewrite (eigen_matrix_eigenvector A d _ _ (he (inl l))).
            rewrite <- scalar_mult. exact (ap (fun s => scalar s _) (cring_mult_comm _ _)). }
        destruct (dec_paths (c (inl j)) 0) as [q | q]; [exact q |].
        assert (nd : d - cs (inl j) <> 0).
        { intro p. apply (inl_ne_inr j tt). apply (hc (inl j) (inr tt)).
          symmetry. apply (group_cancel_r (op := plus) (- cs (inl j))).
          exact (p @ (group_inv_r (op := plus) _)^). }
        elim (q (scalar_cancel (d - cs (inl j)) (c (inl j)) nd (s j))). }
      apply path_forall; intros [j | []]; [exact (zi j) |].
      destruct (dec_paths (c (inr tt)) 0) as [q | q]; [exact q |].
      elim (hn (inr tt)). apply (scalar_cancel (c (inr tt)) (vs (inr tt)) q).
      refine (_ @ z). unfold fvec_rec. simpl. symmetry.
      refine (ap (fun w => w + _) (sum_fin_vanish k _ (fun j => _)) @ monoid_unit_l _).
      rewrite (zi j). exact (scalar_zero_l _).
  Qed.

End Eigenvalues.

(** * 4. Over the two-element field

    The upper triangular [[1, 1], [0, 1]] has the eigenvalue [1] and
    not [0]; the matrix of ones has the eigenvalue [0], with the
    computed eigenvector [(1, 1)]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition eigenvalue_bool `{Funext} {n : nat} (A : matrix (R := Bool) n n) (c : Bool) : Bool
    := match eigenvalue_dec A c with inl _ => true | inr _ => false end.

  Example eigenvalue_bool_unipotent `{Funext}
    : (eigenvalue_bool unipotent_bool true, eigenvalue_bool unipotent_bool false) = (true, false)
    := idpath.

  Example eigen_matrix_bool `{Funext}
    : match eigenvector_of_root (F := Bool) (fun (_ _ : Fin 2) => true) false idpath with
      | (v; _) => (v (inl (inr tt)), v (inr tt)) end = (true, true)
    := idpath.

End Bool.
