(** The ring of square matrices, and matrices acting on vectors. Under
    Funext the [n × n] matrices over a ring form a ring, in general not
    commutative, with the product of [Matrix] and the identity matrix
    as one. An [m × n] matrix sends a vector [v] of the free module of
    rank [n] to the vector [i ↦ Σ A i l · v l] of rank [m]. This is
    additive, takes products of matrices to composites and the identity
    matrix to the identity, and over a commutative ring it is a module
    homomorphism. Conversely, over a commutative ring every module
    homomorphism between free modules of finite rank is the action of
    the matrix whose columns are the images of the basis vectors.

    Re-proved from Coq-HoTT Algebra.Rings.Matrix ([matrix_ring]; the
    module names no author) onto the Quince tower; the action on
    vectors and the correspondence with homomorphisms are original,
    with the statement shape of Mathlib's [Matrix.toLin'] and
    [LinearMap.toMatrix']: the two round trips, [Matrix.toLin'_one] and
    [Matrix.toLin'_mul], over a commutative ring rather than a
    commutative semiring; that the correspondence is itself linear in
    the matrix, as Mathlib's linear equivalence is, is not proved.

    Contents:
    1. The ring of square matrices
    2. Matrices acting on vectors
    3. Homomorphisms as matrices

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Matrix; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1049 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring
  AlgebraStructures CRingNormal CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import GroupHom IntPower PairSums Module ModuleHom
  FreeModule FreeModuleRec Matrix.

Local Open Scope hierarchy_scope.

Section MatrixRing.

  Context {R : Type} `{IsRing R}.

  (** * 1. The ring of square matrices *)

  Global Instance mult_matrix (n : nat) : Mult (matrix n n) := matrix_mult.
  Global Instance one_matrix (n : nat) : One (matrix n n) := identity_matrix n.

  Global Instance isring_matrix `{Funext} (n : nat) : IsRing (matrix n n).
  Proof.
    snrefine (Build_IsRing _ _ _ _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact (lmodule_group (R := R)).
    - exact _.
    - exact matrix_mult_assoc.
    - exact matrix_mult_identity_l.
    - exact matrix_mult_identity_r.
    - exact matrix_mult_plus_l.
    - exact matrix_mult_plus_r.
  Qed.

  Definition matrix_ring `{Funext} (n : nat) : Ring := Build_Ring (matrix n n) _ _ _ _ _ _.

  Example matrix_ring_one `{Funext} (n : nat) : @one (matrix_ring n) _ = identity_matrix n
    := idpath.

  (** * 2. Matrices acting on vectors *)

  Definition matrix_apply {m n : nat} (A : matrix m n) (v : fvec n) : fvec m
    := fun i => sum_fin n (fun l => A i l * v l).

  Example matrix_apply_at {m n : nat} (A : matrix m n) (v : fvec n) (i : Fin m)
    : matrix_apply A v i = sum_fin n (fun l => A i l * v l) := idpath.

  Context `{Funext}.

  Lemma matrix_apply_plus {m n : nat} (A : matrix m n) (v w : fvec n)
    : matrix_apply A (v + w) = matrix_apply A v + matrix_apply A w.
  Proof.
    apply path_forall; intro i.
    exact (sum_fin_ext n _ _ (fun l => ring_distr_l _ _ _) @ sum_fin_plus n _ _).
  Qed.

  Theorem matrix_apply_mult {m n k : nat} (A : matrix m n) (B : matrix n k) (v : fvec k)
    : matrix_apply (matrix_mult A B) v = matrix_apply A (matrix_apply B v).
  Proof.
    apply path_forall; intro i. unfold matrix_apply, matrix_mult.
    refine (sum_fin_ext k _ _ (fun j => sum_fin_mult_r (v j) n _) @ _).
    refine (sum_fin_swap k n _ @ _).
    refine (sum_fin_ext n _ _ (fun l => _ @ (sum_fin_mult_l (A i l) k _)^)).
    exact (sum_fin_ext k _ _ (fun j => (sg_assoc (op := mult) _ _ _)^)).
  Qed.

  Theorem matrix_apply_identity {n : nat} (v : fvec n) : matrix_apply (identity_matrix n) v = v.
  Proof.
    apply path_forall; intro i. unfold matrix_apply, identity_matrix.
    refine (sum_fin_single n _ i _ @ _).
    - intros l q. rewrite (kronecker_neq n i l (fun p => q p^)). exact (ring_mult_0_l _).
    - rewrite kronecker_refl. exact (monoid_unit_l (op := mult) _).
  Qed.

End MatrixRing.

(** * 3. Homomorphisms as matrices *)

Section Homomorphisms.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Global Instance ismodulehom_matrix_apply {m n : nat} (A : matrix (R := R) m n)
    : IsModuleHom (R := R) (matrix_apply A).
  Proof.
    constructor.
    - exact (matrix_apply_plus A).
    - intros r v. apply path_forall; intro i. unfold matrix_apply.
      refine (_ @ (sum_fin_mult_l r n _)^). apply sum_fin_ext; intro l.
      change (A i l * (r * v l) = r * (A i l * v l)). cring_paths.
  Defined. (* data: an instance whose fields are computed with *)

  Definition matrix_of_hom {m n : nat} (g : fvec (R := R) n -> fvec (R := R) m)
    : matrix (R := R) m n
    := fun i j => g (fbasis n j) i.

  Example matrix_of_hom_at {m n : nat} (g : fvec (R := R) n -> fvec (R := R) m) (i : Fin m)
    (j : Fin n)
    : matrix_of_hom g i j = g (fbasis n j) i := idpath.

  Theorem matrix_of_hom_apply {m n : nat} (g : fvec (R := R) n -> fvec (R := R) m)
    `{!IsModuleHom (R := R) g} (v : fvec n) : g v = matrix_apply (matrix_of_hom g) v.
  Proof.
    refine (fvec_rec_unique n (fun j => g (fbasis n j)) g (fun _ => idpath) v @ _).
    apply path_forall; intro i. unfold fvec_rec, matrix_apply, matrix_of_hom.
    refine (sum_fin_hom (A := @fvec R m) (fun w => w i) idpath (fun _ _ => idpath) n _ @ _).
    apply sum_fin_ext; intro j. exact (cring_mult_comm _ _).
  Qed.

  Theorem matrix_apply_of_hom {m n : nat} (A : matrix (R := R) m n)
    : matrix_of_hom (matrix_apply A) = A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    unfold matrix_of_hom, matrix_apply, fbasis. refine (sum_fin_single n _ j _ @ _).
    - intros l q. rewrite (kronecker_neq n l j q). exact (ring_mult_0_r _).
    - rewrite kronecker_refl. exact (monoid_unit_r (op := mult) _).
  Qed.

End Homomorphisms.
