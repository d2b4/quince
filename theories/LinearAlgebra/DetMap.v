(** The determinant under a ring homomorphism and under scaling. A ring
    homomorphism [f] between commutative rings sends the Leibniz sum of
    [A] to the Leibniz sum of [f A], entry by entry: it passes through
    the sum, through each product of entries, and keeps each sign
    [± 1]. Multiplying every entry by [c] multiplies each product of
    [n] entries by [cⁿ], so [det (c A) = cⁿ det A], and
    [det (− A) = (− 1)ⁿ det A].

    Original over section 11's Determinant; the statement shapes are
    Mathlib's [RingHom.map_det] and [Matrix.det_smul] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [LinearAlgebra.Matrix.Determinant.Basic]).

    Contents:
    1. Ring homomorphisms
    2. Scaling every entry

    Layer: LinearAlgebra.
    Dependencies: PermSum, Determinant; Algebra SymmetricGroup, Sign,
    RingHom, Matrix, CRingTactic;
    Combinatorics ListSum, FiniteSum, FiniteSumRing; Hierarchy
    Operations, Notations, Monoid, Ring, Power; HoTT Basics, Types,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import SymmetricGroup Sign RingHom Matrix CRingTactic.
From Quince.LinearAlgebra Require Import PermSum Determinant.

Local Open Scope hierarchy_scope.

(** * 1. Ring homomorphisms *)

Section DetMap.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} {S : Type} `{IsCommutativeRing S}
    (f : R -> S) `{!IsRingHom f}.

  #[local] Instance iscommutativemonoid_plus_detmap_R : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  #[local] Instance iscommutativemonoid_plus_detmap_S : IsCommutativeMonoid (A := S) plus zero
    := iscommutativemonoid_isabgroup.

  Lemma ringhom_prod_fin (n : nat) (u : Fin n -> R)
    : f (prod_fin n u) = prod_fin n (fun i => f (u i)).
  Proof.
    exact (@sum_fin_hom R S mult one mult one f (ringhom_one f) (ringhom_mult f) n u).
  Qed.

  Lemma ringhom_sign_ring {n : nat} (s : perm (Fin n)) : f (sign_ring s) = sign_ring s.
  Proof.
    unfold sign_ring. destruct (sign s).
    - exact (ringhom_neg f _ @ ap neg (ringhom_one f)).
    - exact (ringhom_one f).
  Qed.

  Theorem det_map {n : nat} (A : matrix (R := R) n n)
    : f (det A) = det (fun i j => f (A i j)).
  Proof.
    unfold det. refine (fsum_hom f (ringhom_zero f) (ringhom_plus f) _ @ _).
    apply fsum_ext. intro s. unfold leibniz_term.
    exact (ringhom_mult f _ _ @ ap011 mult (ringhom_sign_ring s) (ringhom_prod_fin n _)).
  Qed.

End DetMap.

(** * 2. Scaling every entry *)

Section DetScale.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_detscale : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  Lemma prod_fin_scale (n : nat) (c : R) (u : Fin n -> R)
    : prod_fin n (fun i => c * u i) = npow c n * prod_fin n u.
  Proof.
    unfold prod_fin.
    refine (@sum_fin_plus R mult one iscommutativemonoid_mult_iscommutativering n _ _ @ _).
    exact (ap (fun w => w * _)
             (@sum_fin_const_npow R mult one iscommutativemonoid_mult_iscommutativering n c)).
  Qed.

  Theorem det_scale (c : R) {n : nat} (A : matrix (R := R) n n)
    : det (fun i j => c * A i j) = npow c n * det A.
  Proof.
    unfold det. refine (_ @ (fsum_mult_l _ _)^). apply fsum_ext. intro s.
    unfold leibniz_term. rewrite (prod_fin_scale n c (fun i => A i (s i))). cring_paths.
  Qed.

  Theorem det_neg {n : nat} (A : matrix (R := R) n n)
    : det (fun i j => - A i j) = npow (- 1) n * det A.
  Proof.
    refine (_ @ det_scale (- 1) A). apply ap. funext i j. cring_paths.
  Qed.

End DetScale.
