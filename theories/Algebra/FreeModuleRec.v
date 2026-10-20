(** The universal property of the free module of rank [n]. Given [n]
    elements [m i] of a left module, the map [v ↦ Σ v i · m i] from
    the free module is a homomorphism: sums of coefficients split the
    sum, and a scalar passes through it. It sends the basis vector
    [e j] to [m j], as only the [j]-th term of the sum survives. It is
    the only such homomorphism, since every vector is [Σ v i · e i].
    So homomorphisms out of the free module of rank [n] correspond to
    [n]-tuples of elements.

    Original. The statement shape is that of Mathlib's [Basis.constr]
    with [Basis.constr_basis] and [Basis.ext], for the standard basis
    of [Fin n → R].

    Contents:
    1. The induced homomorphism
    2. Uniqueness

    Layer: Algebra.
    Dependencies: GroupHom, IntPower, PairSums, Module, ModuleHom,
    FreeModule; Combinatorics ListSum, FiniteSum; Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import GroupHom IntPower PairSums Module ModuleHom FreeModule.

Local Open Scope hierarchy_scope.

Section FreeModuleRec.

  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} (n : nat).

  (** * 1. The induced homomorphism *)

  Definition fvec_rec (m : Fin n -> M) (v : fvec n) : M
    := sum_fin n (fun i => scalar (v i) (m i)).

  Example fvec_rec_at (m : Fin n -> M) (v : fvec n)
    : fvec_rec m v = sum_fin n (fun i => scalar (v i) (m i)) := idpath.

  Global Instance ismodulehom_fvec_rec (m : Fin n -> M) : IsModuleHom (R := R) (fvec_rec m).
  Proof.
    constructor.
    - intros v w. unfold fvec_rec.
      refine (sum_fin_ext n _ _ (fun i => scalar_plus_l (v i) (w i) (m i)) @ _).
      exact (sum_fin_plus n _ _).
    - intros r v. unfold fvec_rec. refine (_ @ (scalar_sum_fin r n _)^).
      exact (sum_fin_ext n _ _ (fun i => scalar_mult r (v i) (m i))).
  Defined.

  Theorem fvec_rec_basis (m : Fin n -> M) (j : Fin n) : fvec_rec m (fbasis n j) = m j.
  Proof.
    unfold fvec_rec. refine (sum_fin_single n _ j _ @ _).
    - intros i q. change (scalar (kronecker n i j) (m i) = 0).
      rewrite (kronecker_neq n i j q). exact (scalar_zero_l _).
    - change (scalar (kronecker n j j) (m j) = m j). rewrite kronecker_refl. exact (scalar_one _).
  Qed.

  (** * 2. Uniqueness *)

  Theorem fvec_rec_unique `{Funext} (m : Fin n -> M) (g : fvec n -> M) `{!IsModuleHom (R := R) g}
    (h : forall j, g (fbasis n j) = m j) (v : fvec n) : g v = fvec_rec m v.
  Proof.
    refine (ap g (fvec_decompose n v) @ _).
    refine (grouphom_sum_fin (e := 0) (inv := neg) (eB := 0) (invB := neg) g n _ @ _).
    refine (sum_fin_ext n _ _ (fun i => modulehom_scalar g (v i) (fbasis n i) @ _)).
    exact (ap (scalar (v i)) (h i)).
  Qed.

  Corollary fvec_hom_ext `{Funext} (g g' : fvec n -> M) `{!IsModuleHom (R := R) g}
    `{!IsModuleHom (R := R) g'} (h : forall j, g (fbasis n j) = g' (fbasis n j)) (v : fvec n)
    : g v = g' v.
  Proof.
    refine (fvec_rec_unique (fun j => g' (fbasis n j)) g h v @ _).
    exact (fvec_rec_unique (fun j => g' (fbasis n j)) g' (fun _ => idpath) v)^.
  Qed.

End FreeModuleRec.

Example fvec_rec_zero {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
  `{!IsLeftModule R M} (m : Fin 0 -> M) (v : fvec (R := R) 0) : fvec_rec 0 m v = 0 := idpath.
