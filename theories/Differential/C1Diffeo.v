(** C¹ diffeomorphisms between open subsets of [Rⁿ]. [IsC1DiffeoOn U V
    g h Dg Dh] says that [U] and [V] are open, that [g] maps [U] into [V]
    and [h] maps [V] into [U], inverse to each other there, and that both
    have derivatives [matrix_apply (Dg x)], [matrix_apply (Dh y)] whose
    matrices have continuous rows. Differential/C1On shows the two maps
    are then [C¹] in Differential/CkOn's sense, and conversely.

    The Jacobians are inverse ([det_jacobian_inverse]): on [U], [h ∘ g]
    is the identity near [x], so the chain rule and the uniqueness of the
    derivative give [Dh (g x) · Dg x = I]. Examples: the identity is a C¹
    diffeomorphism of [Rⁿ], with its Jacobian identity.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7, Theorem 10.7.2 (p. 134), there for the Riemann integral; and
    Sjamaar, *Manifolds and Differential Forms*, revised 2017 edition,
    Theorem B.9 (p. 151), for C¹ diffeomorphisms between open sets.
    Measurability of images is in Differential/DiffeoMeasurable, the cube
    estimate in Differential/DiffeoCube.

    Contents:
    1. C¹ diffeomorphisms between open sets
    2. The Jacobian identity
    3. Examples

    Layer: Differential.
    Dependencies: Analysis FrechetDerivative, DirectionalDerivative,
    VecChainRule, OpenVec, OpenSubsets, ContinuityVec; LinearAlgebra
    DotProduct, Determinant, DetInvertible, SymmetricIdempotent; Algebra
    ModuleHom, FreeModule, Matrix, MatrixRing; Reals Axioms; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct Determinant DetInvertible
  SymmetricIdempotent.
From Quince.Analysis Require Import FrechetDerivative DirectionalDerivative VecChainRule OpenVec OpenSubsets
  ContinuityVec.

Local Open Scope hierarchy_scope.

(** * 1. C¹ diffeomorphisms between open sets *)

Class IsC1DiffeoOn `{Funext} {n : nat} (U V : fvec (R := R) n -> HProp)
  (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) := {
  diffeo_open_dom : IsOpenVec U ;
  diffeo_open_cod : IsOpenVec V ;
  diffeo_maps_to : MapsInto U V g ;
  diffeo_maps_from : MapsInto V U h ;
  diffeo_hg : forall x, U x -> h (g x) = x ;
  diffeo_gh : forall y, V y -> g (h y) = y ;
  diffeo_deriv_g : forall x, U x -> HasDerivativeAt g x (matrix_apply (Dg x)) ;
  diffeo_deriv_h : forall y, V y -> HasDerivativeAt h y (matrix_apply (Dh y)) ;
  diffeo_cont_g : forall x, U x -> forall i, continuous_at_vec (fun z => Dg z i) x ;
  diffeo_cont_h : forall y, V y -> forall i, continuous_at_vec (fun z => Dh z i) y }.

Section Diffeo.

  Context `{Univalence} `{ExcludedMiddle} {n : nat} (U V : fvec (R := R) n -> HProp)
    (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
    `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** * 2. The Jacobian identity *)

  Lemma det_jacobian_inverse (x : fvec n) (u : U x) : det (Dg x) * det (Dh (g x)) = 1.
  Proof.
    pose proof (deriv_compose g h x _ _ (diffeo_deriv_g x u)
                  (diffeo_deriv_h (g x) (diffeo_maps_to x u))) as hc.
    pose proof (transport idmap (isopenvec_at U) diffeo_open_dom x u) as b.
    strip_truncations. destruct b as [r [pr hr]].
    assert (hloc : forall k, dot k k < r -> h (g (x + k)) = idmap (x + k))
      by (intros k kk; exact (diffeo_hg _ (hr k kk))).
    pose proof (deriv_unique idmap x _ _ (hasderivativeat_local _ idmap x _ r pr hloc hc)
                  (@deriv_linear _ n n idmap ismodulehom_idmap x)) as p.
    assert (q : matrix_mult (Dh (g x)) (Dg x) = identity_matrix n).
    { apply matrix_ext_apply. intros v. rewrite matrix_apply_mult, matrix_apply_identity.
      exact (ap10 p v). }
    rewrite Rmult_comm. exact (det_right_inverse _ _ q).
  Qed.

End Diffeo.

(** * 3. Examples *)

Definition isc1diffeoon_idmap `{Funext} (n : nat)
  : IsC1DiffeoOn (n := n) (fun _ => Build_HProp Unit) (fun _ => Build_HProp Unit) idmap idmap
      (fun _ => identity_matrix n) (fun _ => identity_matrix n).
Proof.
  assert (d : forall x : fvec (R := R) n,
             HasDerivativeAt idmap x (matrix_apply (identity_matrix n))).
  { intros x. rewrite (path_forall _ _ (@matrix_apply_identity R _ _ _ _ _ _ _ n)).
    exact (@deriv_linear _ n n idmap ismodulehom_idmap x). }
  exact (Build_IsC1DiffeoOn _ _ _ _ _ _ _ _ isopenvec_full isopenvec_full
           (fun _ _ => tt) (fun _ _ => tt) (fun _ _ => idpath) (fun _ _ => idpath)
           (fun x _ => d x) (fun x _ => d x)
           (fun x _ i => continuous_at_vec_const _ x) (fun x _ i => continuous_at_vec_const _ x)).
Qed.

Example det_jacobian_idmap `{Univalence} (n : nat) (x : fvec (R := R) n)
  : det (identity_matrix (R := R) n) * det (identity_matrix n) = 1
  := det_jacobian_inverse _ _ idmap idmap _ _ (IsC1DiffeoOn0 := isc1diffeoon_idmap n) x tt.
