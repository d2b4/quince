(** The ideal completion of a reflexive abstract basis is algebraic,
    its principal ideals a compact basis; and Hausdorff separation in
    any ideal completion, read through the elements of the ideals.

    Translated from UniMath.OrderTheory.DCPOs.Examples.IdealCompletion
    (Niels van der Weide), sections 5 and 6, into the Coq-HoTT
    foundation, over [IdealCompletion.v]'s completion without
    resizing.  Upstream's compact basis laws are a sigma type; here
    they are the fields of [CompactBasis]'s record [compact_basis].
    The Hausdorff characterisation goes through
    [HausdorffSeparated]'s [is_hausdorff_separated_iff_basis], as
    upstream's goes through its basis.  A preorder is a reflexive
    basis ([AbstractBasis]'s [isabstractbasis_preorder]), so its ideal
    completion is algebraic.

    Contents:
    1. The compact basis of principal ideals; the completion of a
       reflexive basis is algebraic
    2. Hausdorff separation in the completion

    Layer: OrderTheory.
    Dependencies: AbstractBasis, IdealCompletion, Preorders, DCPOs,
    WayBelow, DCPOBasis, AlgebraicDCPO, CompactBasis,
    HausdorffSeparated, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Orders.
From Quince.OrderTheory Require Import
  Preorders DirectedSets LeastUpperBounds DCPOs WayBelow DCPOBasis
  AlgebraicDCPO CompactBasis HausdorffSeparated AbstractBasis IdealCompletion.

Local Open Scope dcpo_scope.

(** * 1. Reflexive bases give algebraic completions *)

Section Algebraic.

  Context `{Univalence} {B : Type} (R : Relation B) `{!IsAbstractBasis R}.
  Context (HR : is_reflexive_abstract_basis R).

  Local Notation C := (ideal_completion R).
  Local Notation pi := (principal_ideal R).

  Lemma in_principal_ideal_self (b : B) : in_ideal R b (pi b).
  Proof.
    exact (HR b).
  Qed.

  Lemma is_compact_principal_ideal (b : B) : is_compact_el (pi b).
  Proof.
    exact (principal_ideal_way_below R (in_principal_ideal_self b)).
  Qed.

  (** The principal ideals inside [I]: by reflexivity, those of the
      elements of [I]. *)
  Lemma is_directed_principal_le (I : C)
    : is_directed (dcpo_rel C) (compact_basis_le_map pi I).
  Proof.
    split.
    - refine (Trunc_functor _ _ (ideal_inhabited (ideal_isideal R I))).
      intros [b Pb]. exact (b; principal_ideal_le R Pb).
    - intros [b1 p1] [b2 p2].
      refine (Trunc_functor _ _ (ideal_directed (ideal_isideal R I)
                                   (p1 b1 (in_principal_ideal_self b1))
                                   (p2 b2 (in_principal_ideal_self b2)))).
      intros [t [[Pt r1] r2]].
      exact ((t; principal_ideal_le R Pt);
             (principal_ideal_monotone R r1, principal_ideal_monotone R r2)).
  Qed.

  Lemma is_lub_principal_le (I : C)
    : is_least_upperbound (dcpo_rel C) (compact_basis_le_map pi I) I.
  Proof.
    split.
    - intros [b p]. exact p.
    - intros J HJ a Pa.
      exact (HJ (a; principal_ideal_le R Pa) a (in_principal_ideal_self a)).
  Qed.

  Definition ideal_completion_compact_basis : compact_basis C :=
    Build_compact_basis B pi is_compact_principal_ideal
      is_directed_principal_le is_lub_principal_le.

  Example ideal_completion_compact_basis_map (b : B)
    : ideal_completion_compact_basis b = pi b.
  Proof.
    reflexivity.
  Qed.

  (** The ideal completion of a reflexive basis is algebraic. *)
  Theorem ideal_completion_is_algebraic : is_algebraic_dcpo C.
  Proof.
    exact (tr (algebraic_struct_from_compact_basis ideal_completion_compact_basis)).
  Qed.

End Algebraic.

(** The ideals of a preorder form an algebraic DCPO. *)
Corollary preorder_ideal_completion_is_algebraic `{Univalence}
    {A : Type} `{Le A} `{!IsPreOrder A}
  : is_algebraic_dcpo (ideal_completion (B := A) le).
Proof.
  exact (@ideal_completion_is_algebraic _ A le isabstractbasis_preorder
           (@reflexivity A le _)).
Qed.

(** * 2. Hausdorff separation in the completion *)

Section Hausdorff.

  Context `{Univalence} {B : Type} (R : Relation B) `{!IsAbstractBasis R}.

  Local Notation C := (ideal_completion R).
  Local Notation pi := (principal_ideal R).

  (** Two ideals are Hausdorff separated exactly when they hold
      elements whose principal ideals are way-below no common
      principal ideal. *)
  Theorem hausdorff_separated_ideal_completion (x y : C)
    : is_hausdorff_separated x y
      <~> merely { b1 : B & { b2 : B &
            (in_ideal R b1 x * in_ideal R b2 y)
            * ~ merely { b3 : B & (pi b1 ≪ pi b3) * (pi b2 ≪ pi b3) } } }.
  Proof.
    pose (e := is_hausdorff_separated_iff_basis (ideal_completion_basis R) x y).
    apply equiv_iff_hprop.
    - intro h. refine (Trunc_rec _ (e h)). intros [b1 [b2 [[p1 p2] n]]].
      refine (Trunc_rec _ (from_way_below_ideal R p1)). intros [c [Pc r]].
      refine (Trunc_rec _ (from_way_below_ideal R p2)). intros [d [Pd s]].
      apply tr. exists c, d. refine ((Pc, Pd), _).
      refine (Trunc_rec _). intros [t [q1 q2]].
      exact (n (tr (t; (trans_le_way_below r q1, trans_le_way_below s q2)))).
    - intro h. apply e^-1. refine (Trunc_functor _ _ h).
      intros [b1 [b2 [[P1 P2] n]]].
      exact (b1; (b2; ((principal_ideal_way_below R P1,
                        principal_ideal_way_below R P2), n))).
  Qed.

End Hausdorff.
