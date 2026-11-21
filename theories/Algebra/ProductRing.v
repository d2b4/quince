(** The product of two rings. On pairs, addition is the biproduct of
    the additive groups and multiplication is taken in each component,
    so the ring laws hold componentwise; the product of two commutative
    rings is commutative. The projections are ring homomorphisms, and a
    pair of ring homomorphisms out of a common ring pairs to one into
    the product, the unique map commuting with the projections.

    Re-proved from Coq-HoTT Algebra.Rings.Ring ([ring_product],
    [ring_product_fst], [ring_product_snd], [ring_product_corec]; the
    module names no author) onto the Quince tower, with operation-class
    instances on the product type.

    Contents:
    1. The product ring
    2. Projections and pairing

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Ring; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 913 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures.
From Quince.Algebra Require Import Biproduct RingHom.

Local Open Scope hierarchy_scope.

(** * 1. The product ring *)

Section ProductRing.

  Context {A B : Type} `{IsRing A} `{IsRing B}.

  Global Instance plus_prod : Plus (prod A B) := biprod_op (opA := plus) (opB := plus).
  Global Instance zero_prod : Zero (prod A B) := (0, 0).
  Global Instance neg_prod : Neg (prod A B) := biprod_inv (invA := neg) (invB := neg).
  Global Instance mult_prod : Mult (prod A B) := fun x y => (fst x * fst y, snd x * snd y).
  Global Instance one_prod : One (prod A B) := (1, 1).

  Example mult_prod_pair (a a' : A) (b b' : B) : (a, b) * (a', b') = (a * a', b * b') := idpath.

  Global Instance isring_prod : IsRing (prod A B).
  Proof.
    snrefine (Build_IsRing _ _ _ _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact (isabgroup_biprod (opA := plus) (opB := plus)).
    - exact _.
    - intros [a b] [c d] [e f]. exact (path_prod' (sg_assoc a c e) (sg_assoc b d f)).
    - intros [a b]. exact (path_prod' (monoid_unit_l a) (monoid_unit_l b)).
    - intros [a b]. exact (path_prod' (monoid_unit_r a) (monoid_unit_r b)).
    - intros [a b] [c d] [e f]. exact (path_prod' (ring_distr_l a c e) (ring_distr_l b d f)).
    - intros [a b] [c d] [e f]. exact (path_prod' (ring_distr_r a c e) (ring_distr_r b d f)).
  Qed.

  Definition product_ring : Ring := Build_Ring (prod A B) _ _ _ _ _ isring_prod.

  Example product_ring_one : @one product_ring _ = (1, 1) := idpath.

  (** * 2. Projections and pairing *)

  Global Instance isringhom_fst : IsRingHom (fst : prod A B -> A)
    := Build_IsRingHom _ _ _ _ _ _ _ _ fst (fun _ _ => idpath) (fun _ _ => idpath) idpath.

  Global Instance isringhom_snd : IsRingHom (snd : prod A B -> B)
    := Build_IsRingHom _ _ _ _ _ _ _ _ snd (fun _ _ => idpath) (fun _ _ => idpath) idpath.

  Context {C : Type} `{IsRing C} (f : C -> A) (g : C -> B) `{!IsRingHom f} `{!IsRingHom g}.

  Definition ring_pair (x : C) : prod A B := (f x, g x).

  Example ring_pair_fst (x : C) : fst (ring_pair x) = f x := idpath.

  Global Instance isringhom_ring_pair : IsRingHom ring_pair.
  Proof.
    constructor.
    - intros x y. exact (path_prod' (ringhom_plus f x y) (ringhom_plus g x y)).
    - intros x y. exact (path_prod' (ringhom_mult f x y) (ringhom_mult g x y)).
    - exact (path_prod' (ringhom_one f) (ringhom_one g)).
  Qed.

  Theorem ring_pair_unique (h : C -> prod A B) (p : forall x, fst (h x) = f x)
    (q : forall x, snd (h x) = g x) (x : C) : h x = ring_pair x.
  Proof. exact (path_prod' (p x) (q x)). Qed.

End ProductRing.

Global Instance iscommutativering_prod {A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B}
  : IsCommutativeRing (prod A B).
Proof.
  refine (Build_IsCommutativeRing _ _ _ _ _ _ isring_prod _).
  intros [a b] [c d]. exact (path_prod' (cring_mult_comm a c) (cring_mult_comm b d)).
Qed.
