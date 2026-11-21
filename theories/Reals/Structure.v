(** The structure of the real numbers [R] of Reals/Dedekind: the
    instances of the hierarchy at [R], each named once, and the
    [Hint Cut] list that keeps instance search on them. The constructive
    chain up to [R_strict_ordered_ring] takes at most [Univalence]; the
    classical [R_archimedean_field], [R_ordered_field] and [R_decfield]
    take [ExcludedMiddle] and [Univalence] as instance arguments.
    Reals/Axioms re-exports this file. Section 2 of Reals/Dedekind until
    2026-11-19 (known defect S2-21).

    Original over Reals/Dedekind; nothing is ported.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)


From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field
  OrderedRing LtOrEqOrderedRing.
From Quince.Numbers Require Import CutsOrder CutsModel.
From Quince.Reals Require Import Dedekind.
Local Open Scope hierarchy_scope.

(** Every constant of this file is monomorphic, as the axioms of
    Reals/Axioms were. A universe parameter of an operation would be
    fixed by a section [Context] over [R] above [Set], where a lemma
    proved with the structure asks for [Set]. *)
Local Unset Universe Polymorphism.

(** * The structure, its parts, and the [Hint Cut] list *)

(** The strict order of the cuts, which needs nothing. *)
Definition R_strict_order_cut : IsStrictOrder R.
Proof.
  snapply Build_IsStrictOrder.
  - exact Rlt_ishprop.
  - intros x [l]. exact (cut_lt_irrefl x l).
  - intros x y z [l] [m]. exact (Build_Rlt (cut_lt_trans x y z l m)).
Defined. (* data: an instance whose fields are computed with *)

(** The instances, each named once, at low priority, and reached by
    search only directly, not through a projection of the hierarchy.
    Each unfolds to a projection of the one above it, as on the axioms
    of Reals/Axioms, so that unification can solve an instance of a
    lemma stated over a larger structure: [R_ring] unfolds to
    [ordered_ring_ring R_ordered_ring], for instance. The chain is
    constructive up to [R_strict_ordered_ring], which takes univalence
    and no excluded middle, built from [R_cring_proof],
    [R_strict_order_cut] and [R_strict_ordered_ring_proof]; the
    classical [R_archimedean_field] is built over it, and
    [R_ordered_field] and [R_decfield] are its projections. *)
#[export] Instance R_strict_ordered_ring `{Univalence} : IsStrictOrderedRing R | 100.
Proof.
  pose (s := R_strict_ordered_ring_proof).
  snapply Build_IsStrictOrderedRing.
  - snapply Build_IsOrderedRing.
    + exact (cring_ring (IsCommutativeRing := R_cring_proof)).
    + exact (ispartialorder_lt_or_eq (A := R) (IsStrictOrder0 := R_strict_order_cut)).
    + exact (ordered_ring_plus_le_l (IsOrderedRing := strict_ordered_ring_ordered_ring)).
    + exact (ordered_ring_zero_le_one (IsOrderedRing := strict_ordered_ring_ordered_ring)).
    + exact (ordered_ring_mult_nonneg (IsOrderedRing := strict_ordered_ring_ordered_ring)).
  - exact R_strict_order_cut.
  - exact (strict_ordered_ring_lt_iff (IsStrictOrderedRing := s)).
  - exact (strict_ordered_ring_zero_lt_one (IsStrictOrderedRing := s)).
  - exact (strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := s)).
  - exact (strict_ordered_ring_mult_lt_r (IsStrictOrderedRing := s)).
Defined. (* data: an instance whose fields are computed with *)
#[export] Instance R_ordered_ring `{Univalence} : IsOrderedRing R | 100
  := strict_ordered_ring_ordered_ring (IsStrictOrderedRing := R_strict_ordered_ring).
#[export] Instance R_strict_order `{Univalence} : IsStrictOrder R | 100
  := strict_ordered_ring_strict_order (IsStrictOrderedRing := R_strict_ordered_ring).
#[export] Instance R_partial_order `{Univalence} : IsPartialOrder R | 100
  := ordered_ring_partial_order (IsOrderedRing := R_ordered_ring).
#[export] Instance R_ring `{Univalence} : IsRing R | 100
  := ordered_ring_ring (IsOrderedRing := R_ordered_ring).
#[export] Instance R_cring `{Univalence} : IsCommutativeRing R | 100
  := Build_IsCommutativeRing R _ _ _ _ _ R_ring
       (cring_mult_comm (IsCommutativeRing := R_cring_proof)).

Definition R1_neq_R0 `{Univalence} : ~ ((1 : R) = 0)
  := fun p => irreflexivity (0 : R)
       (transport (fun w : R => 0 < w) p strict_ordered_ring_zero_lt_one).

(** The classical instances: the decidable field over [R_cring], the
    ordered field over it and [R_strict_ordered_ring], and the
    Archimedean field over that; the inverse's laws, the trichotomy and
    the Archimedean property are [R_structure]'s. *)
#[export] Instance R_archimedean_field `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsArchimedeanField R.
Proof.
  pose (f := archimedean_field_ordered_field (IsArchimedeanField := @R_structure lem ua)).
  pose (d := ordered_field_decfield (IsOrderedField := f)).
  snapply Build_IsArchimedeanField.
  - snapply Build_IsOrderedField.
    + snapply Build_IsDecField.
      * exact R_cring.
      * exact R1_neq_R0.
      * exact (decfield_inv_0 (IsDecField := d)).
      * exact (decfield_mult_inv (IsDecField := d)).
    + exact R_strict_ordered_ring.
    + exact (ordered_field_trichotomy (IsOrderedField := f)).
  - exact (archimedean_field_archimedean (IsArchimedeanField := @R_structure lem ua)).
Defined. (* data: an instance whose fields are computed with *)
#[export] Instance R_ordered_field `{ExcludedMiddle} `{Univalence}
  : IsOrderedField R | 100 := archimedean_field_ordered_field.
#[export] Instance R_decfield `{ExcludedMiddle} `{Univalence}
  : IsDecField R | 100 := ordered_field_decfield.

#[export] Hint Cut [ _* (ordered_field_decfield | ordered_field_strict_ordered_ring
  | strict_ordered_ring_ordered_ring | strict_ordered_ring_strict_order
  | ordered_ring_ring | ordered_ring_partial_order | strict_order_mere
  | strict_order_irreflexive | strict_order_transitive | partial_order_preorder
  | partial_order_antisymmetric | decfield_cring | cring_ring | ring_plus_group
  | ring_mult_monoid)
  (R_ordered_field | R_strict_ordered_ring | R_ordered_ring | R_strict_order
  | R_partial_order | R_decfield | R_cring | R_ring) ] : typeclass_instances.

(** The classical structure is reached only directly: through
    [archimedean_field_ordered_field], a search for the strictly ordered
    ring or one of its parts with an [ExcludedMiddle] in context found
    [R_archimedean_field] first, and the lemma took excluded middle
    without needing it (piece 1 of the constructive route, 2026-11-19). *)
#[export] Hint Cut [ _* archimedean_field_ordered_field R_archimedean_field ]
  : typeclass_instances.

(** Instances, so that a search for them does not reach the classical
    structure, which the [Hint Cut] above forbids. *)
#[export] Instance R_plus_group `{Univalence} : IsAbGroup (A := R) plus zero neg | 100
  := ring_plus_group.
#[export] Instance R_plus_group_group `{Univalence} : IsGroup (A := R) plus zero neg | 100
  := abgroup_group (IsAbGroup := R_plus_group).
#[export] Instance R_plus_monoid `{Univalence} : IsMonoid (A := R) plus zero | 100
  := group_monoid (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).
#[export] Instance R_mult_monoid `{Univalence} : IsMonoid (A := R) mult one | 100
  := ring_mult_monoid.
#[export] Instance R_le_reflexive `{Univalence} : Reflexive (A := R) le | 100
  := preorder_reflexive (IsPreOrder := partial_order_preorder (IsPartialOrder := R_partial_order)).
#[export] Instance R_le_transitive `{Univalence} : Transitive (A := R) le | 100
  := preorder_transitive (IsPreOrder := partial_order_preorder (IsPartialOrder := R_partial_order)).
#[export] Instance R_le_antisymmetric `{Univalence} : AntiSymmetric (A := R) le | 100
  := partial_order_antisymmetric (IsPartialOrder := R_partial_order).
#[export] Instance R_lt_transitive : Transitive (A := R) lt | 100
  := strict_order_transitive (IsStrictOrder := R_strict_order_cut).
#[export] Instance R_lt_irreflexive : Irreflexive (A := R) lt | 100
  := strict_order_irreflexive (IsStrictOrder := R_strict_order_cut).

(** The reals as a semiring. *)
#[export] Instance issemiring_R `{Univalence} : IsSemiRing R
  := issemiring_isring.
#[export] Hint Cut [ _* semiring_plus_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Cut [ _* semiring_mult_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Extern 0 (IsCommutativeMonoid (A := R) plus zero) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.
