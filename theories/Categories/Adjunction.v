(** Adjunctions between precategories. An adjunction from [F : C -> D]
    to [G : D -> C] is a unit [1 => G F] and a counit [F G => 1]
    satisfying the two triangle identities. It gives, for every [c] and
    [d], an equivalence between morphisms [F c -> d] and [c -> G d]:
    compose with the unit after applying [G], or with the counit after
    applying [F]; the triangle identities and naturality make the two
    inverse. The identity functor is adjoint to itself.

    Translated from UniMath CategoryTheory.Adjunctions.Core
    ([form_adjunction], [unit_from_left_adjoint],
    [counit_from_left_adjoint], [triangle_1_statement],
    [triangle_2_statement], [adjunction_hom_weq]; Benedikt Ahrens, Chris
    Kapulkin, Mike Shulman) into the Coq-HoTT foundation; a record with
    named projections in place of nested sigma types.

    Contents:
    1. The record [Adjunction]
    2. The hom-set equivalence
    3. The identity adjunction

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Adjunctions.Core (unit,
    counit, triangle identities); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1008 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation.

(** * 1. The record [Adjunction] *)

Record Adjunction {C D : PreCategory} (F : Functor C D) (G : Functor D C) := {
  adj_unit : NatTrans (functor_identity C) (functor_compose F G) ;
  adj_counit : NatTrans (functor_compose G F) (functor_identity D) ;
  adj_triangle_l : forall c : C, cat_comp (fmor F (adj_unit c)) (adj_counit (F c)) = cat_id (F c) ;
  adj_triangle_r : forall d : D, cat_comp (adj_unit (G d)) (fmor G (adj_counit d)) = cat_id (G d) }.

Arguments adj_unit {C D F G} _.
Arguments adj_counit {C D F G} _.
Arguments adj_triangle_l {C D F G} _ _.
Arguments adj_triangle_r {C D F G} _ _.

(** * 2. The hom-set equivalence *)

Section HomEquiv.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G).

  Definition adj_right {c : C} {d : D} (f : hom (F c) d) : hom c (G d)
    := cat_comp (adj_unit A c) (fmor G f).

  Definition adj_left {c : C} {d : D} (g : hom c (G d)) : hom (F c) d
    := cat_comp (fmor F g) (adj_counit A d).

  Lemma adj_left_right {c : C} {d : D} (f : hom (F c) d) : adj_left (adj_right f) = f.
  Proof.
    unfold adj_left, adj_right.
    refine (ap (fun w => cat_comp w _) (fmor_comp F _ _) @ _).
    refine (assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (nt_natural (adj_counit A) f) @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w f) (adj_triangle_l A c) @ _).
    exact (id_left f).
  Qed.

  Lemma adj_right_left {c : C} {d : D} (g : hom c (G d)) : adj_right (adj_left g) = g.
  Proof.
    unfold adj_left, adj_right.
    refine (ap (cat_comp _) (fmor_comp G _ _) @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (nt_natural (adj_unit A) g)^ @ _).
    refine (assoc' _ _ _ @ _).
    refine (ap (cat_comp g) (adj_triangle_r A d) @ _).
    exact (id_right g).
  Qed.

  Definition adj_hom_equiv (c : C) (d : D) : hom (F c) d <~> hom c (G d)
    := equiv_adjointify adj_right adj_left adj_right_left adj_left_right.

End HomEquiv.

(** * 3. The identity adjunction *)

Definition adjunction_identity (C : PreCategory)
  : Adjunction (functor_identity C) (functor_identity C).
Proof.
  snapply Build_Adjunction.
  - exact (nattrans_id (functor_identity C)).
  - exact (nattrans_id (functor_identity C)).
  - intro c. exact (id_left _).
  - intro d. exact (id_left _).
Defined. (* data: its value is computed with *)

Example adjunction_identity_unit (C : PreCategory) (c : C)
  : adj_unit (adjunction_identity C) c = cat_id c := idpath.
