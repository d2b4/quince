(** Adjoint equivalences of precategories. An adjoint equivalence
    structure on [F : C -> D] is a right adjoint [G] whose unit
    [η : 1 => G F] and counit [ε : F G => 1] are isomorphisms. The
    identity functor carries one. The functor of an adjoint equivalence
    is fully faithful, with inverse on morphisms
    [g ↦ η_a · G g · η_b⁻¹], by naturality of [η] one way and by the
    triangle identity and naturality of [ε] the other; and it is split
    essentially surjective, [ε_b] exhibiting [b] as the image of [G b].

    Translated from UniMath CategoryTheory.Equivalences.Core
    ([forms_equivalence], [adj_equivalence_of_cats],
    [identity_functor_is_adj_equivalence]) and
    Equivalences.FullyFaithful ([inverse], [inverse_is_inverse_1],
    [inverse_is_inverse_2], [fully_faithful_from_equivalence],
    [functor_from_equivalence_is_essentially_surjective]; Benedikt
    Ahrens, Chris Kapulkin, Mike Shulman; revised by Marco Maggesi and
    Langston Barrett) into the Coq-HoTT foundation; reproved onto the
    records of Adjunction and Iso. Upstream states the mere form of
    essential surjectivity; the split form here is added.

    Contents:
    1. The record [AdjEquivalence]
    2. The functor of an equivalence is fully faithful
    3. The functor of an equivalence is essentially surjective

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Equivalences.Core,
    Equivalences.FullyFaithful; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1025 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso Adjunction
  FullyFaithful.

(** * 1. The record [AdjEquivalence] *)

Record AdjEquivalence {C D : PreCategory} (F : Functor C D) := {
  ae_inv : Functor D C ;
  ae_adj : Adjunction F ae_inv ;
  ae_unit_iso : forall c : C, IsIso (adj_unit ae_adj c) ;
  ae_counit_iso : forall d : D, IsIso (adj_counit ae_adj d) }.

Arguments ae_inv {C D F} _.
Arguments ae_adj {C D F} _.
Arguments ae_unit_iso {C D F} _ _.
Arguments ae_counit_iso {C D F} _ _.

Definition ae_unit {C D : PreCategory} {F : Functor C D} (E : AdjEquivalence F) (c : C)
  : Iso c (ae_inv E (F c))
  := Build_Iso C _ _ (adj_unit (ae_adj E) c) (ae_unit_iso E c).

Definition ae_counit {C D : PreCategory} {F : Functor C D} (E : AdjEquivalence F) (d : D)
  : Iso (F (ae_inv E d)) d
  := Build_Iso D _ _ (adj_counit (ae_adj E) d) (ae_counit_iso E d).

Definition identity_adj_equivalence (C : PreCategory) : AdjEquivalence (functor_identity C)
  := Build_AdjEquivalence C C (functor_identity C) (functor_identity C) (adjunction_identity C)
       (fun c => iso_is_iso (iso_id c)) (fun c => iso_is_iso (iso_id c)).

Example identity_adj_equivalence_unit (C : PreCategory) (c : C)
  : iso_mor (ae_unit (identity_adj_equivalence C) c) = cat_id c := idpath.

Section FromEquivalence.

  Context {C D : PreCategory} {F : Functor C D} (E : AdjEquivalence F).

  Let G := ae_inv E.
  Let eta := ae_unit E.
  Let eps := ae_counit E.

  (** * 2. The functor of an equivalence is fully faithful *)

  Definition ae_fmor_inv {a b : C} (g : hom (F a) (F b)) : hom a b
    := cat_comp (cat_comp (iso_mor (eta a)) (fmor G g)) (iso_inv (iso_is_iso (eta b))).

  Lemma ae_fmor_inv_fmor {a b : C} (f : hom a b) : ae_fmor_inv (fmor F f) = f.
  Proof.
    unfold ae_fmor_inv.
    refine (ap (fun w => cat_comp w _) (nt_natural (adj_unit (ae_adj E)) f)^ @ _).
    refine (assoc' _ _ _ @ _).
    refine (ap (cat_comp f) (iso_sect (iso_is_iso (eta b))) @ _).
    exact (id_right f).
  Qed.

  Lemma fmor_unit_inv (b : C)
    : fmor F (iso_inv (iso_is_iso (eta b))) = iso_mor (eps (F b)).
  Proof.
    refine ((id_right _)^ @ _).
    refine (ap (cat_comp _) (adj_triangle_l (ae_adj E) b)^ @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (fmor_comp F _ _)^ @ _).
    refine (ap (fun w => cat_comp (fmor F w) _) (iso_retr (iso_is_iso (eta b))) @ _).
    refine (ap (fun w => cat_comp w _) (fmor_id F _) @ _).
    exact (id_left _).
  Qed.

  Lemma fmor_unit (a : C)
    : fmor F (iso_mor (eta a)) = iso_inv (iso_is_iso (eps (F a))).
  Proof.
    refine ((id_right _)^ @ _).
    refine (ap (cat_comp _) (iso_sect (iso_is_iso (eps (F a))))^ @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (adj_triangle_l (ae_adj E) a) @ _).
    exact (id_left _).
  Qed.

  Lemma fmor_ae_fmor_inv {a b : C} (g : hom (F a) (F b)) : fmor F (ae_fmor_inv g) = g.
  Proof.
    unfold ae_fmor_inv.
    rewrite !fmor_comp, fmor_unit_inv, fmor_unit.
    refine (assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (nt_natural (adj_counit (ae_adj E)) g) @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w g) (iso_retr (iso_is_iso (eps (F a)))) @ _).
    exact (id_left g).
  Qed.

  Theorem ae_fully_faithful : fully_faithful F.
  Proof.
    intros a b. exact (isequiv_adjointify _ ae_fmor_inv fmor_ae_fmor_inv ae_fmor_inv_fmor).
  Defined. (* data: the inverse on morphisms, as identity_fully_faithful *)

  (** * 3. The functor of an equivalence is essentially surjective *)

  Definition ae_split_essentially_surjective : split_essentially_surjective F
    := fun d => (G d; eps d).

  Corollary ae_essentially_surjective : essentially_surjective F.
  Proof. exact (split_essentially_surjective_merely F ae_split_essentially_surjective). Qed.

End FromEquivalence.

Example identity_ae_fmor_inv (C : PreCategory) (a b : C) (f : hom a b)
  : ae_fmor_inv (identity_adj_equivalence C) (fmor (functor_identity C) f) = f
  := ae_fmor_inv_fmor (identity_adj_equivalence C) f.
