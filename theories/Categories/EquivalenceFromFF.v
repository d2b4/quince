(** A fully faithful, essentially surjective functor out of a univalent
    category is an adjoint equivalence. For [F] fully faithful out of a
    univalent [C], two preimages [(a, f)] and [(a', f')] of [b] up to
    isomorphism are equal: [f · f'⁻¹] reflects to an isomorphism
    [a ≅ a'], hence a path, along which [f] transports to [f']. So the
    preimages form a proposition and essential surjectivity splits.
    From a splitting [b ↦ (G b, ε_b : F (G b) ≅ b)], [G] is a functor
    with [G g] the preimage of [ε_b · g · ε_b'⁻¹], [ε] is natural, the
    unit [η_a] is the preimage of [ε_(F a)⁻¹], and the triangle
    identities hold; [η] and [ε] are isomorphisms.

    Translated from UniMath CategoryTheory.Equivalences.Core
    ([isaprop_sigma_z_iso], [isaprop_split_essentially_surjective],
    [ff_essentially_surjective_to_split], [rad_ob], [rad_eps],
    [rad_mor], [rad_eta], [rad_is_functor], [rad_eps_is_nat_trans],
    [rad_eta_is_nat_trans], [rad_form_adjunction],
    [rad_equivalence_of_cats'], [rad_equivalence_of_cats]; Benedikt
    Ahrens, Chris Kapulkin, Mike Shulman) into the Coq-HoTT foundation;
    reproved onto the records of Functor, NatTrans, Adjunction and
    AdjEquivalence. The file states the pointwise
    [isaprop_sigma_z_iso] only; the product over [b],
    [isaprop_split_essentially_surjective], is used through it and not
    stated.

    Contents:
    1. Preimages up to isomorphism form a proposition
    2. The inverse functor of a splitting
    3. Unit, counit and the adjoint equivalence

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Equivalences.Core;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 832 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso Univalent
  Adjunction FullyFaithful Equivalence.

(** * 1. Preimages up to isomorphism form a proposition *)

Lemma transport_iso_fobj {C D : PreCategory} (F : Functor C D) {a a' : C} (b : D)
  (p : a = a') (s : Iso (F a) b)
  : iso_mor (transport (fun x => Iso (F x) b) p s)
    = cat_comp (fmor F (iso_inv (iso_is_iso (idtoiso p)))) s.
Proof.
  destruct p. cbn.
  exact ((ap (fun w => cat_comp w (iso_mor s)) (fmor_id F a) @ id_left (iso_mor s))^).
Qed.

Section Preimages.

  Context {C D : PreCategory} (U : IsUnivalent C) {F : Functor C D} (FF : fully_faithful F).

  Global Instance ishprop_preimage (b : D) : IsHProp {a : C & Iso (F a) b}.
  Proof.
    apply hprop_allpath. intros [a f] [a' f'].
    set (g := ff_reflect_iso FF (iso_comp f (iso_inverse f'))).
    refine (path_sigma (fun x => Iso (F x) b) (a; f) (a'; f') (isotoid U g) _).
    apply path_iso. rewrite transport_iso_fobj, (idtoiso_isotoid U g). cbn.
    rewrite (fmor_ff_inv FF).
    refine (assoc' _ _ _ @ _). refine (ap (cat_comp _) (iso_retr (iso_is_iso f)) @ _).
    exact (id_right _).
  Qed.

  Definition ff_split_essentially_surjective (HE : essentially_surjective F)
    : split_essentially_surjective F
    := fun b => Trunc_rec idmap (HE b).

End Preimages.

Section FromSplitting.

  Context {C D : PreCategory} {F : Functor C D} (FF : fully_faithful F)
    (HS : split_essentially_surjective F).

  (** * 2. The inverse functor of a splitting *)

  Definition rad_ob (b : D) : C := (HS b).1.

  Definition rad_eps (b : D) : Iso (F (rad_ob b)) b := (HS b).2.

  Let inv {a b : D} (s : Iso a b) : hom b a := iso_inv (iso_is_iso s).

  Definition rad_mor {b b' : D} (g : hom b b') : hom (rad_ob b) (rad_ob b')
    := ff_inv FF (cat_comp (cat_comp (iso_mor (rad_eps b)) g) (inv (rad_eps b'))).

  Lemma cancel_inv_l {x y z : D} (s : Iso x y) (h : hom y z)
    : cat_comp (inv s) (cat_comp (iso_mor s) h) = h.
  Proof. exact (assoc _ _ _ @ ap (fun w => cat_comp w h) (iso_retr (iso_is_iso s)) @ id_left h). Qed.

  Lemma cancel_inv_r {x y z : D} (s : Iso x y) (h : hom z x)
    : cat_comp (cat_comp h (iso_mor s)) (inv s) = h.
  Proof. exact (assoc' _ _ _ @ ap (cat_comp h) (iso_sect (iso_is_iso s)) @ id_right h). Qed.

  Definition rad : Functor D C.
  Proof.
    snapply (Build_Functor D C rad_ob (fun b b' g => rad_mor g)).
    - intro b. unfold rad_mor.
      rewrite id_right. refine (ap (ff_inv FF) (iso_sect (iso_is_iso (rad_eps b))) @ _).
      exact (ff_inv_id FF _).
    - intros b b' b'' g h. unfold rad_mor. rewrite <- ff_inv_comp. apply ap.
      rewrite !assoc'. rewrite (cancel_inv_l (rad_eps b')). reflexivity.
  Defined. (* data: its value is computed with *)

  Example rad_fobj (b : D) : rad b = (HS b).1 := idpath.

  (** * 3. Unit, counit and the adjoint equivalence *)

  Definition rad_counit : NatTrans (functor_compose rad F) (functor_identity D).
  Proof.
    snapply (Build_NatTrans D D (functor_compose rad F) (functor_identity D)
               (fun b => iso_mor (rad_eps b))).
    intros b b' g. cbn. unfold rad_mor. rewrite (fmor_ff_inv FF).
    exact (assoc' _ _ _ @ ap (cat_comp _) (iso_retr (iso_is_iso (rad_eps b'))) @ id_right _).
  Defined. (* data: its value is computed with *)

  Definition rad_unit : NatTrans (functor_identity C) (functor_compose F rad).
  Proof.
    snapply (Build_NatTrans C C (functor_identity C) (functor_compose F rad)
               (fun a => ff_inv FF (inv (rad_eps (F a))))).
    intros a a' f. cbn.
    refine (@equiv_inj _ _ (@fmor C D F a (rad_ob (F a'))) (FF _ _) _ _ _).
    rewrite !fmor_comp. unfold rad_mor. rewrite !(fmor_ff_inv FF).
    rewrite (assoc' (iso_mor (rad_eps (F a)))), (cancel_inv_l (rad_eps (F a))). reflexivity.
  Defined. (* data: its value is computed with *)

  Definition rad_adjunction : Adjunction F rad.
  Proof.
    snapply (Build_Adjunction C D F rad rad_unit rad_counit).
    - intro c. cbn. rewrite (fmor_ff_inv FF). exact (iso_retr (iso_is_iso (rad_eps (F c)))).
    - intro d. cbn. unfold rad_mor. rewrite <- ff_inv_comp, (cancel_inv_r (rad_eps d)).
      refine (ap (ff_inv FF) (iso_retr (iso_is_iso (rad_eps (F (rad_ob d))))) @ _).
      exact (ff_inv_id FF _).
  Defined. (* data: its value is computed with *)

  Theorem rad_adj_equivalence : AdjEquivalence F.
  Proof.
    snapply (Build_AdjEquivalence C D F rad rad_adjunction).
    - intro c. exact (iso_is_iso (ff_reflect_iso FF (iso_inverse (rad_eps (F c))))).
    - intro d. exact (iso_is_iso (rad_eps d)).
  Defined. (* data: the adjoint equivalence, whose inverse catiso_id_adj_equivalence_ob (CategoryIso) reduces *)

End FromSplitting.

Corollary ff_essentially_surjective_adj_equivalence {C D : PreCategory} (U : IsUnivalent C)
  {F : Functor C D} (FF : fully_faithful F) (HE : essentially_surjective F)
  : AdjEquivalence F.
Proof. exact (rad_adj_equivalence FF (ff_split_essentially_surjective U FF HE)). Defined. (* data: an adjoint equivalence, as rad_adj_equivalence *)

Example rad_identity_ob (C : PreCategory) (b : C)
  : rad_ob (identity_split_essentially_surjective C) b = b := idpath.
