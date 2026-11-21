(** Presheaves. Under Funext, the presheaves on [C], functors from the
    opposite of [C] to sets, form a precategory. The constant presheaf
    at a set sends every morphism to the identity; at the unit set it is
    terminal. The pointwise cartesian product of two presheaves, with
    the pointwise projections, is their binary product. A natural
    transformation between set-valued functors whose components are
    equivalences is an isomorphism of the functor precategory.

    Translated from UniMath CategoryTheory.Presheaf ([PreShv],
    [constant_PreShv], [Terminal_PreShv], [BinProducts_PreShv]; Anders
    Mörtberg) and CategoryTheory.FunctorCategory
    ([nat_trafo_z_iso_if_pointwise_z_iso]; Benedikt Ahrens, Chris
    Kapulkin, Mike Shulman) into the Coq-HoTT foundation; reproved
    directly rather than from pointwise limits. Upstream's last lemma
    holds for functors into any precategory; here the target is sets,
    and the pointwise isomorphisms are equivalences.

    Contents:
    1. The precategory of presheaves and constant presheaves
    2. Binary products of presheaves
    3. Pointwise equivalences are isomorphisms

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Presheaf, with
    UniMath.CategoryTheory.FunctorCategory; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1055 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso Functor NaturalTransformation FunctorCategory
  Terminal BinProduct.

Section Presheaves.

  Context `{Funext} (C : PreCategory).

  (** * 1. The precategory of presheaves and constant presheaves *)

  Definition presheaf_precategory : PreCategory
    := functor_precategory (opposite C) hset_precategory.

  Example presheaf_precategory_hom (F G : presheaf_precategory)
    : hom F G = NatTrans F G := idpath.

  Definition constant_presheaf (A : HSet) : Functor (opposite C) hset_precategory
    := Build_Functor (opposite C) hset_precategory (fun _ => A) (fun _ _ _ => idmap)
         (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Example constant_presheaf_fmor (A : HSet) (x y : C) (f : hom y x) (u : A)
    : @fmor _ _ (constant_presheaf A) x y f u = u := idpath.

  Definition terminal_presheaf : presheaf_precategory := constant_presheaf unit_hset.

  Lemma isterminal_presheaf : IsTerminal terminal_presheaf.
  Proof.
    intro F.
    snrefine (Build_Contr _ (Build_NatTrans _ _ F (constant_presheaf unit_hset)
                              (fun _ _ => tt) (fun _ _ _ => idpath)) _).
    intro s. apply path_nattrans. intro x. apply path_forall. intro u.
    destruct (s x u). reflexivity.
  Qed.

  (** * 2. Binary products of presheaves *)

  Definition prod_presheaf (F G : Functor (opposite C) hset_precategory)
    : Functor (opposite C) hset_precategory.
  Proof.
    snapply (Build_Functor (opposite C) hset_precategory (fun x => prod_hset (F x) (G x))
               (fun x y f p => (@fmor _ _ F x y f (fst p), @fmor _ _ G x y f (snd p)))).
    - intro x. apply path_forall. intros [u v].
      exact (path_prod' (ap10 (fmor_id F x) u) (ap10 (fmor_id G x) v)).
    - intros x y z f g. apply path_forall. intros [u v].
      exact (path_prod' (ap10 (fmor_comp F f g) u) (ap10 (fmor_comp G f g) v)).
  Defined. (* data: its value is computed with *)

  Example prod_presheaf_ob (F G : Functor (opposite C) hset_precategory) (x : C)
    : prod_presheaf F G x = prod_hset (F x) (G x) := idpath.

  Definition presheaf_pr1 (F G : Functor (opposite C) hset_precategory)
    : NatTrans (prod_presheaf F G) F
    := Build_NatTrans _ _ (prod_presheaf F G) F (fun x => fst) (fun _ _ _ => idpath).

  Definition presheaf_pr2 (F G : Functor (opposite C) hset_precategory)
    : NatTrans (prod_presheaf F G) G
    := Build_NatTrans _ _ (prod_presheaf F G) G (fun x => snd) (fun _ _ _ => idpath).

  Definition presheaf_pair {F G K : Functor (opposite C) hset_precategory}
    (s : NatTrans K F) (t : NatTrans K G) : NatTrans K (prod_presheaf F G).
  Proof.
    snapply (Build_NatTrans _ _ K (prod_presheaf F G) (fun x k => (s x k, t x k))).
    intros x y f. apply path_forall. intro k.
    exact (path_prod' (ap10 (nt_natural s f) k) (ap10 (nt_natural t f) k)).
  Defined. (* data: its value is computed with *)

  Example presheaf_pair_component {F G K : Functor (opposite C) hset_precategory}
    (s : NatTrans K F) (t : NatTrans K G) (x : C) (k : K x)
    : presheaf_pair s t x k = (s x k, t x k) := idpath.

  Lemma isbinproduct_presheaf (F G : presheaf_precategory)
    : IsBinProduct (C := presheaf_precategory) (p := prod_presheaf F G)
        (presheaf_pr1 F G) (presheaf_pr2 F G).
  Proof.
    intros K s t.
    snrefine (Build_Contr _ (presheaf_pair s t; (_, _)) _).
    - apply path_nattrans. intro x. reflexivity.
    - apply path_nattrans. intro x. reflexivity.
    - intros [h [e1 e2]]. apply path_sigma_hprop. cbn.
      apply path_nattrans. intro x. apply path_forall. intro k.
      exact (path_prod (s x k, t x k) (h x k)
               (ap10 (ap (fun n : NatTrans K F => nt_component n x) e1) k)^
               (ap10 (ap (fun n : NatTrans K G => nt_component n x) e2) k)^).
  Qed.

  Definition binproduct_presheaf (F G : presheaf_precategory) : BinProduct F G
    := Build_BinProduct presheaf_precategory F G (prod_presheaf F G)
         (presheaf_pr1 F G) (presheaf_pr2 F G) (isbinproduct_presheaf F G).

End Presheaves.

(** * 3. Pointwise equivalences are isomorphisms *)

Definition iso_functor_hset_pointwise `{Funext} {D : PreCategory}
  {F G : Functor D hset_precategory} (s : NatTrans F G) (e : forall x, IsEquiv (s x))
  : Iso (C := functor_precategory D hset_precategory) F G.
Proof.
  snrefine (Build_Iso (functor_precategory D hset_precategory) F G s
              (Build_IsIso (functor_precategory D hset_precategory) F G s
                 (Build_NatTrans _ _ G F (fun x => @equiv_inv _ _ (s x) (e x)) _) _ _)).
  - intros x y f. apply path_forall. intro g. cbn.
    refine (ap (s y)^-1 (ap (fmor G f) (eisretr (s x) g)^ @ (ap10 (nt_natural s f) _)^) @ _).
    exact (eissect (s y) _).
  - apply path_nattrans. intro x. apply path_forall. intro u. exact (eissect (s x) u).
  - apply path_nattrans. intro x. apply path_forall. intro u. exact (eisretr (s x) u).
Defined. (* data: its value is computed with *)

Example iso_functor_hset_pointwise_mor `{Funext} {D : PreCategory}
  {F G : Functor D hset_precategory} (s : NatTrans F G) (e : forall x, IsEquiv (s x))
  : iso_mor (iso_functor_hset_pointwise s e) = s := idpath.
