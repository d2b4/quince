(** The Kleisli precategory of a relative monad [T] on [J : C -> D]: its
    objects are those of [C], a morphism from [a] to [b] is a morphism
    [J a -> T b] of [D], the identity is the unit and [k] then [l] is
    [k · l*]. The left functor [C -> Kl(T)] is the identity on objects
    and sends [f] to [J f · η]; the right functor [Kl(T) -> D] sends [a]
    to [T a] and [k] to [k*]. Their composite is the functor of [T]. As
    for monads, the precategory laws are the three relative monad laws.

    Translated from UniMath CategoryTheory.Monads.RelativeMonads
    (section Kleisli_precat, [Kleisli_precat], and the functors of
    [rKleisli_functors_are_relative_adjoints]); Benedikt Ahrens, Ralph
    Matthes; into the Coq-HoTT foundation, the objects wrapped in a
    record as in [Kleisli]. The construction is Altenkirch, Chapman and
    Uustalu, "Monads need not be endofunctors", LMCS 11 (2015), arXiv
    1412.7148v2, section 2.3 (page 8); the relative adjunction between
    the two functors is [RelativeKleisliAdjunction].

    Contents:
    1. The Kleisli precategory
    2. The Kleisli functors

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monads.RelativeMonads
    (Kleisli_precat; the functors of rKleisli_functors_are_relative_adjoints);
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1178 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor RelativeMonad.

Section RelKleisli.

  Context {C D : PreCategory} {J : Functor C D} (T : RelMonad J).

  (** * 1. The Kleisli precategory *)

  Record RKlOb := rkl { rkl_ob : C }.

  #[local] Instance hom_rkleisli : Hom RKlOb := fun a b => hom (J (rkl_ob a)) (T (rkl_ob b)).
  #[local] Instance catid_rkleisli : CatId RKlOb := fun a => r_eta T (rkl_ob a).
  #[local] Instance catcomp_rkleisli : CatComp RKlOb
    := fun a b c (k : hom (J (rkl_ob a)) (T (rkl_ob b))) (l : hom (J (rkl_ob b)) (T (rkl_ob c)))
       => cat_comp k (r_bind T l).

  #[local] Instance isprecategory_rkleisli : IsPreCategory RKlOb.
  Proof.
    snapply Build_IsPreCategory.
    - intros a b. unfold hom, hom_rkleisli. exact _.
    - intros [a] [b] k. exact (r_eta_bind T k).
    - intros [a] [b] k. change (hom (J a) (T b)) in k.
      change (cat_comp k (r_bind T (r_eta T b)) = k).
      exact (ap (cat_comp k) (r_bind_eta T b) @ id_right k).
    - intros [a] [b] [c] [d] k l m.
      change (hom (J a) (T b)) in k. change (hom (J b) (T c)) in l.
      change (hom (J c) (T d)) in m.
      change (cat_comp k (r_bind T (cat_comp l (r_bind T m)))
              = cat_comp (cat_comp k (r_bind T l)) (r_bind T m)).
      exact (ap (cat_comp k) (r_bind_bind T l m)^ @ assoc _ _ _).
  Qed.

  Definition rel_kleisli : PreCategory := Build_PreCategory RKlOb _ _ _ _.

  Example rel_kleisli_comp (a b c : C) (k : hom (J a) (T b)) (l : hom (J b) (T c))
    : @cat_comp rel_kleisli _ _ (rkl a) (rkl b) (rkl c) k l = cat_comp k (r_bind T l)
    := idpath.

  (** * 2. The Kleisli functors *)

  Definition rkl_mor {a b : C} (f : hom a b) : hom (J a) (T b) := cat_comp (fmor J f) (r_eta T b).

  Definition rel_kleisli_left : Functor C rel_kleisli.
  Proof.
    snapply (Build_Functor C rel_kleisli rkl (fun a b f => rkl_mor f)).
    - intro a. exact (ap (fun w => cat_comp w _) (fmor_id J a) @ id_left _).
    - intros a b c f g.
      change (cat_comp (fmor J (cat_comp f g)) (r_eta T c)
              = cat_comp (cat_comp (fmor J f) (r_eta T b))
                  (r_bind T (cat_comp (fmor J g) (r_eta T c)))).
      refine (_ @ (r_eta_bind_fmor T f _)^).
      exact (ap (fun w => cat_comp w _) (fmor_comp J f g) @ assoc' _ _ _).
  Defined. (* data: the Example below computes with it *)

  Definition rel_kleisli_right : Functor rel_kleisli D.
  Proof.
    snapply (Build_Functor rel_kleisli D (fun a => T (rkl_ob a)) (fun a b k => r_bind T k)).
    - intro a. exact (r_bind_eta T _).
    - intros a b c k l. exact (r_bind_bind T k l)^.
  Defined. (* data: the Example below computes with it *)

  (** The composite of the two is the functor of [T], by definition. *)
  Example rel_kleisli_left_right {a b : C} (f : hom a b)
    : fmor rel_kleisli_right (fmor rel_kleisli_left f) = fmor (relmonad_functor T) f
    := idpath.

End RelKleisli.
