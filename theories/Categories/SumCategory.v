(** The sum of two precategories: the objects of either, the morphisms
    of [C] between objects of [C] and of [D] between objects of [D],
    and none between an object of one and an object of the other. The
    injections are functors, two functors into a common precategory
    pair into one out of the sum, and two natural transformations pair
    likewise. Swapping the summands is an isomorphism of precategories,
    whose inverse on objects is the swap back.

    Re-proved from Coq-HoTT Categories.Category.Sum ([sum_morphism],
    [sum_identity], [sum_compose], [sum]), Categories.Functor.Sum
    ([inl], [inr], [sum], [swap], [swap_involutive]) and
    Categories.NaturalTransformation.Sum ([sum]); Jason Gross.
    Composition is in diagrammatic order. That swapping is involutive
    is stated on objects, by a path for each object, on the morphisms
    of [C], by conversion, and as an isomorphism of precategories
    ([CategoryIso.Catiso]); Coq-HoTT's [swap_involutive], a path of
    functors, is not stated.

    Contents:
    1. The sum precategory
    2. The injections and the pairing of functors
    3. The pairing of natural transformations
    4. Swapping the summands

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Category.Sum, Functor.Sum,
    NaturalTransformation.Sum; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 189 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation
  CategoryIso.

(** * 1. The sum precategory *)

Section Sum.

  Context (C D : PreCategory).

  Local Definition SumOb : Type := C + D.

  #[local] Instance hom_sum : Hom SumOb
    := fun s d => match s, d with
                  | inl a, inl b => hom a b
                  | inr a, inr b => hom a b
                  | _, _ => Empty
                  end.

  #[local] Instance catid_sum : CatId SumOb
    := fun s => match s with
                | inl a => @cat_id C _ _ a
                | inr a => @cat_id D _ _ a
                end.

  #[local] Instance catcomp_sum : CatComp SumOb.
  Proof.
    intros s d e f g.
    destruct s as [a | a], d as [b | b], e as [c | c]; cbn in *;
      solve [ exact (cat_comp f g) | destruct f | destruct g ].
  Defined. (* data: composition in the sum computes through it *)

  #[local] Instance isprecategory_sum : IsPreCategory SumOb.
  Proof.
    snapply Build_IsPreCategory.
    - intros [a | a] [b | b]; cbn; exact _.
    - intros [a | a] [b | b] f; cbn in *; solve [ exact (id_left f) | destruct f ].
    - intros [a | a] [b | b] f; cbn in *; solve [ exact (id_right f) | destruct f ].
    - intros [a | a] [b | b] [c | c] [d | d] f g h; cbn in *;
        solve [ exact (assoc f g h) | destruct f | destruct g | destruct h ].
  Qed.

  Definition sum_precategory : PreCategory := Build_PreCategory SumOb _ _ _ _.

  Example sum_precategory_comp_inl (a b c : C) (f : hom a b) (g : hom b c)
    : @cat_comp sum_precategory _ _ (inl a) (inl b) (inl c) f g = cat_comp f g := idpath.

  Example sum_precategory_hom_inl_inr (a : C) (b : D)
    : @hom sum_precategory _ (inl a) (inr b) = Empty := idpath.

End Sum.

(** * 2. The injections and the pairing of functors *)

Definition sum_inl (C D : PreCategory) : Functor C (sum_precategory C D).
Proof.
  snapply (Build_Functor C (sum_precategory C D) inl (fun a b f => f)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

Definition sum_inr (C D : PreCategory) : Functor D (sum_precategory C D).
Proof.
  snapply (Build_Functor D (sum_precategory C D) inr (fun a b f => f)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

Example sum_inr_fobj (C D : PreCategory) (b : D) : sum_inr C D b = inr b := idpath.

Section Pair.

  Context {C C' D : PreCategory} (F : Functor C D) (F' : Functor C' D).

  Local Definition pair_fobj (s : sum_precategory C C') : D
    := match s with inl a => F a | inr a => F' a end.

  Local Definition pair_fmor (s d : sum_precategory C C') (f : hom s d)
    : hom (pair_fobj s) (pair_fobj d).
  Proof.
    destruct s as [a | a], d as [b | b]; cbn in *;
      solve [ exact (fmor F f) | exact (fmor F' f) | destruct f ].
  Defined. (* data: the pairing computes through it *)

  (** The functor out of the sum that is [F] on [C] and [F'] on [C']. *)
  Definition sum_functor : Functor (sum_precategory C C') D.
  Proof.
    snapply (Build_Functor (sum_precategory C C') D pair_fobj pair_fmor).
    - intros [a | a]; cbn; apply fmor_id.
    - intros [a | a] [b | b] [c | c] f g; cbn in *;
        solve [ apply fmor_comp | destruct f | destruct g ].
  Defined. (* data: its value is computed with *)

  Example sum_functor_inl_fmor (a b : C) (f : hom a b)
    : fmor sum_functor (fmor (sum_inl C C') f) = fmor F f := idpath.

  Example sum_functor_inr_fobj (a : C') : sum_functor (sum_inr C C' a) = F' a := idpath.

End Pair.

(** * 3. The pairing of natural transformations *)

Definition sum_nattrans {C C' D : PreCategory} {F G : Functor C D} {F' G' : Functor C' D}
  (T : NatTrans F G) (T' : NatTrans F' G')
  : NatTrans (sum_functor F F') (sum_functor G G').
Proof.
  snapply Build_NatTrans.
  - intros [a | a]; cbn. + exact (T a). + exact (T' a).
  - intros [a | a] [b | b] f; cbn in *;
      solve [ exact (nt_natural T f) | exact (nt_natural T' f) | destruct f ].
Defined. (* data: its value is computed with *)

Example sum_nattrans_inl {C C' D : PreCategory} {F G : Functor C D} {F' G' : Functor C' D}
  (T : NatTrans F G) (T' : NatTrans F' G') (a : C)
  : sum_nattrans T T' (inl a) = T a := idpath.

(** * 4. Swapping the summands *)

Definition sum_swap (C D : PreCategory) : Functor (sum_precategory C D) (sum_precategory D C)
  := sum_functor (sum_inr D C) (sum_inl D C).

Example sum_swap_fobj (C D : PreCategory) (a : C) : sum_swap C D (inl a) = inr a := idpath.

(** Swapping twice is the identity, on objects up to a path and on
    the morphisms of [C] by conversion. *)
Lemma sum_swap_swap_fobj (C D : PreCategory) (s : sum_precategory C D)
  : sum_swap D C (sum_swap C D s) = s.
Proof. destruct s; reflexivity. Qed.

Lemma sum_swap_swap_fmor (C D : PreCategory) (a b : C) (f : hom a b)
  : fmor (sum_swap D C) (fmor (sum_swap C D) (a := inl a) (b := inl b) f) = f.
Proof. reflexivity. Qed.

(** Swapping is an isomorphism of precategories. *)
Definition sum_swap_catiso (C D : PreCategory)
  : Catiso (sum_precategory C D) (sum_precategory D C).
Proof.
  snapply (Build_Catiso _ _ (sum_swap C D)).
  - intros [a | a] [b | b]; cbn; exact _.
  - snapply isequiv_adjointify.
    + exact (sum_swap D C).
    + intro s. exact (sum_swap_swap_fobj D C s).
    + intro s. exact (sum_swap_swap_fobj C D s).
Defined. (* data: its value is computed with *)

Example sum_swap_catiso_fobj (C D : PreCategory) (b : D)
  : sum_swap_catiso C D (inr b) = inl b := idpath.
