(** A fully faithful functor keeps a terminal object's and a binary
    product's universal property against every object in its image:
    the hom-sets out of [F c] are those out of [c], and the conditions
    on a mediating arrow are carried across by [fmor_comp] and
    [fmor_ff_inv]: [u ; p = h] in [C] is [F u ; F p = F h] in [D]
    ([ff_comp_equiv']). With every object of the target merely an image,
    as for the syntactic categories of Logic/RegularClassLimits.v, this
    is the whole universal property.

    Original: no source for the proofs; written for
    Logic/RegularClassLimits.v.

    Contents:
    1. The terminal object
    2. Binary products
    3. Examples

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor FullyFaithful Terminal BinProduct.

Section FFLimits.

  Context {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F).

  (** [u ; p = h] in [C] is [F u ; F p = F h] in [D]. *)
  Definition ff_comp_equiv' {c p a : C} (u : hom c p) (p1 : hom p a) (h : hom c a)
    : (cat_comp u p1 = h) <~> (cat_comp (fmor F u) (fmor F p1) = fmor F h)
    := equiv_concat_l (fmor_comp F u p1)^ (fmor F h) oE equiv_ap (fmor_equiv F FF c a) _ _.

  (** * 1. The terminal object *)

  Definition ff_terminal_at {t : C} (Ht : IsTerminal t) (c : C) : Contr (hom (F c) (F t))
    := @contr_equiv' _ _ (fmor_equiv F FF c t) (Ht c).

  (** * 2. Binary products *)

  (** [h ; p₁ = ff_inv f] in [C] is [F h ; F p₁ = f] in [D]. *)
  Definition ff_comp_equiv {c p a : C} (h : hom c p) (p1 : hom p a) (f : hom (F c) (F a))
    : (cat_comp h p1 = ff_inv FF f) <~> (cat_comp (fmor F h) (fmor F p1) = f)
    := equiv_concat_r (fmor_ff_inv FF f) _ oE ff_comp_equiv' h p1 (ff_inv FF f).

  Definition ff_isbinproduct_at {a b p : C} {p1 : hom p a} {p2 : hom p b}
    (Hp : IsBinProduct p1 p2) (c : C) (f : hom (F c) (F a)) (g : hom (F c) (F b))
    : Contr {h : hom (F c) (F p) & prod (cat_comp h (fmor F p1) = f) (cat_comp h (fmor F p2) = g)}
    := @contr_equiv' _ _
         (equiv_functor_sigma' (fmor_equiv F FF c p)
            (fun h => equiv_functor_prod' (ff_comp_equiv h p1 f) (ff_comp_equiv h p2 g)))
         (Hp c (ff_inv FF f) (ff_inv FF g)).

End FFLimits.

(** * 3. Examples *)

(** The centre of contraction is the image of the terminal arrow. *)
Example ff_terminal_at_center {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  {t : C} (Ht : IsTerminal t) (c : C)
  : @center _ (ff_terminal_at F FF Ht c) = fmor F (@center _ (Ht c))
  := idpath.

Example ff_comp_equiv_apply {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  {c p a : C} (h : hom c p) (p1 : hom p a) (f : hom (F c) (F a)) (e : cat_comp h p1 = ff_inv FF f)
  : ff_comp_equiv F FF h p1 f e = (fmor_comp F h p1)^ @ ap (fmor F) e @ fmor_ff_inv FF f
  := idpath.

Example ff_comp_equiv'_apply {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  {c p a : C} (u : hom c p) (p1 : hom p a) (h : hom c a) (e : cat_comp u p1 = h)
  : ff_comp_equiv' F FF u p1 h e = (fmor_comp F u p1)^ @ ap (fmor F) e
  := idpath.

(** The mediating arrow is the image of the one in [C]. *)
Example ff_isbinproduct_at_center {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  {a b p : C} {p1 : hom p a} {p2 : hom p b} (Hp : IsBinProduct p1 p2) (c : C)
  (f : hom (F c) (F a)) (g : hom (F c) (F b))
  : (@center _ (ff_isbinproduct_at F FF Hp c f g)).1
    = fmor F (@center _ (Hp c (ff_inv FF f) (ff_inv FF g))).1
  := idpath.
