(** Images: the least subobject through which a morphism factors. A
    morphism [u : a -> c] factors through a subobject [S] of [c] when
    [u = k · m_S]; the factorisation is unique, [S]'s morphism being
    monic. An image of [u] is a subobject through which [u] factors and
    which lies below every other such ([ImageOf]); [M ≤ S] then holds
    exactly when [u] factors through [S] ([image_le_iff]), so two images
    of [u] are equivalent ([image_unique]). [S ≤ T] is by definition
    the factorisation of [S]'s morphism through [T], so a subobject is
    the image of its own monic ([image_monic]). In sets the image of
    [u] is the subset of [c] whose points merely have a preimage
    ([hset_images]); propositional truncation is what makes it a
    subobject.
    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.4.2 (i) (p. 257): "every morphism
    u: I → J factors as ... where m(u) is the least mono through which
    u factors"; and Example 4.4.3 (p. 258): in sets the image is
    [{j ∈ J | ∃i ∈ I. u(i) = j}].

    Contents:
    1. Factoring through a subobject
    2. Images
    3. Sets

    Layer: Logic.
    Dependencies: Subobject, SubobjectPullback; Categories Category,
    MonicEpi; Hierarchy Operations, Notations, Orders; HoTT Basics,
    Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category MonicEpi.
From Quince.Logic Require Import Subobject SubobjectPullback.
Local Open Scope hierarchy_scope.

(** * 1. Factoring through a subobject *)

Section Factor.

  Context {C : PreCategory} {a c : C}.

  Definition FactorsThrough (u : hom a c) (S : Subobject c) : Type
    := {k : hom a (sub_dom S) & cat_comp k (sub_mor S) = u}.

  Global Instance ishprop_factorsthrough (u : hom a c) (S : Subobject c)
    : IsHProp (FactorsThrough u S).
  Proof.
    apply hprop_allpath. intros [k p] [l q].
    srapply path_sigma_hprop. exact (sub_monic S _ k l (p @ q^)).
  Qed.

  Definition factors_le {u : hom a c} {S T : Subobject c}
    : FactorsThrough u S -> S ≤ T -> FactorsThrough u T
    := fun f st => (cat_comp f.1 st.1; assoc' _ _ _ @ ap (cat_comp f.1) st.2 @ f.2).

  Definition factors_top (u : hom a c) : FactorsThrough u (sub_top c) := (u; id_right u).

End Factor.

Definition factors_precomp {C : PreCategory} {z a c : C} (k : hom z a) {u : hom a c}
  {S : Subobject c} : FactorsThrough u S -> FactorsThrough (cat_comp k u) S
  := fun f => (cat_comp k f.1; assoc' _ _ _ @ ap (cat_comp k) f.2).

Example factors_le_mor {C : PreCategory} {a c : C} {u : hom a c} {S T : Subobject c}
  (f : FactorsThrough u S) (st : S ≤ T) : (factors_le f st).1 = cat_comp f.1 st.1 := idpath.

Example factors_precomp_mor {C : PreCategory} {z a c : C} (k : hom z a) {u : hom a c}
  {S : Subobject c} (f : FactorsThrough u S) : (factors_precomp k f).1 = cat_comp k f.1 := idpath.

Example factors_top_mor {C : PreCategory} {a c : C} (u : hom a c)
  : (factors_top u).1 = u := idpath.

(** [S ≤ T] is the factorisation of [S]'s morphism through [T]. *)
Example sub_le_factors {C : PreCategory} {c : C} (S T : Subobject c)
  : (S ≤ T) = FactorsThrough (sub_mor S) T := idpath.

(** * 2. Images *)

Record ImageOf {C : PreCategory} {a c : C} (u : hom a c) := {
  im_sub : Subobject c ;
  im_factor : FactorsThrough u im_sub ;
  im_least : forall S : Subobject c, FactorsThrough u S -> im_sub ≤ S }.

Arguments Build_ImageOf {C a c u} im_sub im_factor im_least.
Arguments im_sub {C a c u} _.
Arguments im_factor {C a c u} _.
Arguments im_least {C a c u} _ S _.

(** A choice of an image of every morphism. *)
Definition Images (C : PreCategory) : Type := forall (a c : C) (u : hom a c), ImageOf u.

Section ImageLaws.

  Context {C : PreCategory} {a c : C} {u : hom a c}.

  Lemma image_le_iff (M : ImageOf u) (S : Subobject c)
    : im_sub M ≤ S <-> FactorsThrough u S.
  Proof.
    split.
    - exact (factors_le (im_factor M)).
    - exact (im_least M S).
  Qed.

  Lemma image_unique (M N : ImageOf u) : (im_sub M ≤ im_sub N) * (im_sub N ≤ im_sub M).
  Proof. exact (im_least M _ (im_factor N), im_least N _ (im_factor M)). Qed.

End ImageLaws.

(** A subobject is the image of its monic. *)
Definition image_monic {C : PreCategory} {c : C} (S : Subobject c) : ImageOf (sub_mor S)
  := Build_ImageOf S (sub_le_refl S) (fun T f => f).

Example image_monic_sub {C : PreCategory} {c : C} (S : Subobject c)
  : im_sub (image_monic S) = S := idpath.

(** * 3. Sets *)

Section Sets.

  Context `{Funext}.

  (** The points of [B] merely in the range of [u]. *)
  Definition hset_image {A B : HSet} (u : A -> B) : @Subobject hset_precategory B
    := hset_subobject (fun y => merely (hfiber u y)).

  (** A fibre of a monic of sets has at most one point. *)
  Local Instance ishprop_hfiber_monic {B : HSet} (S : @Subobject hset_precategory B) (y : B)
    : IsHProp (hfiber (sub_mor S : sub_dom S -> B) y).
  Proof.
    apply hprop_allpath. intros [s p] [t q].
    srapply path_sigma_hprop. exact (fst (ismonic_hset _) (sub_monic S) s t (p @ q^)).
  Qed.

  Definition hset_images : Images hset_precategory.
  Proof.
    intros A B u. snrefine (Build_ImageOf (hset_image u) _ _).
    - exact ((fun x => (u x; tr (x; idpath))) : A -> {y : B & merely (hfiber u y)}; idpath).
    - intros S [k p].
      pose (g := fun w : {y : B & merely (hfiber u y)} =>
                   Trunc_rec (fun xq : hfiber u w.1 =>
                                (k xq.1; ap10 p xq.1 @ xq.2) : hfiber (sub_mor S : sub_dom S -> B) w.1)
                     w.2).
      exact ((fun w => (g w).1) : {y : B & merely (hfiber u y)} -> sub_dom S;
             path_forall _ _ (fun w => (g w).2)).
  Defined. (* data: the factorisations are computed with *)

End Sets.

Example hset_image_point `{Funext} {A B : HSet} (u : A -> B) (x : A)
  : (im_factor (hset_images A B u)).1 x = (u x; tr (x; idpath)) := idpath.
