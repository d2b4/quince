(** Preadditive categories. A precategory is preadditive for families
    of addition, zero and negation on its hom-sets when each hom-set is
    an abelian group under them and composition is additive in each
    variable: [f · (g + h) = f · g + f · h] and
    [(f + g) · h = f · h + g · h]. Then composing with zero gives zero
    and composing with a negative gives the negative, on either side.
    The opposite of a preadditive precategory is preadditive, and the
    one-object precategory is preadditive.

    Translated from UniMath CategoryTheory.PrecategoriesWithAbgrops
    ([categoryWithAbgrops], [to_abgr]) and CategoryTheory.PreAdditive
    ([isPreAdditive], [PreAdditive], [to_premor_linear'],
    [to_postmor_linear'], [to_premor_unel'], [to_postmor_unel'],
    [PreAdditive_invlcomp], [PreAdditive_invrcomp],
    [oppositePreAdditive]); the modules name no author; into the
    Coq-HoTT foundation, as a class over explicit families of hom-set
    operations whose groups are Hierarchy's [IsAbGroup].

    Contents:
    1. Preadditive precategories
    2. Composition with zero and with negatives
    3. The opposite; the one-object precategory

    Layer: Categories.
    Dependencies: Category; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category.

(** * 1. Preadditive precategories *)

Class IsPreadditive (C : PreCategory)
  (padd : forall a b : C, hom a b -> hom a b -> hom a b)
  (pzero : forall a b : C, hom a b)
  (pneg : forall a b : C, hom a b -> hom a b) := {
  preadditive_abgroup :: forall a b : C, IsAbGroup (padd a b) (pzero a b) (pneg a b) ;
  comp_add_l : forall (a b c : C) (f : hom a b) (g h : hom b c),
    cat_comp f (padd b c g h) = padd a c (cat_comp f g) (cat_comp f h) ;
  comp_add_r : forall (a b c : C) (f g : hom a b) (h : hom b c),
    cat_comp (padd a b f g) h = padd a c (cat_comp f h) (cat_comp g h) }.

Arguments comp_add_l {C padd pzero pneg _ a b c} f g h.
Arguments comp_add_r {C padd pzero pneg _ a b c} f g h.

Record Preadditive := {
  pa_cat :> PreCategory ;
  pa_add : forall a b : pa_cat, hom a b -> hom a b -> hom a b ;
  pa_zero : forall a b : pa_cat, hom a b ;
  pa_neg : forall a b : pa_cat, hom a b -> hom a b ;
  pa_is :: IsPreadditive pa_cat pa_add pa_zero pa_neg }.

(** * 2. Composition with zero and with negatives *)

Section Laws.

  Context {C : PreCategory} {padd : forall a b : C, hom a b -> hom a b -> hom a b}
    {pzero : forall a b : C, hom a b} {pneg : forall a b : C, hom a b -> hom a b}
    `{!IsPreadditive C padd pzero pneg}.

  Lemma comp_zero_l {a b c : C} (f : hom a b) : cat_comp f (pzero b c) = pzero a c.
  Proof.
    apply (group_cancel_l (cat_comp f (pzero b c))).
    refine ((comp_add_l f _ _)^ @ ap (cat_comp f) (monoid_unit_l _) @ (monoid_unit_r _)^).
  Qed.

  Lemma comp_zero_r {a b c : C} (f : hom b c) : cat_comp (pzero a b) f = pzero a c.
  Proof.
    apply (group_cancel_l (cat_comp (pzero a b) f)).
    refine ((comp_add_r _ _ f)^ @ ap (fun w => cat_comp w f) (monoid_unit_l _) @ (monoid_unit_r _)^).
  Qed.

  Lemma comp_neg_l {a b c : C} (f : hom a b) (g : hom b c)
    : cat_comp f (pneg b c g) = pneg a c (cat_comp f g).
  Proof.
    apply group_inv_unique.
    exact ((comp_add_l f _ _)^ @ ap (cat_comp f) (group_inv_r g) @ comp_zero_l f).
  Qed.

  Lemma comp_neg_r {a b c : C} (f : hom a b) (g : hom b c)
    : cat_comp (pneg a b f) g = pneg a c (cat_comp f g).
  Proof.
    apply group_inv_unique.
    exact ((comp_add_r _ _ g)^ @ ap (fun w => cat_comp w g) (group_inv_r f) @ comp_zero_r g).
  Qed.

  Lemma comp_neg_neg {a b c : C} (f : hom a b) (g : hom b c)
    : cat_comp (pneg a b f) (pneg b c g) = cat_comp f g.
  Proof. rewrite comp_neg_l, comp_neg_r. exact (group_inv_inv _). Qed.

End Laws.

(** * 3. The opposite; the one-object precategory *)

Global Instance ispreadditive_opposite {C : PreCategory}
  {padd : forall a b : C, hom a b -> hom a b -> hom a b}
  {pzero : forall a b : C, hom a b} {pneg : forall a b : C, hom a b -> hom a b}
  `{!IsPreadditive C padd pzero pneg}
  : IsPreadditive (opposite C) (fun a b => padd b a) (fun a b => pzero b a) (fun a b => pneg b a).
Proof.
  constructor.
  - intros a b. exact (@preadditive_abgroup C padd pzero pneg _ b a).
  - intros a b c f g h. exact (@comp_add_r C padd pzero pneg _ c b a g h f).
  - intros a b c f g h. exact (@comp_add_l C padd pzero pneg _ c b a h f g).
Defined. (* data: an instance whose fields are computed with *)

Definition opposite_preadditive (P : Preadditive) : Preadditive
  := {| pa_cat := opposite P ; pa_add := fun a b => pa_add P b a ;
        pa_zero := fun a b => pa_zero P b a ; pa_neg := fun a b => pa_neg P b a |}.

Example opposite_preadditive_add (P : Preadditive) (a b : P) (f g : hom a b)
  : @pa_add (opposite_preadditive P) b a f g = pa_add P a b f g := idpath.

Definition isabgroup_unit : IsAbGroup (fun _ _ : Unit => tt) tt (fun _ => tt).
Proof.
  repeat constructor; try exact _; intros; repeat match goal with x : Unit |- _ => destruct x end;
    reflexivity.
Defined. (* data: its value is computed with *)

Definition unit_preadditive : Preadditive.
Proof.
  refine {| pa_cat := unit_precategory ; pa_add := fun _ _ _ _ => tt ;
            pa_zero := fun _ _ => tt ; pa_neg := fun _ _ _ => tt |}.
  constructor.
  - intros a b. exact isabgroup_unit.
  - intros. reflexivity.
  - intros. reflexivity.
Defined. (* data: its value is computed with *)

Example unit_preadditive_zero : pa_zero unit_preadditive tt tt = tt := idpath.
