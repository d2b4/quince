(** Sets form a Heyting category. For [u : A -> B] and a subobject [S]
    of [A], [∀_u S] is the subset of points [y] of [B] every point over
    which lies in [S] ([hset_forall]); a point over [y] in
    [u^*(∀_u S)] gives one of [S] (the counit), and a point of [T] whose
    pullback lies in [S] lies in [∀_u S] ([hset_sub_foralls]). With
    [hset_coherent] these make [hset_heyting]. On subsets cut out by
    propositions, [∀_u] is [{y | ∀x, u x = y → P x}]
    ([hset_forall_subset_le], [hset_subset_le_forall]), and the
    implication of [Logic/HeytingCategory] is
    [{y | P y → Q y}] ([hset_imp_le], [hset_le_imp]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Example 4.5.6 (i) (p. 268): sets form a logos,
    with [Π : Sub(I × J) -> Sub(I)] sending [X] to
    [{i | ∀j ∈ J. (i, j) ∈ X}]. Jacobs gives [Π] only along a
    projection; here [∀_u] is along any function, with [u x = y] in
    place of the pairing.

    Contents:
    1. Universal quantification of subsets
    2. On subsets cut out by propositions
    3. Examples

    Layer: Logic.
    Dependencies: Subobject, SubobjectImage, SubobjectPullback,
    RegularCategory, CoherentCategory, HSetCoherent, HeytingCategory;
    Categories Category, MonicEpi, Equalizer; Hierarchy Notations,
    Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations Orders.
From Quince.Categories Require Import Category MonicEpi Equalizer.
From Quince.Logic Require Import Subobject SubobjectImage SubobjectPullback RegularCategory
  CoherentCategory HSetCoherent HeytingCategory.

Local Open Scope hierarchy_scope.

(** * 1. Universal quantification of subsets *)

Section Sets.

  Context `{Funext}.

  Local Existing Instance ishprop_hfiber_monic.

  (** The points [y] of [B] every point over which is in [S]. *)
  Definition hset_forall {A B : HSet} (u : A -> B) (S : @Subobject hset_precategory A)
    : @Subobject hset_precategory B
    := hset_subobject (fun y => forall x : A, u x = y -> hfiber (sub_mor S : sub_dom S -> A) x).

  (** A pair [(x, w)] with [u x = w] has [x] in [S]. *)
  Definition hset_forall_counit {A B : HSet} (u : A -> B) (S : @Subobject hset_precategory A)
    : sub_pull hset_pullbacks (c' := A) u (hset_forall u S) ≤ S.
  Proof.
    pose (Z := pullback_hset u (sub_mor (hset_forall u S) : sub_dom (hset_forall u S) -> B)).
    exists (fun z : Z => ((snd z.1).2 (fst z.1) z.2).1).
    exact (path_forall _ _ (fun z : Z => ((snd z.1).2 (fst z.1) z.2).2)).
  Defined. (* data: the factorisation is computed with *)

  (** A point [t] of [T] has, over each [x] with [u x = t], the point
      of [S] that [u^*T ≤ S] gives to [(x, t)]. *)
  Definition hset_forall_univ {A B : HSet} (u : A -> B) {S : @Subobject hset_precategory A}
    {T : @Subobject hset_precategory B}
    (t : sub_pull hset_pullbacks (c' := A) u T ≤ S) : T ≤ hset_forall u S.
  Proof.
    simple refine (_; _).
    - exact (fun s => (sub_mor T s;
               fun x e => (t.1 (((x, s); e) : pullback_hset u (sub_mor T : sub_dom T -> B));
                           ap10 t.2 (((x, s); e) : pullback_hset u (sub_mor T : sub_dom T -> B))))).
    - reflexivity.
  Defined. (* data: the factorisation is computed with *)

  Definition hset_sub_foralls : SubForalls (C := hset_precategory) hset_pullbacks
    := Build_SubForalls hset_precategory hset_pullbacks
         (@hset_forall) (@hset_forall_counit) (@hset_forall_univ).

  (** Jacobs's Example 4.5.6 (i): sets form a logos. *)
  Definition hset_heyting : IsHeytingCategory hset_precategory
    := Build_IsHeytingCategory hset_coherent hset_sub_foralls.

(** * 2. On subsets cut out by propositions *)

  Lemma hset_forall_subset_le {A B : HSet} (u : A -> B) (P : A -> Type)
    `{forall x, IsHProp (P x)}
    : hset_forall u (hset_subobject P) ≤ hset_subobject (fun y => forall x, u x = y -> P x).
  Proof.
    exists (fun w : sub_dom (hset_forall u (hset_subobject P)) =>
              (w.1; fun x e => transport P (w.2 x e).2 (w.2 x e).1.2)
                     : {y : B & forall x, u x = y -> P x}).
    reflexivity.
  Qed.

  Lemma hset_subset_le_forall {A B : HSet} (u : A -> B) (P : A -> Type)
    `{forall x, IsHProp (P x)}
    : hset_subobject (fun y => forall x, u x = y -> P x) ≤ hset_forall u (hset_subobject P).
  Proof.
    exists (fun w : {y : B & forall x, u x = y -> P x} => (w.1; fun x e => ((x; w.2 x e); idpath))
                     : {y : B & forall x, u x = y
                                -> hfiber (pr1 : {x : A & P x} -> A) x}).
    reflexivity.
  Qed.

  (** [P ⊃ Q] is [{y | P y → Q y}]. *)
  Lemma hset_imp_le {B : HSet} (P Q : B -> Type)
    `{forall y, IsHProp (P y)} `{forall y, IsHProp (Q y)}
    : sub_imp hset_sub_foralls (hset_subobject P) (hset_subobject Q)
      ≤ hset_subobject (fun y => P y -> Q y).
  Proof.
    pose (S := hset_subobject P).
    pose (T := hset_subobject Q).
    simple refine (_; _).
    - intro w. exists w.1. intro p.
      pose (h := w.2 (w.1; p) idpath).
      exact (transport Q ((h.1).2^ @ ap pr1 h.2) (snd h.1.1).2).
    - reflexivity.
  Qed.

  Lemma hset_le_imp {B : HSet} (P Q : B -> Type)
    `{forall y, IsHProp (P y)} `{forall y, IsHProp (Q y)}
    : hset_subobject (fun y => P y -> Q y)
      ≤ sub_imp hset_sub_foralls (hset_subobject P) (hset_subobject Q).
  Proof.
    apply sub_imp_intro.
    simple refine (_; _).
    - intro z. exists (fst z.1).1.
      exact (transport Q z.2^ ((snd z.1).2 (transport P z.2 (fst z.1).2))).
    - reflexivity.
  Qed.

End Sets.

(** * 3. Examples *)

(** The structure [hset_heyting] chooses is [hset_forall]. *)
Example hset_heyting_forall `{Funext} {A B : HSet} (u : A -> B)
  (S : @Subobject hset_precategory A)
  : sub_forall (hey_foralls hset_heyting) u S = hset_forall u S := idpath.

(** [∀_u S]'s monic is the first projection. *)
Example hset_forall_point `{Funext} {A B : HSet} (u : A -> B) (P : A -> Type)
  `{forall x, IsHProp (P x)} (y : B)
  (f : forall x : A, u x = y -> hfiber (pr1 : {x : A & P x} -> A) x)
  : sub_mor (hset_forall u (hset_subobject P)) (y; f) = y := idpath.

(** The transpose of [u^*T ≤ S] keeps the point of [B]. *)
Example hset_forall_univ_point `{Funext} {A B : HSet} (u : A -> B)
  {S : @Subobject hset_precategory A} {T : @Subobject hset_precategory B}
  (t : sub_pull hset_pullbacks (c' := A) u T ≤ S) (s : sub_dom T)
  : ((hset_forall_univ u t).1 s).1 = sub_mor T s := idpath.
