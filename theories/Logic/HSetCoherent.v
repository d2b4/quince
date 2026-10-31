(** Sets form a coherent category. The join of subobjects [S] and [T]
    of a set [B] is the subset of points merely in the range of one of
    them ([hset_join]), the image of their cotuple [S + T -> B]; it is a
    least upper bound because a fibre of a monic of sets is a
    proposition, and pullback preserves it because a point over
    [h x] in [S] or [T] gives one in [h^* S] or [h^* T]
    ([hset_sub_joins]). On subsets cut out by propositions [P] and [Q]
    it is the subset cut out by [merely (P + Q)] ([hset_join_union_le],
    [hset_union_le_join]). The empty set is initial, and an arrow into it is
    an iso, since its domain is empty ([hset_strict]); with
    [hset_regular] these make [hset_coherent].

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Lemma 4.5.2 (p. 266), the join as the image of the
    cotuple, and Example 4.5.6 (i) (p. 268), sets a coherent category.
    Jacobs takes subobjects of [I] to be subsets of [I], joined by
    union; here a union is truncated, so that it is again a subset.

    Contents:
    1. Joins of subsets
    2. The strict initial object
    3. Examples

    Layer: Logic.
    Dependencies: Subobject, SubobjectImage, SubobjectPullback,
    RegularCategory, CoherentCategory; Categories Category, Iso,
    MonicEpi, Equalizer, Terminal; Hierarchy Notations, Orders; HoTT Basics,
    Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations Orders.
From Quince.Categories Require Import Category Iso MonicEpi Equalizer Terminal.
From Quince.Logic Require Import Subobject SubobjectImage SubobjectPullback RegularCategory
  CoherentCategory.

Local Open Scope hierarchy_scope.

(** * 1. Joins of subsets *)

Section Sets.

  Context `{Funext}.

  Local Existing Instance ishprop_hfiber_monic.

  (** The points of [B] merely in the range of [S] or of [T]. *)
  Definition hset_join {B : HSet} (S T : @Subobject hset_precategory B)
    : @Subobject hset_precategory B
    := hset_subobject (fun y => merely (hfiber (sub_mor S : sub_dom S -> B) y
                                        + hfiber (sub_mor T : sub_dom T -> B) y)).

  Definition hset_join_l {B : HSet} (S T : @Subobject hset_precategory B) : S ≤ hset_join S T
    := ((fun s => (sub_mor S s; tr (inl (s; idpath))))
          : sub_dom S -> {y : B & merely (hfiber (sub_mor S : sub_dom S -> B) y
                                          + hfiber (sub_mor T : sub_dom T -> B) y)};
        idpath).

  Definition hset_join_r {B : HSet} (S T : @Subobject hset_precategory B) : T ≤ hset_join S T
    := ((fun t => (sub_mor T t; tr (inr (t; idpath))))
          : sub_dom T -> {y : B & merely (hfiber (sub_mor S : sub_dom S -> B) y
                                          + hfiber (sub_mor T : sub_dom T -> B) y)};
        idpath).

  (** A point of [S] or of [T] over [y] gives one of [U]; the fibre of
      [U] over [y] is a proposition, so the truncation can be removed. *)
  Definition hset_join_lub {B : HSet} {S T U : @Subobject hset_precategory B}
    (s : S ≤ U) (t : T ≤ U) : hset_join S T ≤ U.
  Proof.
    pose (g := fun w : {y : B & merely (hfiber (sub_mor S : sub_dom S -> B) y
                                       + hfiber (sub_mor T : sub_dom T -> B) y)} =>
                 Trunc_rec (fun e => match e with
                   | inl xp => (s.1 xp.1; ap10 s.2 xp.1 @ xp.2)
                   | inr xp => (t.1 xp.1; ap10 t.2 xp.1 @ xp.2)
                   end : hfiber (sub_mor U : sub_dom U -> B) w.1) w.2).
    exact ((fun w => (g w).1) : _ -> sub_dom U; path_forall _ _ (fun w => (g w).2)).
  Defined. (* data: the factorisation is computed with *)

  (** A point [x] whose image [h x] is merely in [S] or [T] is merely
      in [h^* S] or [h^* T]. *)
  Definition hset_join_stable {A B : HSet} (h : A -> B) (S T : @Subobject hset_precategory B)
    : sub_pull hset_pullbacks (c' := A) h (hset_join S T)
      ≤ hset_join (sub_pull hset_pullbacks (c' := A) h S) (sub_pull hset_pullbacks (c' := A) h T).
  Proof.
    simple refine (_; _).
    1: exact (fun u => (fst u.1;
             Trunc_functor (-1)
               (fun e => match e with
                  | inl sp => inl (((fst u.1, sp.1); u.2 @ sp.2^); idpath)
                  | inr sp => inr (((fst u.1, sp.1); u.2 @ sp.2^); idpath)
                  end)
               (snd u.1).2)).
    reflexivity.
  Defined. (* data: the factorisation is computed with *)

  Definition hset_sub_joins : SubJoins (C := hset_precategory) hset_pullbacks
    := Build_SubJoins hset_precategory hset_pullbacks
         (@hset_join) (@hset_join_l) (@hset_join_r) (@hset_join_lub) (@hset_join_stable).

  (** On subsets cut out by propositions, the join is the truncated
      union. *)
  Lemma hset_join_union_le {B : HSet} (P Q : B -> Type)
    `{forall y, IsHProp (P y)} `{forall y, IsHProp (Q y)}
    : hset_join (hset_subobject P) (hset_subobject Q) ≤ hset_subobject (fun y => merely (P y + Q y)).
  Proof.
    exists (fun w => (w.1; Trunc_functor (-1)
                             (fun e => match e with
                                | inl sp => inl (transport P sp.2 sp.1.2)
                                | inr sp => inr (transport Q sp.2 sp.1.2)
                                end) w.2)
                     : {y : B & merely (P y + Q y)}).
    reflexivity.
  Qed.

  Lemma hset_union_le_join {B : HSet} (P Q : B -> Type)
    `{forall y, IsHProp (P y)} `{forall y, IsHProp (Q y)}
    : hset_subobject (fun y => merely (P y + Q y)) ≤ hset_join (hset_subobject P) (hset_subobject Q).
  Proof.
    exists (fun w => (w.1; Trunc_functor (-1)
                             (fun e => match e with
                                | inl p => inl ((w.1; p); idpath)
                                | inr q => inr ((w.1; q); idpath)
                                end) w.2)
                     : {y : B & merely (hfiber (pr1 : {y : B & P y} -> B) y
                                       + hfiber (pr1 : {y : B & Q y} -> B) y)}).
    reflexivity.
  Qed.

(** * 2. The strict initial object *)

  (** An arrow into the empty set is an iso: its domain is empty. *)
  Definition hset_strict (A : HSet) (f : A -> Empty)
    : IsIso (C := hset_precategory) (a := A) (b := empty_hset) f
    := Build_IsIso hset_precategory A empty_hset f (Empty_rec : Empty -> A)
         (path_forall _ _ (fun x => Empty_rec (f x)))
         (path_forall _ _ (fun e : Empty => Empty_rec e)).

  (** Jacobs's Example 4.5.6 (i): sets form a coherent category. *)
  Definition hset_coherent : IsCoherentCategory hset_precategory
    := Build_IsCoherentCategory hset_regular hset_sub_joins empty_hset isinitial_empty hset_strict.

End Sets.

(** * 3. Examples *)

(** A point of [S] lies in [S ∨ T] over the same point of [B]. *)
Example hset_join_l_point `{Funext} {B : HSet} (S T : @Subobject hset_precategory B)
  (s : sub_dom S)
  : ((hset_join_l S T).1 s).1 = sub_mor S s := idpath.

(** [S ∨ T ≤ U] sends a point of [S] to its image in [U]. *)
Example hset_join_lub_point `{Funext} {B : HSet} {S T U : @Subobject hset_precategory B}
  (s : S ≤ U) (t : T ≤ U) (x : sub_dom S)
  : (hset_join_lub s t).1 ((hset_join_l S T).1 x) = s.1 x := idpath.

(** Stability keeps the point of [A]. *)
Example hset_join_stable_point `{Funext} {A B : HSet} (h : A -> B)
  (S T : @Subobject hset_precategory B) (x : A) (s : sub_dom S) (e : h x = sub_mor S s)
  : ((hset_join_stable h S T).1
       (((x, (hset_join_l S T).1 s); e)
        : pullback_hset (B := sub_dom (hset_join S T)) h (sub_mor (hset_join S T)))).1
    = x := idpath.

(** The coherent structure on sets has the empty set as its initial object. *)
Example hset_coherent_initial `{Funext} : coh_initial hset_coherent = empty_hset := idpath.

(** The join it chooses is [hset_join]. *)
Example hset_coherent_join `{Funext} {B : HSet} (S T : @Subobject hset_precategory B)
  : sub_join (coh_joins hset_coherent) S T = hset_join S T := idpath.
