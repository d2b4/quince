(** Regular categories, and sets as one. A regular category has a
    terminal object, chosen pullbacks, chosen images, and stable images
    ([IsRegular]); in one, [∃] satisfies Beck-Chevalley and Frobenius
    ([regular_beck_chevalley], [regular_frobenius]), and a category with
    a terminal object, pullbacks and images is regular as soon as
    Beck-Chevalley holds ([regular_of_beck_chevalley]). In sets a point
    of [w^*(Im u)] is a point [x] of [l] with [w x] merely in the range
    of [u], hence merely the first projection of a point of the
    pullback ([hset_stable_images]), so sets form a regular category
    ([hset_regular]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.4.2 (iii) (p. 257): "A regular
    category is a category which has finite limits and stable images";
    Theorem 4.4.4 (p. 258), (i) ⇔ (iii), for Beck-Chevalley and
    Frobenius; and Example 4.4.3 (p. 258), images in sets. Finite
    limits are taken as a terminal object and pullbacks.

    Contents:
    1. Regular categories
    2. Sets

    Layer: Logic.
    Dependencies: Subobject, SubobjectPullback, SubobjectImage,
    SubobjectExists, SubobjectStable; Categories Category, Equalizer,
    Terminal;
    Hierarchy Operations, Notations, Orders; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Equalizer Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable.
Local Open Scope hierarchy_scope.

(** * 1. Regular categories *)

Record IsRegular (C : PreCategory) := {
  reg_terminal : C ;
  reg_isterminal : IsTerminal reg_terminal ;
  reg_pullbacks : Pullbacks C ;
  reg_images : Images C ;
  reg_stable : StableImages reg_pullbacks reg_images }.

Arguments Build_IsRegular {C} reg_terminal reg_isterminal reg_pullbacks reg_images reg_stable.
Arguments reg_terminal {C} _.
Arguments reg_isterminal {C} _.
Arguments reg_pullbacks {C} _.
Arguments reg_images {C} _.
Arguments reg_stable {C} _ _ _ _ _ _.

Section Regular.

  Context {C : PreCategory} (R : IsRegular C).

  Let PB := reg_pullbacks R.
  Let IM := reg_images R.

  Lemma regular_beck_chevalley {l i j : C} (w : hom l j) (u : hom i j) (S : Subobject i)
    : (sub_pull PB w (sub_exists IM u S)
       ≤ sub_exists IM (pb_pr1 (PB _ _ _ w u)) (sub_pull PB (pb_pr2 (PB _ _ _ w u)) S))
      * (sub_exists IM (pb_pr1 (PB _ _ _ w u)) (sub_pull PB (pb_pr2 (PB _ _ _ w u)) S)
         ≤ sub_pull PB w (sub_exists IM u S)).
  Proof.
    exact (beck_chevalley PB IM w u (reg_stable R) S, beck_chevalley_le PB IM w u S).
  Qed.

  Lemma regular_frobenius {a c : C} (u : hom a c) (S : Subobject a) (T : Subobject c)
    : (sub_meet PB (sub_exists IM u S) T ≤ sub_exists IM u (sub_meet PB S (sub_pull PB u T)))
      * (sub_exists IM u (sub_meet PB S (sub_pull PB u T)) ≤ sub_meet PB (sub_exists IM u S) T).
  Proof. exact (frobenius PB IM u (reg_stable R) S T, frobenius_le PB IM u S T). Qed.

End Regular.

(** A terminal object, pullbacks, images and Beck-Chevalley. *)
Definition regular_of_beck_chevalley {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (IM : Images C)
  (bc : forall (l i j : C) (w : hom l j) (u : hom i j) (S : Subobject i),
          sub_pull PB w (sub_exists IM u S)
          ≤ sub_exists IM (pb_pr1 (PB _ _ _ w u)) (sub_pull PB (pb_pr2 (PB _ _ _ w u)) S))
  : IsRegular C
  := Build_IsRegular z tz PB IM (stable_of_beck_chevalley PB IM bc).

Example regular_of_beck_chevalley_terminal {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (IM : Images C) bc
  : reg_terminal (regular_of_beck_chevalley tz PB IM bc) = z := idpath.

(** * 2. Sets *)

Section Sets.

  Context `{Funext}.

  (** A point over [l] whose image under [w] is merely hit by [u] is
      merely the first projection of a point of the pullback. *)
  Definition hset_stable_images : StableImages hset_pullbacks hset_images.
  Proof.
    intros L I J w u.
    exists (fun z : pullback_hset (B := Build_HSet {y : J & merely (hfiber u y)}) w pr1 =>
              (fst z.1;
               Trunc_functor (-1)
                 (fun xq : hfiber u (snd z.1).1 =>
                    ((((fst z.1, xq.1); z.2 @ xq.2^) : pullback_hset w u); idpath)
                    : hfiber (pb_pr1 (hset_pullbacks L I J w u)) (fst z.1))
                 (snd z.1).2)
              : {y : L & merely (hfiber (pb_pr1 (hset_pullbacks L I J w u)) y)}).
    reflexivity.
  Defined. (* data: the factorisation is computed with *)

  Definition hset_regular : IsRegular hset_precategory
    := Build_IsRegular (C := hset_precategory) unit_hset isterminal_unit hset_pullbacks hset_images
         hset_stable_images.

End Sets.

Example hset_stable_images_point `{Funext} {L I J : HSet} (w : L -> J) (u : I -> J)
  (x : L) (y : I) (e : u y = w x)
  : ((hset_stable_images L I J w u).1
       (((x, (w x; tr (y; e))); idpath)
        : pullback_hset (B := Build_HSet {y : J & merely (hfiber u y)}) w pr1)).1 = x
  := idpath.

Example hset_regular_terminal `{Funext} : reg_terminal hset_regular = unit_hset := idpath.
