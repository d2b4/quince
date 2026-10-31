(** Beck-Chevalley along the square that extends a morphism by one
    coordinate. Beck-Chevalley is stated for chosen pullbacks
    ([Logic/SubobjectStable]); one direction holds for any commuting
    square ([beck_chevalley_square_le]), and the other moves onto a
    square into which the chosen pullback maps over both legs
    ([beck_chevalley_map]). A morphism [h : c -> d] extends to
    [h × 1 : c × X -> d × X] ([fext]), with the products of
    [Logic/FinitePowers], and the square of [h × 1] over [h] through the
    first projections is such a square: the chosen pullback of [h] and
    the first projection maps into it by the pair of its first leg and
    the second coordinate of its second ([fext_beck_chevalley]). The
    chosen product is a binary product ([pbprod_binproduct]), and
    [h × 1] is its pairing of [π₁ h] and [π₂].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 2.9 (p. 10),
    Beck-Chevalley for a pullback square, as the proof of Lemma 3.3
    (pp. 14-15) uses it for the square of [h × 1].

    Contents:
    1. Beck-Chevalley along a square the chosen pullback maps into
    2. Extension by one coordinate

    Layer: Logic.
    Dependencies: FinitePowers, Subobject, SubobjectPullback,
    SubobjectImage, SubobjectExists, SubobjectStable; Categories
    Category, Terminal, BinProduct; Hierarchy Notations, Orders; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable FinitePowers.

Local Open Scope hierarchy_scope.

(** * 1. Beck-Chevalley along a square the chosen pullback maps into *)

Section Square.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
    {l i j q : C} (w : hom l j) (u : hom i j) (q1 : hom q l) (q2 : hom q i).

  (** Pullback along equal morphisms. *)
  Lemma sub_pull_path {c' c : C} {h h' : hom c' c} (p : h = h') (S : Subobject c)
    : sub_pull PB h S ≤ sub_pull PB h' S.
  Proof. destruct p. exact (sub_le_refl _). Qed.

  (** One direction holds for any commuting square. *)
  Lemma beck_chevalley_square_le (sq : cat_comp q1 w = cat_comp q2 u) (S : Subobject i)
    : sub_exists IM q1 (sub_pull PB q2 S) ≤ sub_pull PB w (sub_exists IM u S).
  Proof.
    apply (im_least _), factors_pull.
    pose (Y := PB _ _ _ q2 (sub_mor S)).
    refine (factors_path (factors_precomp (pb_pr2 Y) (sub_exists_factor IM u S)) _).
    exact (assoc _ _ _ @ ap (fun x => cat_comp x u) (pb_square Y)^ @ assoc' _ _ _
             @ ap (cat_comp (pb_pr1 Y)) sq^ @ assoc _ _ _).
  Qed.

  (** The other, under stability, when the chosen pullback of [u] along
      [w] maps into the square over both legs. *)
  Lemma beck_chevalley_map (st : StableImages PB IM)
    (k : hom (pb_ob (PB _ _ _ w u)) q) (e1 : cat_comp k q1 = pb_pr1 (PB _ _ _ w u))
    (e2 : cat_comp k q2 = pb_pr2 (PB _ _ _ w u)) (S : Subobject i)
    : sub_pull PB w (sub_exists IM u S) ≤ sub_exists IM q1 (sub_pull PB q2 S).
  Proof.
    refine (sub_le_trans (beck_chevalley PB IM w u st S) _).
    apply (im_least _).
    pose (Y := PB _ _ _ (pb_pr2 (PB _ _ _ w u)) (sub_mor S)).
    pose (g := factors_pull PB q2 (f := cat_comp (pb_pr1 Y) k) (S := S)
                 (pb_pr2 Y; (pb_square Y)^ @ ap (cat_comp (pb_pr1 Y)) e2^ @ assoc _ _ _)).
    refine (factors_path (factors_precomp g.1 (sub_exists_factor IM q1 (sub_pull PB q2 S))) _).
    exact (assoc _ _ _ @ ap (fun x => cat_comp x q1) g.2 @ assoc' _ _ _
             @ ap (cat_comp (pb_pr1 Y)) e1).
  Qed.

End Square.

(** * 2. Extension by one coordinate *)

(** The chosen pullback of the morphisms to the terminal object is a
    product. *)
Definition isbinproduct_pbprod {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (a b : C)
  : IsBinProduct (pbpr1 tz PB (a := a) (b := b)) (pbpr2 tz PB).
Proof.
  intros c f g.
  refine (Build_Contr _ (pbpair tz PB f g; (pbpair_pr1 tz PB f g, pbpair_pr2 tz PB f g)) _).
  intros [h [e1 e2]]. apply path_sigma_hprop. cbn.
  apply pbprod_hom_unique; [exact (pbpair_pr1 tz PB f g @ e1^) | exact (pbpair_pr2 tz PB f g @ e2^)].
Defined. (* data: the pairing *)

Definition pbprod_binproduct {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (a b : C) : BinProduct a b
  := Build_BinProduct C a b (pbprod_ob tz PB a b) _ _ (isbinproduct_pbprod tz PB a b).

Section Extension.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (IM : Images C)
    (X : C).

  Local Notation pbprod_ob := (pbprod_ob tz PB).
  Local Notation pbpr1 := (pbpr1 tz PB).
  Local Notation pbpr2 := (pbpr2 tz PB).
  Local Notation pbpair := (pbpair tz PB).

  (** [h × 1]. *)
  Definition fext {c d : C} (h : hom c d) : hom (pbprod_ob c X) (pbprod_ob d X)
    := pbpair (cat_comp pbpr1 h) pbpr2.

  Definition fext_pr1 {c d : C} (h : hom c d) : cat_comp (fext h) pbpr1 = cat_comp pbpr1 h
    := pbpair_pr1 tz PB _ _.

  Definition fext_pr2 {c d : C} (h : hom c d) : cat_comp (fext h) pbpr2 = pbpr2
    := pbpair_pr2 tz PB _ _.

  Lemma fext_beck_chevalley (st : StableImages PB IM) {c d : C} (h : hom c d)
    (S : Subobject (pbprod_ob d X))
    : (sub_pull PB h (sub_exists IM pbpr1 S) ≤ sub_exists IM pbpr1 (sub_pull PB (fext h) S))
      * (sub_exists IM pbpr1 (sub_pull PB (fext h) S) ≤ sub_pull PB h (sub_exists IM pbpr1 S)).
  Proof.
    split.
    - pose (P := PB _ _ _ h (pbpr1 : hom (pbprod_ob d X) d)).
      refine (beck_chevalley_map PB IM h pbpr1 pbpr1 (fext h) st
                (pbpair (pb_pr1 P) (cat_comp (pb_pr2 P) pbpr2)) (pbpair_pr1 tz PB _ _) _ S).
      apply pbprod_hom_unique.
      + refine (assoc' _ _ _ @ ap (cat_comp _) (fext_pr1 h) @ assoc _ _ _ @ _).
        exact (ap (fun x => cat_comp x h) (pbpair_pr1 tz PB _ _) @ pb_square P).
      + exact (assoc' _ _ _ @ ap (cat_comp _) (fext_pr2 h) @ pbpair_pr2 tz PB _ _).
    - exact (beck_chevalley_square_le PB IM h pbpr1 pbpr1 (fext h) (fext_pr1 h)^ S).
  Qed.

End Extension.

Example fext_mor {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  {c d : C} (h : hom c d)
  : fext tz PB X h = pbpair tz PB (cat_comp (pbpr1 tz PB) h) (pbpr2 tz PB) := idpath.

(** [h × 1] is the pairing of the chosen binary product. *)
Example fext_bp_pair {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  {c d : C} (h : hom c d)
  : fext tz PB X h = bp_pair (pbprod_binproduct tz PB d X) (cat_comp (pbpr1 tz PB) h) (pbpr2 tz PB)
  := idpath.
