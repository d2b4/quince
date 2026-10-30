(** Stable images, Beck-Chevalley and Frobenius. Images are stable
    when, for every chosen pullback of [u : i -> j] along [w : l -> j]
    with projection [v] to [l], the pullback [w^*(Im u)] lies below
    [Im v] ([StableImages]); the other inequality always holds
    ([image_pull_le]). For the same square, with projection [t] to
    [i], the Beck-Chevalley inequality [∃_v (t^*S) ≤ w^*(∃_u S)]
    always holds ([beck_chevalley_le]), and its converse holds for
    every [S] exactly when images are stable ([beck_chevalley],
    [stable_of_beck_chevalley]). Under stability, Frobenius
    reciprocity [∃_u S ∧ T ≤ ∃_u (S ∧ u^*T)] holds
    ([frobenius]), the converse again always ([frobenius_le]). On the
    way: a morphism [f] factors through [h^*S] exactly when [f · h]
    factors through [S] ([factors_pull], [pull_factors]), and through
    [S ∧ T] when it factors through both ([factors_meet]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.4.2 (ii) (p. 257): "if the diagram
    on the left below is a pullback, then so is the one on the right"
    for [Im(v) → Im(u)] over [w]; and the proof of Theorem 4.4.4
    (pp. 258-259): "The stability of the image factorisation ensures
    that the Beck-Chevalley condition holds", Frobenius
    [n ∧ ∐_u(m) ≅ ∐_u(u^*(n) ∧ m)], and stability from Beck-Chevalley,
    [w^*(m(u)) = w^*(∐_u(⊤)) ≅ ∐_{w^*(u)}(⊤) = m(w^*(u))]. Stability
    is stated for the chosen pullbacks rather than for every pullback
    square, and Frobenius is proved from stability directly rather
    than through Beck-Chevalley.

    Contents:
    1. Factoring through substitution and meets
    2. Stable images
    3. Beck-Chevalley
    4. Frobenius

    Layer: Logic.
    Dependencies: Subobject, SubobjectPullback, SubobjectImage,
    SubobjectExists; Categories Category; Hierarchy Operations,
    Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists.
Local Open Scope hierarchy_scope.

(** * 1. Factoring through substitution and meets *)

(** Along a path between morphisms. *)
Definition factors_path {C : PreCategory} {a c : C} {u u' : hom a c} {S : Subobject c}
  (f : FactorsThrough u S) (p : u = u') : FactorsThrough u' S
  := (f.1; f.2 @ p).

Example factors_path_mor {C : PreCategory} {a c : C} {u u' : hom a c} {S : Subobject c}
  (f : FactorsThrough u S) (p : u = u') : (factors_path f p).1 = f.1 := idpath.

Section FactorPull.

  Context {C : PreCategory} (PB : Pullbacks C) {a c' c : C} (h : hom c' c).

  (** [f] factors through [h^*S] when [f · h] factors through [S]. *)
  Definition factors_pull {f : hom a c'} {S : Subobject c}
    (g : FactorsThrough (cat_comp f h) S) : FactorsThrough f (sub_pull PB h S)
    := (pb_lift (PB _ _ _ h (sub_mor S)) f g.1 g.2^; pb_lift_pr1 _ _ _ _).

  (** And back. *)
  Definition pull_factors {f : hom a c'} {S : Subobject c}
    (g : FactorsThrough f (sub_pull PB h S)) : FactorsThrough (cat_comp f h) S
    := (cat_comp g.1 (pb_pr2 (PB _ _ _ h (sub_mor S)));
        assoc' _ _ _ @ ap (cat_comp g.1) (pb_square _)^ @ assoc _ _ _
        @ ap (fun z => cat_comp z h) g.2).

End FactorPull.

Example factors_pull_mor {C : PreCategory} (PB : Pullbacks C) {a c' c : C} (h : hom c' c)
  {f : hom a c'} {S : Subobject c} (g : FactorsThrough (cat_comp f h) S)
  : cat_comp (factors_pull PB h g).1 (pb_pr2 (PB _ _ _ h (sub_mor S))) = g.1
  := pb_lift_pr2 _ _ _ _.

Example pull_factors_mor {C : PreCategory} (PB : Pullbacks C) {a c' c : C} (h : hom c' c)
  {f : hom a c'} {S : Subobject c} (g : FactorsThrough f (sub_pull PB h S))
  : (pull_factors PB h g).1 = cat_comp g.1 (pb_pr2 (PB _ _ _ h (sub_mor S))) := idpath.

(** Through both of two subobjects is through their meet. *)
Definition factors_meet {C : PreCategory} (PB : Pullbacks C) {a c : C} {f : hom a c}
  {S T : Subobject c} (s : FactorsThrough f S) (t : FactorsThrough f T)
  : FactorsThrough f (sub_meet PB S T)
  := (pb_lift (PB _ _ _ (sub_mor S) (sub_mor T)) s.1 t.1 (s.2 @ t.2^);
      assoc _ _ _ @ ap (fun z => cat_comp z (sub_mor S)) (pb_lift_pr1 _ _ _ _) @ s.2).

Example factors_meet_mor {C : PreCategory} (PB : Pullbacks C) {a c : C} {f : hom a c}
  {S T : Subobject c} (s : FactorsThrough f S) (t : FactorsThrough f T)
  : cat_comp (factors_meet PB s t).1 (pb_pr2 (PB _ _ _ (sub_mor S) (sub_mor T))) = t.1
  := pb_lift_pr2 _ _ _ _.

(** Equal morphisms have equivalent images. *)
Lemma image_path_le {C : PreCategory} (IM : Images C) {a c : C} {u u' : hom a c}
  (p : u = u') : im_sub (IM _ _ u) ≤ im_sub (IM _ _ u').
Proof. destruct p. exact (sub_le_refl _). Qed.

(** * 2. Stable images *)

(** The pullback of [u]'s image along [w] lies below the image of
    [u]'s pullback along [w]. *)
Definition StableImages {C : PreCategory} (PB : Pullbacks C) (IM : Images C) : Type
  := forall (l i j : C) (w : hom l j) (u : hom i j),
       sub_pull PB w (im_sub (IM _ _ u)) ≤ im_sub (IM _ _ (pb_pr1 (PB _ _ _ w u))).

Example stableimages_unfold {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  (st : StableImages PB IM) {l i j : C} (w : hom l j) (u : hom i j)
  : sub_pull PB w (im_sub (IM _ _ u)) ≤ im_sub (IM _ _ (pb_pr1 (PB _ _ _ w u)))
  := st l i j w u.

Section Stable.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C).

  (** The converse always holds. *)
  Lemma image_pull_le {l i j : C} (w : hom l j) (u : hom i j)
    : im_sub (IM _ _ (pb_pr1 (PB _ _ _ w u))) ≤ sub_pull PB w (im_sub (IM _ _ u)).
  Proof.
    apply (im_least _), factors_pull.
    exact (factors_path (factors_precomp (pb_pr2 _) (im_factor _)) (pb_square _)^).
  Qed.

End Stable.

(** * 3. Beck-Chevalley *)

Section BeckChevalley.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
    {l i j : C} (w : hom l j) (u : hom i j).

  (** The chosen pullback of [u] along [w], with projections [v] to
      [l] and [t] to [i]. *)
  Let P := PB _ _ _ w u.
  Let v := pb_pr1 P.
  Let t := pb_pr2 P.

  Lemma beck_chevalley_le (S : Subobject i)
    : sub_exists IM v (sub_pull PB t S) ≤ sub_pull PB w (sub_exists IM u S).
  Proof.
    apply (im_least _), factors_pull.
    pose (X := PB _ _ _ t (sub_mor S)).
    refine (factors_path (factors_precomp (pb_pr2 X) (sub_exists_factor IM u S)) _).
    exact (assoc _ _ _ @ ap (fun z => cat_comp z u) (pb_square X)^ @ assoc' _ _ _
             @ ap (cat_comp (pb_pr1 X)) (pb_square P)^ @ assoc _ _ _).
  Qed.

  Lemma beck_chevalley (st : StableImages PB IM) (S : Subobject i)
    : sub_pull PB w (sub_exists IM u S) ≤ sub_exists IM v (sub_pull PB t S).
  Proof.
    refine (sub_le_trans (st _ _ _ w (cat_comp (sub_mor S) u)) _).
    apply (im_least _).
    pose (Q := PB _ _ _ w (cat_comp (sub_mor S) u)).
    pose (X := PB _ _ _ t (sub_mor S)).
    pose (r := pb_lift P (pb_pr1 Q) (cat_comp (pb_pr2 Q) (sub_mor S))
                 (pb_square Q @ assoc _ _ _)).
    pose (s := pb_lift X r (pb_pr2 Q) (pb_lift_pr2 P _ _ _)).
    refine (factors_path (factors_precomp s (sub_exists_factor IM v (sub_pull PB t S))) _).
    exact (assoc _ _ _ @ ap (fun z => cat_comp z v) (pb_lift_pr1 X _ _ _)
             @ pb_lift_pr1 P _ _ _).
  Qed.

End BeckChevalley.

(** Beck-Chevalley for every square and subobject gives stability. *)
Lemma stable_of_beck_chevalley {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  (bc : forall (l i j : C) (w : hom l j) (u : hom i j) (S : Subobject i),
          sub_pull PB w (sub_exists IM u S)
          ≤ sub_exists IM (pb_pr1 (PB _ _ _ w u)) (sub_pull PB (pb_pr2 (PB _ _ _ w u)) S))
  : StableImages PB IM.
Proof.
  intros l i j w u.
  refine (sub_le_trans (sub_pull_mono PB w (image_path_le IM (id_left u)^)) _).
  refine (sub_le_trans (bc l i j w u (sub_top i)) _).
  apply (im_least _).
  exact (factors_precomp _ (im_factor _)).
Qed.

(** * 4. Frobenius *)

Section Frobenius.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C) {a c : C} (u : hom a c).

  Lemma frobenius_le (S : Subobject a) (T : Subobject c)
    : sub_exists IM u (sub_meet PB S (sub_pull PB u T)) ≤ sub_meet PB (sub_exists IM u S) T.
  Proof.
    apply sub_meet_glb.
    - exact (sub_exists_mono IM u (sub_meet_l PB _ _)).
    - exact (sub_le_trans (sub_exists_mono IM u (sub_meet_r PB _ _))
               (sub_exists_counit PB IM u T)).
  Qed.

  Lemma frobenius (st : StableImages PB IM) (S : Subobject a) (T : Subobject c)
    : sub_meet PB (sub_exists IM u S) T ≤ sub_exists IM u (sub_meet PB S (sub_pull PB u T)).
  Proof.
    pose (M := PB _ _ _ (sub_mor (sub_exists IM u S)) (sub_mor T)).
    pose (Q := PB _ _ _ (sub_mor T) (cat_comp (sub_mor S) u)).
    (* [pb_pr2 M] factors through [n^*(∃_u S)], [n] being [T]'s monic. *)
    pose (F1 := factors_pull PB (sub_mor T) (S := sub_exists IM u S)
                  (f := pb_pr2 M) ((pb_pr1 M; pb_square M))).
    pose (F2 := factors_le F1 (st _ _ _ (sub_mor T) (cat_comp (sub_mor S) u))).
    (* [pb_pr2 Q · m_S] factors through [S ∧ u^*T]. *)
    pose (G := factors_meet PB (f := cat_comp (pb_pr2 Q) (sub_mor S))
                 (S := S) (T := sub_pull PB u T) (pb_pr2 Q; idpath)
                 (factors_pull PB u (pb_pr1 Q; pb_square Q @ assoc _ _ _))).
    assert (H : im_sub (IM _ _ (pb_pr1 Q))
                ≤ sub_pull PB (sub_mor T) (sub_exists IM u (sub_meet PB S (sub_pull PB u T)))).
    { apply (im_least _), factors_pull.
      refine (factors_path (factors_precomp G.1 (sub_exists_factor IM u _)) _).
      exact (assoc _ _ _ @ ap (fun z => cat_comp z u) G.2 @ assoc' _ _ _ @ (pb_square Q)^). }
    exact (factors_path (pull_factors PB (sub_mor T) (factors_le F2 H)) (pb_square M)^).
  Qed.

End Frobenius.
