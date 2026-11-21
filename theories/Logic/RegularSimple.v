(** Regularity from simple coproducts with Beck-Chevalley. Left
    adjoints [∐_π] to substitution along the first projections
    [π : c × a -> c] ([SimpleCoproducts] of [Logic/RegularCoproducts])
    satisfy Beck-Chevalley ([SimpleCoproductsBC]) when
    [w^*∐_π X ≤ ∐_π (w × id)^*X] for every [w : l -> c], with
    [w × id] the map [prod_map_l]. The square of the graph [⟨u, id⟩]
    of [u : a -> c], [w × id], the pair [⟨q₁, q₂⟩] of the chosen
    pullback of [u] along [w] and [q₂] is a pullback
    ([graph_ispullback]), so Beck-Chevalley for monics
    ([sub_postcomp_bc_ge]) carries it to the coproducts [∐_u] built as
    [∐_π ∘ ⟨u, id⟩_!] ([subcoproducts_bc_of_simple]), and a category
    with a terminal object, pullbacks, binary products and such
    coproducts is regular ([regular_of_simple]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.4.4 and its proof, pp. 258-260, the
    step (iv) ⇒ (iii): "Coproducts along an arbitrary map u: I → J are
    obtained by writing u = π ∘ ⟨u, id⟩ ... Beck-Chevalley follows
    from a similar argument", with the Beck-Chevalley condition of
    Definition 1.9.1, pp. 94-95, "the canonical natural transformation
    ... ∐_(K,J)(u × id)^* ⇒ u^*∐_(I,J) is an isomorphism".
    Differences: the condition is the one inequality that does not
    hold in general, on unquotiented subobjects, in the indexed form of
    [Logic/RegularCoproducts], for chosen pullbacks and products;
    Frobenius, part of Jacobs's (iv), is not assumed.

    Contents:
    1. The graph square
    2. Beck-Chevalley along projections

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category MonicEpi Terminal BinProduct Equalizer LimitMonic.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectExists
  RegularCategory SubobjectMonic RegularCoproducts.
Local Open Scope hierarchy_scope.

(** * 1. The graph square *)

(** [w × id : l × a -> c × a]. *)

Definition prod_map_l {C : PreCategory} (BP : forall a b : C, BinProduct a b)
  {l c : C} (w : hom l c) (a : C) : hom (bp_ob (BP l a)) (bp_ob (BP c a))
  := bp_pair (BP c a) (cat_comp (bp_pr1 (BP l a)) w) (bp_pr2 (BP l a)).

Section Graph.

  Context {C : PreCategory} (PB : Pullbacks C) (BP : forall a b : C, BinProduct a b).

  Context {l c a : C} (w : hom l c) (u : hom a c).

  (** [⟨q₁, q₂⟩] from the chosen pullback of [u] along [w]. *)
  Definition pb_pair_mor : hom (pb_ob (PB _ _ _ w u)) (bp_ob (BP l a))
    := bp_pair (BP l a) (pb_pr1 (PB _ _ _ w u)) (pb_pr2 (PB _ _ _ w u)).

  Lemma graph_square
    : cat_comp pb_pair_mor (prod_map_l BP w a) = cat_comp (pb_pr2 (PB _ _ _ w u)) (graph_mor BP u).
  Proof.
    apply (bp_unique (BP c a)); rewrite <- !assoc;
      unfold prod_map_l, graph_mor, pb_pair_mor;
      rewrite ?bp_pair_pr1, ?bp_pair_pr2, ?assoc, ?bp_pair_pr1, ?bp_pair_pr2, ?id_right;
      [exact (pb_square _) | reflexivity].
  Qed.

  Lemma graph_ispullback
    : IsPullback (prod_map_l BP w a) (graph_mor BP u) pb_pair_mor (pb_pr2 (PB _ _ _ w u)).
  Proof.
    refine (graph_square, _). intros d x y e.
    pose (Q := PB _ _ _ w u).
    assert (e1 : cat_comp (cat_comp x (bp_pr1 (BP l a))) w = cat_comp y u).
    { pose (e' := ap (fun z => cat_comp z (bp_pr1 (BP c a))) e). cbn in e'.
      rewrite <- !assoc in e'. unfold prod_map_l, graph_mor in e'.
      rewrite !bp_pair_pr1 in e'. rewrite assoc in e'. exact e'. }
    assert (e2 : cat_comp x (bp_pr2 (BP l a)) = y).
    { pose (e' := ap (fun z => cat_comp z (bp_pr2 (BP c a))) e). cbn in e'.
      rewrite <- !assoc in e'. unfold prod_map_l, graph_mor in e'.
      rewrite !bp_pair_pr2, id_right in e'. exact e'. }
    assert (zr : cat_comp (pb_lift Q _ _ e1) pb_pair_mor = x).
    { apply (bp_unique (BP l a)); rewrite <- !assoc; unfold pb_pair_mor;
        rewrite ?bp_pair_pr1, ?bp_pair_pr2.
      - exact (pb_lift_pr1 Q _ _ e1).
      - exact (pb_lift_pr2 Q _ _ e1 @ e2^). }
    apply (Build_Contr _ (pb_lift Q _ _ e1; (zr, pb_lift_pr2 Q _ _ e1))).
    intros [z' [p1 p2]]. apply path_sigma_hprop. cbn.
    apply (pb_hom_unique Q).
    - refine (pb_lift_pr1 Q _ _ e1 @ _). rewrite <- p1. unfold pb_pair_mor.
      rewrite <- assoc, bp_pair_pr1. reflexivity.
    - exact (pb_lift_pr2 Q _ _ e1 @ p2^).
  Qed.

  Lemma ismonic_pb_pair_mor : IsMonic pb_pair_mor.
  Proof. exact (ismonic_pullback graph_ispullback (ismonic_graph BP u)). Qed.

End Graph.

Example prod_map_l_pr2 {C : PreCategory} (BP : forall a b : C, BinProduct a b) {l c : C}
  (w : hom l c) (a : C) : cat_comp (prod_map_l BP w a) (bp_pr2 (BP c a)) = bp_pr2 (BP l a)
  := bp_pair_pr2 _ _ _.

Example pb_pair_mor_pr1 {C : PreCategory} (PB : Pullbacks C) (BP : forall a b : C, BinProduct a b)
  {l c a : C} (w : hom l c) (u : hom a c)
  : cat_comp (pb_pair_mor PB BP w u) (bp_pr1 (BP l a)) = pb_pr1 (PB _ _ _ w u)
  := bp_pair_pr1 _ _ _.

(** * 2. Beck-Chevalley along projections *)

Section BeckChevalley.

  Context {C : PreCategory} (PB : Pullbacks C) (BP : forall a b : C, BinProduct a b)
    (Π : SimpleCoproducts PB BP).

  Definition SimpleCoproductsBC : Type
    := forall (l c a : C) (w : hom l c) (X : Subobject (bp_ob (BP c a))),
         sub_pull PB w ((Π c a).1 X) ≤ (Π l a).1 (sub_pull PB (prod_map_l BP w a) X).

  Lemma simple_coprod_mono {c a : C} {X X' : Subobject (bp_ob (BP c a))}
    : X ≤ X' -> (Π c a).1 X ≤ (Π c a).1 X'.
  Proof.
    intros xx. apply (snd ((Π c a).2 X _)).
    exact (sub_le_trans xx (fst ((Π c a).2 X' _) (sub_le_refl _))).
  Qed.

  (** [∐_π ∘ r_!] lies below any left adjoint along [r · π]. *)
  Lemma simple_postcomp_le (Σ : SubCoproducts PB) {l a q : C} (r : hom q (bp_ob (BP l a)))
    (mr : IsMonic r) {h : hom q l} (e : cat_comp r (bp_pr1 (BP l a)) = h) (X : Subobject q)
    : (Π l a).1 (sub_postcomp r mr X) ≤ sub_coprod Σ h X.
  Proof.
    apply (snd ((Π l a).2 _ _)).
    apply (snd (sub_postcomp_adj PB r mr X _)).
    refine (sub_le_trans (sub_coprod_unit Σ h X) _).
    refine (sub_le_trans (sub_pull_path_le PB e^ _) _).
    exact (fst (sub_pull_comp PB r (bp_pr1 (BP l a)) _)).
  Qed.

  (** Theorem 4.4.4, Beck-Chevalley in (iv) ⇒ (iii):
      [w^*∐_π ⟨u, id⟩_! S ≤ ∐_π (w × id)^*⟨u, id⟩_! S
       ≤ ∐_π ⟨q₁, q₂⟩_! q₂^*S ≤ ∐_{q₁} q₂^*S]. *)
  Theorem subcoproducts_bc_of_simple (bc : SimpleCoproductsBC)
    : SubCoproductsBC (subcoproducts_of_simple PB BP Π).
  Proof.
    intros l a c w u S.
    refine (sub_le_trans (bc l c a w _) _).
    refine (sub_le_trans (simple_coprod_mono
              (sub_postcomp_bc_ge PB (graph_ispullback PB BP w u) (ismonic_graph BP u) S)) _).
    exact (simple_postcomp_le _ _ _ (bp_pair_pr1 _ _ _) _).
  Qed.

  (** So Theorem 4.4.4, (iv) ⇒ (i), from adjoints along projections. *)
  Definition regular_of_simple {z : C} (tz : IsTerminal z) (bc : SimpleCoproductsBC)
    : IsRegular C
    := regular_of_coproducts tz (subcoproducts_of_simple PB BP Π) (subcoproducts_bc_of_simple bc).

End BeckChevalley.

Example simplecoproductsbc_unfold {C : PreCategory} {PB : Pullbacks C}
  {BP : forall a b : C, BinProduct a b} {Π : SimpleCoproducts PB BP}
  (bc : SimpleCoproductsBC PB BP Π) {l c a : C} (w : hom l c) (X : Subobject (bp_ob (BP c a)))
  : sub_pull PB w ((Π c a).1 X) ≤ (Π l a).1 (sub_pull PB (prod_map_l BP w a) X)
  := bc l c a w X.

Example regular_of_simple_images {C : PreCategory} {PB : Pullbacks C}
  {BP : forall a b : C, BinProduct a b} {Π : SimpleCoproducts PB BP} {z : C}
  (tz : IsTerminal z) (bc : SimpleCoproductsBC PB BP Π)
  : reg_images (regular_of_simple PB BP Π tz bc)
    = images_of_coproducts (subcoproducts_of_simple PB BP Π)
  := idpath.

