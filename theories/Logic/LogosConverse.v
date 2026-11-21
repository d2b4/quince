(** The converse of Jacobs's Theorem 4.5.5: a category with a terminal
    object and pullbacks, whose subobjects with pullback form a
    first-order hyperdoctrine over chosen binary products, is a Heyting
    category (a logos). The hyperdoctrine's [∃] along projections, with
    Beck-Chevalley along [s × 1], are simple coproducts, so the category
    is regular ([fo_regular], by [regular_of_simple]); its joins and
    bottoms, stable under pullback, make it coherent ([fo_coherent], by
    [coherent_of_fibred]); and [∀_u S] for [u : a -> c] is
    [∀_π (G_u ⊃ π₂^* S)] over [c × a], with [G_u] the graph
    [⟨u, id⟩ : a -> c × a] as a subobject ([fo_forall]), right adjoint
    to [u^*] ([fo_foralls]). Together they give [heyting_of_fo].

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.5.5, p. 267, and the last line of its
    proof, p. 268, which refers to Example 4.3.7 (ii), pp. 252-253:
    there [∏_u X] is [(j : J | ∀i : I. (u(i) =_J j ⊃ X_i))]. Here the
    formula [u(i) =_J j] over [J × I] is the graph of [u] as a
    subobject, not the hyperdoctrine's equality reindexed along
    [u × id]; the equality predicates are a hypothesis the proof does
    not use. Jacobs's fibration is over all of a base with finite
    products; here it is over chosen binary products [BP], and the
    first half of the theorem ([Logic/SubobjectHyperdoctrine]'s
    [sub_hyperdoctrine]) gives one over [pbprod_binproduct]. Jacobs
    leaves the regular and coherent parts to Theorems 4.4.4 and 4.5.3,
    whose converses are [Logic/RegularSimple] and
    [Logic/CoherentConverse].

    Contents:
    1. Regularity and coherence
    2. Universal quantification along any arrow
    3. A Heyting category
    4. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category MonicEpi Terminal BinProduct.
From Quince.Logic Require Import Subobject SubobjectPullback RegularCategory CoherentCategory
  CoherentConverse HeytingCategory HeytingPreorder Hyperdoctrine RegularCoproducts
  RegularSimple SubobjectHyperdoctrine.

Local Open Scope hierarchy_scope.

Section Converse.

  Context {C : PreCategory} (PB : Pullbacks C) (BP : forall a b : C, BinProduct a b)
    {z : C} (tz : IsTerminal z).

  Context {jn : forall c : C, Join (Subobject c)} {bt : forall c : C, Bot (Subobject c)}
    {imp : forall c : C, Subobject c -> Subobject c -> Subobject c}
    {ex all : forall a b : C, Subobject (hd_prod BP a b) -> Subobject a}
    {eq : forall a b : C,
        Subobject (hd_prod BP a b) -> Subobject (hd_prod BP (hd_prod BP a b) b)}.

  (** The subobject fibration is a first-order hyperdoctrine: reindexing
      is pullback, and the fibres' order, meets and top are those of
      subobjects. *)
  Hypothesis HD : @IsFoHyperdoctrine C BP (@Subobject C) (fun c => le_subobject)
    (fun c => sub_meet PB) jn (fun c => sub_top c) bt (fun a b f => sub_pull PB f)
    imp ex all eq.

  (** * 1. Regularity and coherence *)

  Definition fo_simple_coproducts : SimpleCoproducts PB BP
    := fun c a => (ex c a; fun S T => hd_ex_adj HD S T).

  Lemma fo_simple_bc : SimpleCoproductsBC PB BP fo_simple_coproducts.
  Proof. intros l c a w X. exact (hd_ex_bc HD w X). Qed.

  Definition fo_regular : IsRegular C
    := regular_of_simple PB BP fo_simple_coproducts tz fo_simple_bc.

  Definition fo_joins : SubJoins PB.
  Proof.
    snapply (Build_SubJoins C PB (fun c S T => @join _ (jn c) S T)).
    - intros c S T. exact (hpo_join_l (IsHeytingPreorder := hd_heyting HD c) S T).
    - intros c S T. exact (hpo_join_r (IsHeytingPreorder := hd_heyting HD c) S T).
    - intros c S T U. exact (hpo_join_elim (IsHeytingPreorder := hd_heyting HD c) S T U).
    - intros c' c h S T. exact (hd_rx_join HD h S T).
  Defined. (* data: the join, which [fo_joins_join] computes *)

  Definition fo_bottoms : SubBottoms PB.
  Proof.
    snapply (Build_SubBottoms (fun c => @bot _ (bt c))).
    - intros c S. exact (hpo_bot (IsHeytingPreorder := hd_heyting HD c) S).
    - intros c' c h. exact (hd_rx_bot HD h).
  Defined. (* data: the bottom, which [fo_bottoms_bot] computes *)

  Definition fo_coherent : IsCoherentCategory C
    := coherent_of_fibred fo_regular fo_joins fo_bottoms.

  (** * 2. Universal quantification along any arrow *)

  (** The graph [⟨u, id⟩ : a -> c × a] as a subobject. *)
  Definition sub_graph {a c : C} (u : hom a c) : Subobject (bp_ob (BP c a))
    := Build_Subobject a (graph_mor BP u) (ismonic_graph BP u).

  (** [∀_u S = ∀_π (G_u ⊃ π₂^* S)], Jacobs's [∀i. (u(i) = j ⊃ X_i)]. *)
  Definition fo_forall {a c : C} (u : hom a c) (S : Subobject a) : Subobject c
    := all c a (imp _ (sub_graph u) (sub_pull PB (bp_pr2 (BP c a)) S)).

  Local Notation Hc c := (hd_heyting HD c).

  (** [π₁^* T ≤ G_u ⊃ π₂^* S] iff [π₁^* T ∧ G_u ≤ π₂^* S]. *)
  Lemma fo_forall_meet {a c : C} (u : hom a c) (S : Subobject a) (T : Subobject c)
    : T ≤ fo_forall u S
      <-> sub_meet PB (sub_pull PB (bp_pr1 (BP c a)) T) (sub_graph u)
          ≤ sub_pull PB (bp_pr2 (BP c a)) S.
  Proof.
    refine (iff_compose (hd_all_adj HD _ T) _). split.
    - intro t.
      refine (sub_le_trans _ (hpo_imp_elim (IsHeytingPreorder := Hc _) _ _)).
      refine (hpo_meet_intro (IsHeytingPreorder := Hc _) _ _ _ _ _).
      + exact (sub_le_trans (hpo_meet_l (IsHeytingPreorder := Hc _) _ _) t).
      + exact (hpo_meet_r (IsHeytingPreorder := Hc _) _ _).
    - intro t. exact (hpo_imp_intro (IsHeytingPreorder := Hc _) _ _ _ t).
  Qed.

  Lemma graph_pr1 {a c : C} (u : hom a c) : cat_comp (graph_mor BP u) (bp_pr1 (BP c a)) = u.
  Proof. exact (bp_pair_pr1 (BP c a) u (cat_id a)). Qed.

  Lemma graph_pr2 {a c : C} (u : hom a c)
    : cat_comp (graph_mor BP u) (bp_pr2 (BP c a)) = cat_id a.
  Proof. exact (bp_pair_pr2 (BP c a) u (cat_id a)). Qed.

  Lemma fo_forall_counit {a c : C} (u : hom a c) (S : Subobject a)
    : sub_pull PB u (fo_forall u S) ≤ S.
  Proof.
    set (T := fo_forall u S). set (U := sub_pull PB u T).
    destruct (sub_pull_factor PB u (sub_le_refl U)) as [k1 e1].
    pose (V := Build_Subobject (sub_dom U) (cat_comp (sub_mor U) (graph_mor BP u))
                 (ismonic_comp _ _ (sub_monic U) (ismonic_graph BP u))).
    assert (v1 : V ≤ sub_pull PB (bp_pr1 (BP c a)) T).
    { refine (sub_le_pull PB (bp_pr1 (BP c a)) (U := V) k1 _). cbn.
      rewrite <- assoc, graph_pr1. exact e1. }
    assert (v2 : V ≤ sub_graph u) by exact (sub_mor U; idpath).
    pose proof (sub_le_trans (sub_meet_glb PB v1 v2) (fst (fo_forall_meet u S T) (sub_le_refl T)))
      as v.
    destruct (sub_pull_factor PB _ v) as [k2 e2]. cbn in e2.
    rewrite <- assoc, graph_pr2, id_right in e2.
    exact (k2; e2^).
  Qed.

  Lemma fo_forall_univ {a c : C} (u : hom a c) (S : Subobject a) (T : Subobject c)
    (h : sub_pull PB u T ≤ S) : T ≤ fo_forall u S.
  Proof.
    apply (snd (fo_forall_meet u S T)).
    set (M := sub_meet PB (sub_pull PB (bp_pr1 (BP c a)) T) (sub_graph u)).
    destruct (sub_pull_factor PB _ (sub_meet_l PB _ _ : M ≤ _)) as [k1 e1].
    destruct (sub_meet_r PB _ _ : M ≤ sub_graph u) as [k ek].
    change (cat_comp k (graph_mor BP u) = sub_mor M) in ek.
    pose (K := Build_Subobject (sub_dom M) k
                 (ismonic_cancel _ (graph_mor BP u) (transport IsMonic ek^ (sub_monic M)))).
    assert (kT : K ≤ sub_pull PB u T).
    { refine (sub_le_pull PB u (U := K) k1 _). cbn.
      refine (ap (cat_comp k) (graph_pr1 u)^ @ _). rewrite assoc, ek. exact e1. }
    destruct (sub_le_trans kT h) as [k' e']. cbn in e'.
    refine (sub_le_pull PB _ (U := M) k' _).
    rewrite <- ek, <- assoc, graph_pr2, id_right. exact e'^.
  Qed.

  Definition fo_foralls : SubForalls PB
    := Build_SubForalls C PB (fun a c u S => fo_forall u S)
         (fun a c u S => fo_forall_counit u S) (fun a c u S T => fo_forall_univ u S T).

  (** * 3. A Heyting category *)

  (** Jacobs's Theorem 4.5.5, from a first-order subobject fibration to a
      logos. *)
  Theorem heyting_of_fo : IsHeytingCategory C.
  Proof.
    exact (Build_IsHeytingCategory fo_coherent fo_foralls).
  Defined. (* data: [∀_u], which [heyting_of_sub_hyperdoctrine] computes *)

End Converse.

(** * 4. Examples *)

Example fo_forall_unfold {C : PreCategory} (PB : Pullbacks C)
  (BP : forall a b : C, BinProduct a b)
  {imp : forall c : C, Subobject c -> Subobject c -> Subobject c}
  {all : forall a b : C, Subobject (hd_prod BP a b) -> Subobject a}
  {a c : C} (u : hom a c) (S : Subobject a)
  : @fo_forall C PB BP imp all a c u S
    = all c a (imp _ (sub_graph BP u) (sub_pull PB (bp_pr2 (BP c a)) S)) := idpath.

Example sub_graph_mor {C : PreCategory} (BP : forall a b : C, BinProduct a b) {a c : C}
  (u : hom a c) : sub_mor (sub_graph BP u) = graph_mor BP u := idpath.

Example fo_joins_join {C : PreCategory} (PB : Pullbacks C)
  (BP : forall a b : C, BinProduct a b) {jn : forall c : C, Join (Subobject c)}
  {bt : forall c : C, Bot (Subobject c)}
  {imp : forall c : C, Subobject c -> Subobject c -> Subobject c}
  {ex all : forall a b : C, Subobject (hd_prod BP a b) -> Subobject a}
  {eq : forall a b : C,
      Subobject (hd_prod BP a b) -> Subobject (hd_prod BP (hd_prod BP a b) b)}
  (HD : @IsFoHyperdoctrine C BP (@Subobject C) (fun c => le_subobject)
          (fun c => sub_meet PB) jn (fun c => sub_top c) bt (fun a b f => sub_pull PB f)
          imp ex all eq)
  {c : C} (S T : Subobject c)
  : sub_join (fo_joins PB BP HD) S T = @join _ (jn c) S T := idpath.

Example fo_bottoms_bot {C : PreCategory} (PB : Pullbacks C)
  (BP : forall a b : C, BinProduct a b) {jn : forall c : C, Join (Subobject c)}
  {bt : forall c : C, Bot (Subobject c)}
  {imp : forall c : C, Subobject c -> Subobject c -> Subobject c}
  {ex all : forall a b : C, Subobject (hd_prod BP a b) -> Subobject a}
  {eq : forall a b : C,
      Subobject (hd_prod BP a b) -> Subobject (hd_prod BP (hd_prod BP a b) b)}
  (HD : @IsFoHyperdoctrine C BP (@Subobject C) (fun c => le_subobject)
          (fun c => sub_meet PB) jn (fun c => sub_top c) bt (fun a b f => sub_pull PB f)
          imp ex all eq)
  (c : C) : sb_bot (fo_bottoms PB BP HD) c = @bot _ (bt c) := idpath.

(** A Heyting category's own subobject hyperdoctrine gives it back a
    Heyting structure, whose [∀_u] is [fo_forall]. *)
Example heyting_of_sub_hyperdoctrine {C : PreCategory} (H : IsHeytingCategory C)
  {a c : C} (u : hom a c) (S : Subobject a)
  : sub_forall (hey_foralls
      (heyting_of_fo _ _ (reg_isterminal (coh_regular (hey_coherent H)))
         (sub_hyperdoctrine H))) u S
    = fo_forall _ _ u S := idpath.
