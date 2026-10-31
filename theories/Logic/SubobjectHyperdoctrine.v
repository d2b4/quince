(** The subobject hyperdoctrine of a Heyting category: the predicates
    over an object [c] are its subobjects, ordered by factoring, and
    reindexing is pullback. Over the chosen products of a Heyting
    category ([pbprod_binproduct]), [∃] is the image along the first
    projection, [∀] is [sub_forall] along it, and equality sends [S]
    over [a × b] to its image along the contraction [δ] ([sub_hd_eq]).
    The fibres are Heyting preorders ([isheytingpreorder_subobject]),
    with the implication [S ⊃ T = ∀_m m^*(T)] of
    [Logic/HeytingCategory]; Beck-Chevalley along [s × 1] is that of
    [Logic/ExtensionSquare] and [Logic/HeytingCategory] for the square
    of [s × 1] over [s], and for [δ] it is Beck-Chevalley along the
    square of [δ] over [s × 1], into which the chosen pullback maps
    by its first leg followed by the first projection
    ([sub_diag_beck_chevalley]). Together they make a first-order
    hyperdoctrine ([sub_hyperdoctrine]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.5.5 and its proof, pp. 267-268: the
    subobject fibration of a logos is a first-order fibration, with
    products [∏_u] right adjoint to [u^*], Beck-Chevalley for them,
    and exponents [m₁ ⊃ m₂ = ∏_{m₁} m₁^*(m₂)]; the coproducts and
    equality are those of the regular case, Theorem 4.4.4 (p. 258).
    Jacobs's base has finite products and the fibration is over all
    of it; here the hyperdoctrine is over the chosen binary products
    of the Heyting category's pullbacks and terminal object.

    Contents:
    1. Subobjects as a Heyting preorder
    2. Equality and its Beck-Chevalley square
    3. The subobject hyperdoctrine
    4. Examples

    Layer: Logic.
    Dependencies: Hyperdoctrine, HyperdoctrineLaws, HeytingPreorder,
    HeytingCategory, HSetHeyting, CoherentCategory, RegularCategory,
    ExtensionSquare, FinitePowers, Subobject, SubobjectPullback,
    SubobjectImage, SubobjectExists, SubobjectStable; Categories
    Category, Terminal, BinProduct; Hierarchy Operations, Notations,
    Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable FinitePowers ExtensionSquare RegularCategory CoherentCategory HeytingCategory
  HSetHeyting HeytingPreorder Hyperdoctrine HyperdoctrineLaws.

Local Open Scope hierarchy_scope.

(** * 1. Subobjects as a Heyting preorder *)

Section Fibre.

  Context {C : PreCategory} (H : IsHeytingCategory C).

  Local Notation K := (hey_coherent H).
  Local Notation PB := (reg_pullbacks (coh_regular K)).
  Local Notation J := (coh_joins K).
  Local Notation F := (hey_foralls H).

  Theorem isheytingpreorder_subobject (c : C)
    : @IsHeytingPreorder (Subobject c) _ (sub_meet PB) (sub_join J) (sub_top c) (coh_bot K c)
        (sub_imp F).
  Proof.
    constructor.
    - exact _.
    - exact sub_le_top.
    - exact (sub_meet_l PB).
    - exact (sub_meet_r PB).
    - intros S T U s t. exact (sub_meet_glb PB s t).
    - intro S. exact (sub_bot_le _ _ S).
    - exact (sub_join_l J).
    - exact (sub_join_r J).
    - intros S T U. exact (sub_join_lub J).
    - intros S T U u. apply sub_imp_intro.
      exact (sub_le_trans (sub_meet_glb PB (sub_meet_r PB _ _) (sub_meet_l PB _ _)) u).
    - intros S T.
      exact (sub_le_trans (sub_meet_glb PB (sub_meet_r PB _ _) (sub_meet_l PB _ _))
               (sub_imp_elim F S T)).
  Qed.

End Fibre.

(** * 2. Equality and its Beck-Chevalley square *)

Section Equality.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (IM : Images C).

  Local Notation BP := (pbprod_binproduct tz PB).

  (** [Eq(S) = ∃_δ S]. *)
  Definition sub_hd_eq {a b : C} (S : Subobject (hd_prod BP a b))
    : Subobject (hd_prod BP (hd_prod BP a b) b)
    := sub_exists IM (hd_diag BP a b) S.

  (** The chosen pullback of [δ] along [(s × 1) × 1] maps into the
      square of [δ] over [s × 1] by its first leg and the first
      projection. *)
  Lemma sub_diag_beck_chevalley (st : StableImages PB IM) {c a b : C} (s : hom c a)
    (S : Subobject (hd_prod BP a b))
    : sub_pull PB (hd_times BP b (hd_times BP b s)) (sub_hd_eq S)
      ≤ sub_hd_eq (sub_pull PB (hd_times BP b s) S).
  Proof.
    pose (w := hd_times BP b (hd_times BP b s)).
    pose (u := hd_diag BP a b).
    pose (P := PB _ _ _ w u).
    (* [π₁ p₁ (s × 1) = p₂]: the first leg of [δ] is the identity. *)
    assert (e2 : cat_comp (cat_comp (pb_pr1 P) (hd_pr1 BP)) (hd_times BP b s) = pb_pr2 P).
    { refine (assoc' _ _ _ @ ap (cat_comp _) (hd_times_pr1 BP b _)^ @ assoc _ _ _ @ _).
      refine (ap (fun h => cat_comp h _) (pb_square P) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (bp_pair_pr1 _ _ _) @ id_right _). }
    assert (e3 : cat_comp (pb_pr1 P) (hd_pr2 BP) = cat_comp (pb_pr2 P) (hd_pr2 BP)).
    { refine (ap (cat_comp _) (hd_times_pr2 BP b _)^ @ assoc _ _ _ @ _).
      refine (ap (fun h => cat_comp h _) (pb_square P) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (bp_pair_pr2 _ _ _)). }
    (* [π₁ p₁ δ = p₁]: both coordinates of [p₁] agree on the last two. *)
    assert (e1 : cat_comp (cat_comp (pb_pr1 P) (hd_pr1 BP)) (hd_diag BP c b) = pb_pr1 P).
    { apply (bp_unique (BP _ _)).
      - exact (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr1 _ _ _) @ id_right _).
      - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr2 _ _ _) @ _).
        refine (ap (cat_comp _) (hd_times_pr2 BP b s)^ @ assoc _ _ _ @ _).
        exact (ap (fun h => cat_comp h _) e2 @ e3^). }
    exact (beck_chevalley_map PB IM w u (hd_diag BP c b) (hd_times BP b s) st
             (cat_comp (pb_pr1 P) (hd_pr1 BP)) e1 e2 S).
  Qed.

End Equality.

(** * 3. The subobject hyperdoctrine *)

Section Hyperdoctrine.

  Context {C : PreCategory} (H : IsHeytingCategory C).

  Local Notation K := (hey_coherent H).
  Local Notation R := (coh_regular K).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation J := (coh_joins K).
  Local Notation F := (hey_foralls H).
  Local Notation tz := (reg_isterminal R).
  Local Notation BP := (pbprod_binproduct tz PB).

  (** [∃] and [∀] along the first projection. *)
  Definition sub_hd_ex {a b : C} (S : Subobject (hd_prod BP a b)) : Subobject a
    := sub_exists IM (hd_pr1 BP) S.

  Definition sub_hd_all {a b : C} (S : Subobject (hd_prod BP a b)) : Subobject a
    := sub_forall F (hd_pr1 BP) S.

  (** Jacobs's Theorem 4.5.5, from a Heyting category to its
      hyperdoctrine. *)
  Theorem sub_hyperdoctrine
    : @IsFoHyperdoctrine C BP (@Subobject C) (fun c => le_subobject)
        (fun c => sub_meet PB) (fun c => sub_join J) (fun c => sub_top c) (fun c => coh_bot K c)
        (fun a b f => sub_pull PB f) (fun c => sub_imp F) (@sub_hd_ex) (@sub_hd_all)
        (fun a b => sub_hd_eq tz PB IM).
  Proof.
    snapply Build_IsFoHyperdoctrine.
    - snapply Build_IsIndexedPreorder.
      + intro c. exact _.
      + intros a b f S T. exact (sub_pull_mono PB f).
      + intros c S. exact (fst (sub_pull_id PB S)).
      + intros c S. exact (snd (sub_pull_id PB S)).
      + intros a b c f g S. exact (fst (sub_pull_comp PB f g S)).
      + intros a b c f g S. exact (snd (sub_pull_comp PB f g S)).
    - exact (isheytingpreorder_subobject H).
    - intros a b f. exact (sub_pull_top PB f).
    - intros a b f S T. exact (snd (sub_pull_meet PB f S T)).
    - intros a b f. exact (sub_pull_bot _ _ PB f).
    - intros a b f S T. exact (sub_join_stable J f S T).
    - intros a b f S T. exact (sub_imp_pull F IM (reg_stable R) f S T).
    - intros a b S T. exact (sub_exists_adj PB IM (hd_pr1 BP) S T).
    - intros a b S T. exact (sub_forall_adj F (hd_pr1 BP) S T).
    - intros a b S T. exact (sub_exists_adj PB IM (hd_diag BP a b) S T).
    - intros c a b f S. exact (fst (fext_beck_chevalley tz PB IM b (reg_stable R) f S)).
    - intros c a b f S. exact (snd (fext_forall_beck_chevalley tz PB IM F b (reg_stable R) f S)).
    - intros c a b f S. exact (sub_diag_beck_chevalley tz PB IM (reg_stable R) f S).
  Qed.

End Hyperdoctrine.

(** * 4. Examples *)

Section Examples.

  Context {C : PreCategory} (H : IsHeytingCategory C).

  Local Notation R := (coh_regular (hey_coherent H)).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation tz := (reg_isterminal R).
  Local Notation BP := (pbprod_binproduct tz PB).

  Example sub_hd_ex_unfold {a b : C} (S : Subobject (hd_prod BP a b))
    : sub_hd_ex H S = sub_exists IM (pbpr1 tz PB) S := idpath.

  Example sub_hd_all_unfold {a b : C} (S : Subobject (hd_prod BP a b))
    : sub_hd_all H S = sub_forall (hey_foralls H) (pbpr1 tz PB) S := idpath.

  Example sub_hd_eq_unfold {a b : C} (S : Subobject (hd_prod BP a b))
    : sub_hd_eq tz PB IM S = sub_exists IM (pbpair tz PB (cat_id _) (pbpr2 tz PB)) S := idpath.

  (** Frobenius for equality, from [Logic/HyperdoctrineLaws]:
      [T ∧ Eq(S) ≤ Eq(δ^*T ∧ S)]. *)
  Example sub_hd_eq_frobenius {a b : C} (S : Subobject (hd_prod BP a b))
    (T : Subobject (hd_prod BP (hd_prod BP a b) b))
    : sub_meet PB T (sub_hd_eq tz PB IM S)
      ≤ sub_hd_eq tz PB IM (sub_meet PB (sub_pull PB (hd_diag BP a b) T) S)
    := hd_eq_frobenius (sub_hyperdoctrine H) S T.

End Examples.

(** Over sets, [∀] along the first projection is [hset_forall]. *)
Example hset_sub_hd_all `{Funext} {A B : HSet}
  (S : @Subobject hset_precategory (pbprod_ob isterminal_unit hset_pullbacks A B))
  : sub_hd_all hset_heyting S = hset_forall (pbpr1 isterminal_unit hset_pullbacks) S := idpath.
