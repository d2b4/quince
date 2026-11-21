(** The converse of Jacobs's Theorem 4.5.3: when every [Sub(c)] has a
    least subobject [⊥_c], stable under pullback ([SubBottoms]), the
    domain [0] of [⊥_1] is a strict initial object. An object [a] with
    an arrow [f : a -> 0] has [⊤_a ≤ !_a^*(⊥_1) ≤ ⊥_a]
    ([top_le_of_hom]); applied to the kernel pair of [!_a], whose
    diagonal is then split epi, its two projections agree, so any two
    arrows into [a] are equal ([hom_unique_of_hom]). Then [!_a] is
    monic, [⊥_1 ≤ !_a] gives an arrow [0 -> a] inverse to [f]
    ([bottom_strict]); [!_a^*(⊥_1) -> 0] is an iso, which gives an arrow
    [0 -> a], and two arrows [0 -> a] agree on their pullback, whose
    projections into [0] are isos and equal ([bottom_initial]). With
    stable binary joins as well, the category is coherent
    ([coherent_of_fibred]), and every coherent category has such
    bottoms ([coherent_subbottoms]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.5.3 and the second half of its proof,
    p. 267 (after Freyd and Scedrov, 1.61); the first half is
    [Logic/CoherentCategory]. Jacobs assumes the subobject fibration
    coherent, with fibred finite joins that are distributive; the
    proof uses only a terminal object, pullbacks and the stable bottoms,
    which is what [bottom_strict] and [bottom_initial] take. Jacobs
    shows two arrows [0 -> I] equal through their equaliser; here their
    pullback is used, which a category with pullbacks has. Jacobs's
    [I × I] and diagonal are here the kernel pair of [!_I] and the
    arrow into it from [(id, id)].

    Contents:
    1. Stable bottoms
    2. Arrows into an object with an arrow into 0
    3. A strict initial object
    4. Coherence

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Iso MonicEpi Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback RegularCategory
  CoherentCategory HSetCoherent.

Local Open Scope hierarchy_scope.

(** * 1. Stable bottoms *)

(** A least subobject of every object, stable under pullback: Jacobs's
    fibred initial object of the subobject fibration. *)
Record SubBottoms {C : PreCategory} (PB : Pullbacks C) := {
  sb_bot : forall c : C, Subobject c ;
  sb_bot_le : forall {c : C} (S : Subobject c), sb_bot c ≤ S ;
  sb_bot_stable : forall {c' c : C} (h : hom c' c), sub_pull PB h (sb_bot c) ≤ sb_bot c' }.

Arguments Build_SubBottoms {C PB} sb_bot sb_bot_le sb_bot_stable.
Arguments sb_bot {C PB} _ _.
Arguments sb_bot_le {C PB} _ {c} _.
Arguments sb_bot_stable {C PB} _ {c' c} _.

(** A coherent category has them: [⊥_c] the arrow out of [0]. *)
Definition coherent_subbottoms {C : PreCategory} (K : IsCoherentCategory C)
  : SubBottoms (reg_pullbacks (coh_regular K))
  := Build_SubBottoms (coh_bot K)
       (fun c S => sub_bot_le (coh_isinitial K) (coh_strict K) S)
       (fun c' c h => sub_pull_bot (coh_isinitial K) (coh_strict K) _ h).

Example coherent_subbottoms_bot {C : PreCategory} (K : IsCoherentCategory C) (c : C)
  : sb_bot (coherent_subbottoms K) c = coh_bot K c := idpath.

Section Converse.

  Context {C : PreCategory} (PB : Pullbacks C) {one : C} (tz : IsTerminal one)
    (B : SubBottoms PB).

  (** [0], the domain of [⊥_1]. *)
  Definition bottom_zero : C := sub_dom (sb_bot B one).

  Local Notation zero := bottom_zero.
  Local Notation bang a := (@center _ (tz a)).

  Local Definition bang_eq {a : C} (u v : hom a one) : u = v := @path_contr _ (tz a) u v.

(** * 2. Arrows into an object with an arrow into 0 *)

  (** Jacobs: [f'] with [⊥_a ∘ f' = id], so [⊤_a ≤ ⊥_a ≤ S]. *)
  Definition top_le_of_hom {a : C} (f : hom a zero) (S : Subobject a) : sub_top a ≤ S
    := sub_le_trans
         (sub_le_trans (sub_le_pull PB (bang a) (U := sub_top a) f (bang_eq _ _))
            (sb_bot_stable B (bang a)))
         (sb_bot_le B S).

  (** Jacobs's [δ_I ≅ ⊤]: in the kernel pair of [!_a] the two
      projections agree, so any two arrows into [a] are equal. *)
  Lemma hom_unique_of_hom {a : C} (f : hom a zero) {x : C} (g h : hom x a) : g = h.
  Proof.
    set (K := PB _ _ _ (bang a) (bang a)).
    pose (d := pb_lift K (cat_id a) (cat_id a) idpath).
    assert (d1 : cat_comp d (pb_pr1 K) = cat_id a) by exact (pb_lift_pr1 _ _ _ _).
    assert (d2 : cat_comp d (pb_pr2 K) = cat_id a) by exact (pb_lift_pr2 _ _ _ _).
    assert (md : IsMonic d).
    { intros w u v p.
      exact ((id_right u)^ @ ap (cat_comp u) d1^ @ assoc _ _ _
             @ ap (fun t => cat_comp t (pb_pr1 K)) p
             @ assoc' _ _ _ @ ap (cat_comp v) d1 @ id_right v). }
    pose (s := top_le_of_hom (cat_comp (pb_pr1 K) f) (Build_Subobject a d md)).
    assert (p12 : pb_pr1 K = pb_pr2 K).
    { refine ((id_left _)^ @ ap (fun t => cat_comp t (pb_pr1 K)) s.2^ @ assoc' _ _ _ @ _).
      refine (ap (cat_comp s.1) (d1 @ d2^) @ assoc _ _ _ @ _).
      exact (ap (fun t => cat_comp t (pb_pr2 K)) s.2 @ id_left _). }
    pose (u := pb_lift K g h (bang_eq _ _)).
    exact ((pb_lift_pr1 K g h _)^ @ ap (cat_comp u) p12 @ pb_lift_pr2 K g h _).
  Qed.

(** * 3. A strict initial object *)

  (** Jacobs: [!_a] is monic, so [⊥_1 ≤ !_a], an inverse of [f]. *)
  Definition bottom_strict (a : C) (f : hom a zero) : IsIso f.
  Proof.
    pose (ma := Build_Subobject a (bang a) (fun x g h _ => hom_unique_of_hom f g h)).
    pose (k := (sb_bot_le B ma).1).
    exact (Build_IsIso C a zero f k (hom_unique_of_hom f _ _)
             (hom_unique_of_hom (cat_id zero) _ _)).
  Defined. (* data: the inverse is computed with *)

  (** Two arrows [0 -> a] agree on their pullback, whose first
      projection into [0] is an iso. *)
  Lemma bottom_hom_unique {a : C} (g1 g2 : hom zero a) : g1 = g2.
  Proof.
    set (Q := PB _ _ _ g1 g2).
    pose (i := bottom_strict _ (pb_pr1 Q)).
    assert (p12 : pb_pr1 Q = pb_pr2 Q) by exact (hom_unique_of_hom (cat_id zero) _ _).
    refine ((id_left g1)^ @ ap (fun t => cat_comp t g1) (iso_retr i)^ @ assoc' _ _ _ @ _).
    refine (ap (cat_comp (iso_inv i)) (pb_square Q) @ _).
    refine (ap (fun t => cat_comp (iso_inv i) (cat_comp t g2)) p12^ @ assoc _ _ _ @ _).
    exact (ap (fun t => cat_comp t g2) (iso_retr i) @ id_left g2).
  Qed.

  (** Jacobs: [!_a^*(⊥_1) -> 0] is an iso, so [0 -> !_a^*(⊥_1) -> a]. *)
  Definition bottom_to (a : C) : hom zero a
    := cat_comp (iso_inv (bottom_strict _ (pb_pr2 (PB _ _ _ (bang a) (sub_mor (sb_bot B one))))))
         (pb_pr1 (PB _ _ _ (bang a) (sub_mor (sb_bot B one)))).

  Definition bottom_initial : IsInitial zero
    := fun a => Build_Contr _ (bottom_to a) (bottom_hom_unique _).

End Converse.

Example bottom_zero_unfold {C : PreCategory} (PB : Pullbacks C) {one : C} (tz : IsTerminal one)
  (B : SubBottoms PB) : @bottom_zero C PB one B = sub_dom (sb_bot B one) := idpath.

Example bottom_strict_inv {C : PreCategory} (PB : Pullbacks C) {one : C} (tz : IsTerminal one)
  (B : SubBottoms PB) (a : C) (f : hom a (@bottom_zero C PB one B))
  : iso_inv (bottom_strict PB tz B a f) = (sb_bot_le B (Build_Subobject a (@center _ (tz a))
      (fun x g h _ => hom_unique_of_hom PB tz B f g h))).1 := idpath.

Example bottom_initial_center {C : PreCategory} (PB : Pullbacks C) {one : C} (tz : IsTerminal one)
  (B : SubBottoms PB) (a : C) : @center _ (bottom_initial PB tz B a) = bottom_to PB tz B a
  := idpath.

(** * 4. Coherence *)

(** Jacobs's Theorem 4.5.3, from right to left: a regular category
    whose subobjects have stable bottoms and stable binary joins is
    coherent, with [0] the domain of [⊥_1]. *)
Definition coherent_of_fibred {C : PreCategory} (R : IsRegular C)
  (J : SubJoins (reg_pullbacks R)) (B : SubBottoms (reg_pullbacks R)) : IsCoherentCategory C
  := Build_IsCoherentCategory R J (@bottom_zero C _ (reg_terminal R) B)
       (bottom_initial _ (reg_isterminal R) B) (bottom_strict _ (reg_isterminal R) B).

Example coherent_of_fibred_initial {C : PreCategory} (R : IsRegular C)
  (J : SubJoins (reg_pullbacks R)) (B : SubBottoms (reg_pullbacks R))
  : coh_initial (coherent_of_fibred R J B) = sub_dom (sb_bot B (reg_terminal R)) := idpath.

(** In sets: the initial object recovered from the bottoms of the
    coherent structure is the empty set again. *)
Example hset_coherent_of_fibred_initial `{Funext}
  : coh_initial (coherent_of_fibred hset_regular hset_sub_joins
                   (coherent_subbottoms hset_coherent))
    = empty_hset := idpath.
