(** Coherent categories: a regular category with binary joins of
    subobjects, stable under pullback ([SubJoins]), and a strict
    initial object, one every arrow into which is an iso
    ([IsCoherentCategory]). Into a strict initial object [0] there is at most
    one arrow from any object, and an object with an arrow into [0] has
    at most one arrow to any other ([strict_initial_of_hom]); so the
    unique arrow [0 -> c] is monic, the bottom subobject [⊥_c]
    ([sub_bot], [sub_bot_le]), and [h^*(⊥_c) ≤ ⊥_c'] ([sub_pull_bot]).
    [∃_u], a left adjoint, preserves joins ([sub_exists_join]); since
    [S ∧ T] is [∃_n n^*(T)] for the monic [n] of [S], meets distribute
    over joins ([sub_meet_join_distr]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.5.1 and the first half of the proof
    of Theorem 4.5.3, pp. 266-267. Jacobs's joins are those of the
    posets [Sub(I)]; here the subobjects form a preorder, and a join is
    a least upper bound in it, chosen with the structure, as the
    pullbacks and images of [IsRegular] are.

    Contents:
    1. Strict initial objects
    2. Coherent categories
    3. Distributivity
    4. Examples

    Layer: Logic.
    Dependencies: Subobject, SubobjectImage, SubobjectPullback,
    SubobjectExists, RegularCategory; Categories Category, Iso,
    MonicEpi, Terminal; Hierarchy Notations, Orders; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations Orders.
From Quince.Categories Require Import Category Iso MonicEpi Terminal.
From Quince.Logic Require Import Subobject SubobjectImage SubobjectPullback SubobjectExists
  RegularCategory.

Local Open Scope hierarchy_scope.

(** * 1. Strict initial objects *)

Section Strict.

  Context {C : PreCategory} {z : C} (hz : IsInitial z)
    (sz : forall (a : C) (f : hom a z), IsIso f).

  (** An object with an arrow into [0] is initial: [g = f f⁻¹ g]. *)
  Lemma strict_initial_of_hom {a : C} (f : hom a z) {b : C} (g h : hom a b) : g = h.
  Proof.
    refine ((id_left g)^ @ _ @ id_left h).
    refine (ap (fun w => cat_comp w g) (iso_sect (sz _ f))^ @ _
            @ ap (fun w => cat_comp w h) (iso_sect (sz _ f))).
    refine (assoc' _ _ _ @ _ @ assoc _ _ _).
    apply ap. exact (@path_contr _ (hz b) _ _).
  Qed.

  Lemma strict_hom_eq {a : C} (f g : hom a z) : f = g.
  Proof. exact (strict_initial_of_hom f f g). Qed.

  (** [⊥_c]: the unique arrow [0 -> c], monic. *)
  Definition sub_bot (c : C) : Subobject c
    := Build_Subobject z (@center _ (hz c)) (fun _ g h _ => strict_hom_eq g h).

  Definition sub_bot_le {c : C} (S : Subobject c) : sub_bot c ≤ S
    := (@center _ (hz (sub_dom S)); @path_contr _ (hz c) _ _).

  Context (PB : Pullbacks C).

  (** [h^*(⊥_c)] has an arrow into [0], so it is [⊥_c']. *)
  Lemma sub_pull_bot {c' c : C} (h : hom c' c) : sub_pull PB h (sub_bot c) ≤ sub_bot c'.
  Proof.
    exists (pb_pr2 (PB _ _ _ h (sub_mor (sub_bot c)))).
    exact (strict_initial_of_hom (pb_pr2 (PB _ _ _ h (sub_mor (sub_bot c)))) _ _).
  Qed.

End Strict.

(** * 2. Coherent categories *)

(** Binary joins of subobjects, stable under pullback. *)
Record SubJoins {C : PreCategory} (PB : Pullbacks C) := {
  sub_join : forall {c : C}, Subobject c -> Subobject c -> Subobject c ;
  sub_join_l : forall {c : C} (S T : Subobject c), S ≤ sub_join S T ;
  sub_join_r : forall {c : C} (S T : Subobject c), T ≤ sub_join S T ;
  sub_join_lub : forall {c : C} {S T U : Subobject c}, S ≤ U -> T ≤ U -> sub_join S T ≤ U ;
  sub_join_stable : forall {c' c : C} (h : hom c' c) (S T : Subobject c),
    sub_pull PB h (sub_join S T) ≤ sub_join (sub_pull PB h S) (sub_pull PB h T) }.

Arguments sub_join {C PB} _ {c} _ _.
Arguments sub_join_l {C PB} _ {c} _ _.
Arguments sub_join_r {C PB} _ {c} _ _.
Arguments sub_join_lub {C PB} _ {c S T U} _ _.
Arguments sub_join_stable {C PB} _ {c' c} _ _ _.

(** Jacobs's Definition 4.5.1. *)
Record IsCoherentCategory (C : PreCategory) := {
  coh_regular : IsRegular C ;
  coh_joins : SubJoins (reg_pullbacks coh_regular) ;
  coh_initial : C ;
  coh_isinitial : IsInitial coh_initial ;
  coh_strict : forall (a : C) (f : hom a coh_initial), IsIso f }.

Arguments Build_IsCoherentCategory {C} coh_regular coh_joins coh_initial coh_isinitial coh_strict.
Arguments coh_regular {C} _.
Arguments coh_joins {C} _.
Arguments coh_initial {C} _.
Arguments coh_isinitial {C} _.
Arguments coh_strict {C} _ _ _.

Section Coherent.

  Context {C : PreCategory} (K : IsCoherentCategory C).

  Local Notation PB := (reg_pullbacks (coh_regular K)).
  Local Notation IM := (reg_images (coh_regular K)).
  Local Notation J := (coh_joins K).

  Definition coh_bot (c : C) : Subobject c := sub_bot (coh_isinitial K) (coh_strict K) c.

  Lemma sub_join_lub_iff {c : C} (S T U : Subobject c)
    : sub_join J S T ≤ U <-> (S ≤ U) * (T ≤ U).
  Proof.
    split.
    - intro j. exact (sub_le_trans (sub_join_l J S T) j, sub_le_trans (sub_join_r J S T) j).
    - intros [s t]. exact (sub_join_lub J s t).
  Qed.

  Lemma sub_join_mono {c : C} {S S' T T' : Subobject c} (s : S ≤ S') (t : T ≤ T')
    : sub_join J S T ≤ sub_join J S' T'.
  Proof.
    exact (sub_join_lub J (sub_le_trans s (sub_join_l J _ _)) (sub_le_trans t (sub_join_r J _ _))).
  Qed.

  (** The other half of stability holds in any preorder. *)
  Lemma sub_pull_join {c' c : C} (h : hom c' c) (S T : Subobject c)
    : sub_join J (sub_pull PB h S) (sub_pull PB h T) ≤ sub_pull PB h (sub_join J S T).
  Proof.
    exact (sub_join_lub J (sub_pull_mono PB h (sub_join_l J S T))
             (sub_pull_mono PB h (sub_join_r J S T))).
  Qed.

(** * 3. Distributivity *)

  (** [∃_u], left adjoint to [u^*], preserves joins. *)
  Lemma sub_exists_join {a c : C} (u : hom a c) (S T : Subobject a)
    : sub_exists IM u (sub_join J S T) ≤ sub_join J (sub_exists IM u S) (sub_exists IM u T).
  Proof.
    apply (snd (sub_exists_adj PB IM u _ _)).
    apply (sub_join_lub J).
    - exact (sub_le_trans (sub_exists_unit PB IM u S) (sub_pull_mono PB u (sub_join_l J _ _))).
    - exact (sub_le_trans (sub_exists_unit PB IM u T) (sub_pull_mono PB u (sub_join_r J _ _))).
  Qed.

  (** Jacobs, proof of Theorem 4.5.3: [S ∧ (T ∨ U) = ∃_n n^*(T ∨ U)
      = ∃_n (n^* T ∨ n^* U) = ∃_n n^* T ∨ ∃_n n^* U = (S ∧ T) ∨ (S ∧ U)]. *)
  Theorem sub_meet_join_distr {c : C} (S T U : Subobject c)
    : sub_meet PB S (sub_join J T U) ≤ sub_join J (sub_meet PB S T) (sub_meet PB S U).
  Proof.
    pose (n := sub_mor S).
    refine (sub_le_trans (snd (sub_exists_monic IM n (sub_monic S) (sub_pull PB n (sub_join J T U)))) _).
    refine (sub_le_trans (sub_exists_mono IM n (sub_join_stable J n T U)) _).
    refine (sub_le_trans (sub_exists_join n _ _) _).
    exact (sub_join_mono (fst (sub_exists_monic IM n (sub_monic S) _))
             (fst (sub_exists_monic IM n (sub_monic S) _))).
  Qed.

  Lemma sub_meet_join_distr_inv {c : C} (S T U : Subobject c)
    : sub_join J (sub_meet PB S T) (sub_meet PB S U) ≤ sub_meet PB S (sub_join J T U).
  Proof.
    exact (sub_join_lub J (sub_meet_mono PB (sub_le_refl S) (sub_join_l J T U))
             (sub_meet_mono PB (sub_le_refl S) (sub_join_r J T U))).
  Qed.

End Coherent.

(** * 4. Examples *)

(** [⊥_c]'s domain is the initial object. *)
Example coh_bot_dom {C : PreCategory} (K : IsCoherentCategory C) (c : C)
  : sub_dom (coh_bot K c) = coh_initial K := idpath.

(** [⊥_c]'s monic is the arrow out of the initial object. *)
Example coh_bot_mor {C : PreCategory} (K : IsCoherentCategory C) (c : C)
  : sub_mor (coh_bot K c) = @center _ (coh_isinitial K c) := idpath.

(** [⊥_c ≤ S] by the arrow [0 -> dom S]. *)
Example sub_bot_le_mor {C : PreCategory} (K : IsCoherentCategory C) {c : C} (S : Subobject c)
  : (sub_bot_le (coh_isinitial K) (coh_strict K) S).1 = @center _ (coh_isinitial K (sub_dom S))
  := idpath.
