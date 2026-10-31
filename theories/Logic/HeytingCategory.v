(** Heyting categories: a coherent category in which every pullback
    map [u^* : Sub(c) -> Sub(a)] has a right adjoint [∀_u]
    ([SubForalls], [IsHeytingCategory]). One direction of
    Beck-Chevalley for [∀] holds for any commuting square
    ([forall_square_le]); the other moves onto a square into which the
    chosen pullback maps over both legs ([forall_beck_chevalley_map]),
    through Beck-Chevalley for [∃] on the transposed square, and so
    holds along the square of [h × 1] over [h]
    ([fext_forall_beck_chevalley]). Implication is
    [S ⊃ T = ∀_m m^*(T)] for the monic [m] of [S] ([sub_imp]), right
    adjoint to [S ∧ -] ([sub_imp_adj]), and stable under pullback
    ([sub_pull_imp], [sub_imp_pull]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.5.4 and the proof of Theorem 4.5.5,
    pp. 267-268. Jacobs's [Π_u] is a right adjoint between the posets
    [Sub(J)] and [Sub(I)]; here it is chosen with the structure, as the
    joins of [IsCoherentCategory] are, and is a right adjoint between
    preorders.

    Contents:
    1. Universal quantification
    2. Beck-Chevalley
    3. Implication
    4. Examples

    Layer: Logic.
    Dependencies: CoherentCategory, RegularCategory, ExtensionSquare,
    FinitePowers, Subobject, SubobjectPullback, SubobjectImage,
    SubobjectExists, SubobjectStable; Categories Category, Terminal;
    Hierarchy Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations Orders.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable FinitePowers ExtensionSquare RegularCategory CoherentCategory.

Local Open Scope hierarchy_scope.

(** * 1. Universal quantification *)

(** [∀_u], right adjoint to [u^*]: a counit [u^*(∀_u S) ≤ S] and the
    transpose of [u^*T ≤ S]. *)
Record SubForalls {C : PreCategory} (PB : Pullbacks C) := {
  sub_forall : forall {a c : C}, hom a c -> Subobject a -> Subobject c ;
  sub_forall_counit : forall {a c : C} (u : hom a c) (S : Subobject a),
    sub_pull PB u (sub_forall u S) ≤ S ;
  sub_forall_univ : forall {a c : C} (u : hom a c) {S : Subobject a} {T : Subobject c},
    sub_pull PB u T ≤ S -> T ≤ sub_forall u S }.

Arguments sub_forall {C PB} _ {a c} _ _.
Arguments sub_forall_counit {C PB} _ {a c} _ _.
Arguments sub_forall_univ {C PB} _ {a c} _ {S T} _.

(** Jacobs's Definition 4.5.4, a logos. *)
Record IsHeytingCategory (C : PreCategory) := {
  hey_coherent : IsCoherentCategory C ;
  hey_foralls : SubForalls (reg_pullbacks (coh_regular hey_coherent)) }.

Arguments Build_IsHeytingCategory {C} hey_coherent hey_foralls.
Arguments hey_coherent {C} _.
Arguments hey_foralls {C} _.

Section Forall.

  Context {C : PreCategory} {PB : Pullbacks C} (F : SubForalls PB).

  Lemma sub_forall_adj {a c : C} (u : hom a c) (S : Subobject a) (T : Subobject c)
    : T ≤ sub_forall F u S <-> sub_pull PB u T ≤ S.
  Proof.
    split.
    - intro t. exact (sub_le_trans (sub_pull_mono PB u t) (sub_forall_counit F u S)).
    - exact (sub_forall_univ F u).
  Qed.

  Lemma sub_forall_mono {a c : C} (u : hom a c) {S S' : Subobject a}
    : S ≤ S' -> sub_forall F u S ≤ sub_forall F u S'.
  Proof.
    intro s. exact (sub_forall_univ F u (sub_le_trans (sub_forall_counit F u S) s)).
  Qed.

  Lemma sub_forall_top {a c : C} (u : hom a c) : sub_top c ≤ sub_forall F u (sub_top a).
  Proof. exact (sub_forall_univ F u (sub_le_top _)). Qed.

  Lemma sub_forall_meet {a c : C} (u : hom a c) (S T : Subobject a)
    : sub_meet PB (sub_forall F u S) (sub_forall F u T) ≤ sub_forall F u (sub_meet PB S T).
  Proof.
    apply (sub_forall_univ F u).
    refine (sub_le_trans (fst (sub_pull_meet PB u _ _)) _).
    exact (sub_meet_mono PB (sub_forall_counit F u S) (sub_forall_counit F u T)).
  Qed.

  (** [T ≤ ∀_u u^*(T)]. *)
  Lemma sub_forall_unit {a c : C} (u : hom a c) (T : Subobject c)
    : T ≤ sub_forall F u (sub_pull PB u T).
  Proof. exact (sub_forall_univ F u (sub_le_refl _)). Qed.

End Forall.

(** * 2. Beck-Chevalley *)

Section Square.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C) (F : SubForalls PB)
    {l i j q : C} (w : hom l j) (u : hom i j) (q1 : hom q l) (q2 : hom q i).

  (** [q1^*(w^*(∀_u S)) ≤ q2^*(u^*(∀_u S)) ≤ q2^* S]. *)
  Lemma forall_square_le (sq : cat_comp q1 w = cat_comp q2 u) (S : Subobject i)
    : sub_pull PB w (sub_forall F u S) ≤ sub_forall F q1 (sub_pull PB q2 S).
  Proof.
    apply (sub_forall_univ F q1).
    refine (sub_le_trans (snd (sub_pull_comp PB q1 w _)) _).
    refine (sub_le_trans (sub_pull_path PB sq _) _).
    refine (sub_le_trans (fst (sub_pull_comp PB q2 u _)) _).
    exact (sub_pull_mono PB q2 (sub_forall_counit F u S)).
  Qed.

  (** The other, under stability: transposed, it is
      [u^*(∃_w Y) ≤ S] for [Y = ∀_{q1} q2^*(S)]; Beck-Chevalley for [∃]
      along the chosen pullback [P] of [w] along [u] moves it to
      [p_2^*(Y) ≤ p_1^*(S)], which holds through [P -> q]. *)
  Lemma forall_beck_chevalley_map (st : StableImages PB IM)
    (k : hom (pb_ob (PB _ _ _ w u)) q) (e1 : cat_comp k q1 = pb_pr1 (PB _ _ _ w u))
    (e2 : cat_comp k q2 = pb_pr2 (PB _ _ _ w u)) (S : Subobject i)
    : sub_forall F q1 (sub_pull PB q2 S) ≤ sub_pull PB w (sub_forall F u S).
  Proof.
    pose (Y := sub_forall F q1 (sub_pull PB q2 S)).
    pose (P := PB _ _ _ u w).
    pose (s := pb_lift (PB _ _ _ w u) (pb_pr2 P) (pb_pr1 P) (pb_square P)^).
    apply (fst (sub_exists_adj PB IM w Y _)).
    apply (sub_forall_univ F u).
    refine (sub_le_trans (beck_chevalley PB IM u w st Y) _).
    apply (snd (sub_exists_adj PB IM (pb_pr1 P) _ _)).
    pose (k' := cat_comp s k).
    assert (f1 : cat_comp k' q1 = pb_pr2 P).
    { exact (assoc' _ _ _ @ ap (cat_comp s) e1 @ pb_lift_pr1 _ _ _ _). }
    assert (f2 : cat_comp k' q2 = pb_pr1 P).
    { exact (assoc' _ _ _ @ ap (cat_comp s) e2 @ pb_lift_pr2 _ _ _ _). }
    refine (sub_le_trans (sub_pull_path PB f1^ _) _).
    refine (sub_le_trans (fst (sub_pull_comp PB k' q1 _)) _).
    refine (sub_le_trans (sub_pull_mono PB k' (sub_forall_counit F q1 _)) _).
    refine (sub_le_trans (snd (sub_pull_comp PB k' q2 _)) _).
    exact (sub_pull_path PB f2 _).
  Qed.

End Square.

(** Along the square of [h × 1] over [h]. *)
Lemma fext_forall_beck_chevalley {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (IM : Images C) (F : SubForalls PB) (X : C) (st : StableImages PB IM)
  {c d : C} (h : hom c d) (S : Subobject (pbprod_ob tz PB d X))
  : (sub_pull PB h (sub_forall F (pbpr1 tz PB) S)
       ≤ sub_forall F (pbpr1 tz PB) (sub_pull PB (fext tz PB X h) S))
    * (sub_forall F (pbpr1 tz PB) (sub_pull PB (fext tz PB X h) S)
       ≤ sub_pull PB h (sub_forall F (pbpr1 tz PB) S)).
Proof.
  split.
  - exact (forall_square_le PB F h (pbpr1 tz PB) (pbpr1 tz PB) (fext tz PB X h)
             (fext_pr1 tz PB X h)^ S).
  - pose (P := PB _ _ _ h (pbpr1 tz PB : hom (pbprod_ob tz PB d X) d)).
    refine (forall_beck_chevalley_map PB IM F h (pbpr1 tz PB) (pbpr1 tz PB) (fext tz PB X h) st
              (pbpair tz PB (pb_pr1 P) (cat_comp (pb_pr2 P) (pbpr2 tz PB)))
              (pbpair_pr1 tz PB _ _) _ S).
    apply pbprod_hom_unique.
    + refine (assoc' _ _ _ @ ap (cat_comp _) (fext_pr1 tz PB X h) @ assoc _ _ _ @ _).
      exact (ap (fun x => cat_comp x h) (pbpair_pr1 tz PB _ _) @ pb_square P).
    + exact (assoc' _ _ _ @ ap (cat_comp _) (fext_pr2 tz PB X h) @ pbpair_pr2 tz PB _ _).
Qed.

(** * 3. Implication *)

Section Implication.

  Context {C : PreCategory} {PB : Pullbacks C} (F : SubForalls PB).

  (** Jacobs, proof of Theorem 4.5.5: [S ⊃ T = ∀_m m^*(T)]. *)
  Definition sub_imp {c : C} (S T : Subobject c) : Subobject c
    := sub_forall F (sub_mor S) (sub_pull PB (sub_mor S) T).

  (** [U ≤ S ⊃ T] iff [m^*(U) ≤ m^*(T)] iff [∃_m m^*(U) = S ∧ U ≤ T]. *)
  Lemma sub_imp_adj {c : C} (S T U : Subobject c)
    : U ≤ sub_imp S T <-> sub_meet PB S U ≤ T.
  Proof.
    refine (iff_compose (sub_forall_adj F (sub_mor S) _ U) _).
    split.
    - intro v. destruct (sub_pull_factor PB (sub_mor S) v) as [k p].
      exact (k; p^).
    - intros [k p]. exact (sub_le_pull PB (sub_mor S) (U := sub_pull PB (sub_mor S) U) k p^).
  Qed.

  Lemma sub_imp_intro {c : C} {S T U : Subobject c}
    : sub_meet PB S U ≤ T -> U ≤ sub_imp S T.
  Proof. exact (snd (sub_imp_adj S T U)). Qed.

  (** Modus ponens. *)
  Lemma sub_imp_elim {c : C} (S T : Subobject c) : sub_meet PB S (sub_imp S T) ≤ T.
  Proof. exact (fst (sub_imp_adj S T _) (sub_le_refl _)). Qed.

  Lemma sub_imp_mono {c : C} {S S' T T' : Subobject c} (s : S' ≤ S) (t : T ≤ T')
    : sub_imp S T ≤ sub_imp S' T'.
  Proof.
    apply sub_imp_intro.
    refine (sub_le_trans _ t).
    refine (sub_le_trans _ (sub_imp_elim S T)).
    exact (sub_meet_mono PB s (sub_le_refl _)).
  Qed.

  (** [h^*(S ⊃ T) ≤ h^*S ⊃ h^*T], since [h^*] preserves meets. *)
  Lemma sub_pull_imp {c' c : C} (h : hom c' c) (S T : Subobject c)
    : sub_pull PB h (sub_imp S T) ≤ sub_imp (sub_pull PB h S) (sub_pull PB h T).
  Proof.
    apply sub_imp_intro.
    refine (sub_le_trans (snd (sub_pull_meet PB h _ _)) _).
    exact (sub_pull_mono PB h (sub_imp_elim S T)).
  Qed.

  (** And back, by Beck-Chevalley along the chosen pullback of [S]'s
      monic: the monic of [h^*S] is its first leg. *)
  Lemma sub_imp_pull (IM : Images C) (st : StableImages PB IM) {c' c : C} (h : hom c' c)
    (S T : Subobject c)
    : sub_imp (sub_pull PB h S) (sub_pull PB h T) ≤ sub_pull PB h (sub_imp S T).
  Proof.
    pose (P := PB _ _ _ h (sub_mor S)).
    refine (sub_le_trans _ (forall_beck_chevalley_map PB IM F h (sub_mor S) (pb_pr1 P) (pb_pr2 P)
                              st (cat_id _) (id_left _) (id_left _) _)).
    apply (sub_forall_mono F).
    refine (sub_le_trans (snd (sub_pull_comp PB (pb_pr1 P) h T)) _).
    refine (sub_le_trans (sub_pull_path PB (pb_square P) _) _).
    exact (fst (sub_pull_comp PB (pb_pr2 P) (sub_mor S) T)).
  Qed.

End Implication.

(** * 4. Examples *)

(** [S ⊃ T] unfolds to [∀_m m^*(T)]. *)
Example sub_imp_unfold {C : PreCategory} {PB : Pullbacks C} (F : SubForalls PB) {c : C}
  (S T : Subobject c)
  : sub_imp F S T = sub_forall F (sub_mor S) (sub_pull PB (sub_mor S) T) := idpath.

(** A Heyting category's pullbacks are those of its regular structure. *)
Example hey_pullbacks {C : PreCategory} (H : IsHeytingCategory C)
  : SubForalls (reg_pullbacks (coh_regular (hey_coherent H))) := hey_foralls H.
