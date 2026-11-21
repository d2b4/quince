(** Subobjects of an object, ordered, and their meets. A subobject of
    [c] is represented by a monic [m : a -> c]; [S ≤ T] when [S]'s
    monic factors through [T]'s. The factorisation is unique, because
    [T]'s morphism is monic, so [≤] is a proposition and the
    subobjects of [c] form a preorder ([subobject_preorder]). Two
    subobjects below each other have isomorphic domains
    ([sub_equiv_iso]): the preorder is the poset of subobjects before
    the quotient by isomorphism. The identity is the greatest
    subobject. Given chosen pullbacks, the pullback of two monics into
    [c], composed with either, is their greatest lower bound
    ([sub_meet]).

    Translated from UniMath CategoryTheory.Subobjects
    ([Subobjectscategory_ob], [monorel], [isrefl_monorel],
    [istrans_monorel]), by Tomi Pannila and Anders Mörtberg, into the
    Coq-HoTT foundation; the relation is the factorisation itself
    rather than its truncation, and the subobjects are kept as a
    preorder of monics rather than quotiented to a set. [sub_equiv_iso]
    runs opposite to [make_z_iso_in_Subobjectscategory], which makes
    an isomorphism of subobjects from an isomorphism of domains
    commuting with the monics; here two morphisms of the preorder give
    that isomorphism of domains, and [Logic/SubobjectIso] proves the
    converse. The pullback interface and the meets are
    original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 1.3, "Monos and subobjects" (p. 43): the
    preorder [⊑] of monos over [I], [m ⊑ n] when [n ∘ f = m] for a
    necessarily unique [f], and its poset reflection [Sub(I)], the
    subsets of [I] in Sets; and p. 184: with finite limits each
    [Sub(I)] has finite meets [∧] and [⊤].

    Contents:
    1. Subobjects and their order
    2. Equivalent subobjects have isomorphic domains
    3. The greatest subobject
    4. Chosen pullbacks
    5. Meets

    Layer: Logic.

    Provenance: UniMath; module UniMath.CategoryTheory.Subobjects (sections 1,
    2); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 391 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderStructures.
From Quince.Categories Require Import Category Iso MonicEpi Equalizer LimitMonic.
Local Open Scope hierarchy_scope.

(** * 1. Subobjects and their order *)

Record Subobject {C : PreCategory} (c : C) := {
  sub_dom : C ;
  sub_mor : hom sub_dom c ;
  sub_monic : IsMonic sub_mor }.

Arguments Build_Subobject {C c} sub_dom sub_mor sub_monic.
Arguments sub_dom {C c} _.
Arguments sub_mor {C c} _.
Arguments sub_monic {C c} _.

Section Order.

  Context {C : PreCategory} {c : C}.

  (** [S ≤ T]: [S]'s monic factors through [T]'s. *)
  Definition sub_le (S T : Subobject c) : Type
    := {k : hom (sub_dom S) (sub_dom T) & cat_comp k (sub_mor T) = sub_mor S}.

  Global Instance ishprop_sub_le (S T : Subobject c) : IsHProp (sub_le S T).
  Proof.
    apply hprop_allpath. intros [k p] [l q].
    srapply path_sigma_hprop. exact (sub_monic T _ k l (p @ q^)).
  Qed.

  Global Instance le_subobject : Le (Subobject c) := sub_le.

  Definition sub_le_refl (S : Subobject c) : S ≤ S := (cat_id _; id_left _).

  Definition sub_le_trans {S T U : Subobject c} : S ≤ T -> T ≤ U -> S ≤ U
    := fun st tu => (cat_comp st.1 tu.1; assoc' _ _ _ @ ap (cat_comp st.1) tu.2 @ st.2).

  Global Instance ispreorder_subobject : IsPreOrder (Subobject c).
  Proof.
    split.
    - exact ishprop_sub_le.
    - exact sub_le_refl.
    - intros S T U. exact sub_le_trans.
  Qed.

  (** The subobjects of [c], as a preorder. *)
  Definition subobject_preorder : Preorder := Build_Preorder (Subobject c) _ _.

End Order.

Arguments subobject_preorder {C} c.

Example sub_le_refl_mor {C : PreCategory} {c : C} (S : Subobject c)
  : (sub_le_refl S).1 = cat_id (sub_dom S) := idpath.

Example sub_le_trans_mor {C : PreCategory} {c : C} {S T U : Subobject c}
  (st : S ≤ T) (tu : T ≤ U) : (sub_le_trans st tu).1 = cat_comp st.1 tu.1 := idpath.

Example subobject_preorder_carrier {C : PreCategory} (c : C)
  : subobject_preorder c = Subobject c :> Type := idpath.

(** * 2. Equivalent subobjects have isomorphic domains *)

Section Equiv.

  Context {C : PreCategory} {c : C}.

  (** The two factorisations are inverse, since the monics cancel. *)
  Definition sub_equiv_iso {S T : Subobject c} (st : S ≤ T) (ts : T ≤ S)
    : {i : Iso (sub_dom S) (sub_dom T) & cat_comp (iso_mor i) (sub_mor T) = sub_mor S}.
  Proof.
    snrefine ({| iso_mor := st.1 ; iso_is_iso := {| iso_inv := ts.1 |} |}; st.2).
    - apply (sub_monic S).
      exact (assoc' _ _ _ @ ap (cat_comp st.1) ts.2 @ st.2 @ (id_left _)^).
    - apply (sub_monic T).
      exact (assoc' _ _ _ @ ap (cat_comp ts.1) st.2 @ ts.2 @ (id_left _)^).
  Defined. (* data: the isomorphism is computed with *)

End Equiv.

Example sub_equiv_iso_mor {C : PreCategory} {c : C} {S T : Subobject c}
  (st : S ≤ T) (ts : T ≤ S) : iso_mor (sub_equiv_iso st ts).1 = st.1 := idpath.

(** * 3. The greatest subobject *)

Definition sub_top {C : PreCategory} (c : C) : Subobject c
  := Build_Subobject c (cat_id c) (ismonic_id c).

Definition sub_le_top {C : PreCategory} {c : C} (S : Subobject c) : S ≤ sub_top c
  := (sub_mor S; id_right _).

Example sub_top_mor {C : PreCategory} (c : C) : sub_mor (sub_top c) = cat_id c := idpath.

Example sub_le_top_mor {C : PreCategory} {c : C} (S : Subobject c)
  : (sub_le_top S).1 = sub_mor S := idpath.

(** * 4. Chosen pullbacks *)

Record PullbackOf {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c) := {
  pb_ob : C ;
  pb_pr1 : hom pb_ob a ;
  pb_pr2 : hom pb_ob b ;
  pb_ispullback : IsPullback f g pb_pr1 pb_pr2 }.

Arguments Build_PullbackOf {C a b c f g} pb_ob pb_pr1 pb_pr2 pb_ispullback.
Arguments pb_ob {C a b c f g} _.
Arguments pb_pr1 {C a b c f g} _.
Arguments pb_pr2 {C a b c f g} _.
Arguments pb_ispullback {C a b c f g} _.

(** A choice of a pullback of every cospan. *)
Definition Pullbacks (C : PreCategory) : Type
  := forall (a b c : C) (f : hom a c) (g : hom b c), PullbackOf f g.

Section PullbackLaws.

  Context {C : PreCategory} {a b c : C} {f : hom a c} {g : hom b c} (P : PullbackOf f g).

  Definition pb_square : cat_comp (pb_pr1 P) f = cat_comp (pb_pr2 P) g
    := fst (pb_ispullback P).

  (** The mediating morphism into the pullback. *)
  Definition pb_lift {d : C} (h : hom d a) (k : hom d b) (p : cat_comp h f = cat_comp k g)
    : hom d (pb_ob P)
    := (@center _ (snd (pb_ispullback P) d h k p)).1.

  Definition pb_lift_pr1 {d : C} (h : hom d a) (k : hom d b) (p : cat_comp h f = cat_comp k g)
    : cat_comp (pb_lift h k p) (pb_pr1 P) = h
    := fst (@center _ (snd (pb_ispullback P) d h k p)).2.

  Definition pb_lift_pr2 {d : C} (h : hom d a) (k : hom d b) (p : cat_comp h f = cat_comp k g)
    : cat_comp (pb_lift h k p) (pb_pr2 P) = k
    := snd (@center _ (snd (pb_ispullback P) d h k p)).2.

  (** Morphisms into the pullback agreeing after both projections agree. *)
  Lemma pb_hom_unique {d : C} (u v : hom d (pb_ob P))
    : cat_comp u (pb_pr1 P) = cat_comp v (pb_pr1 P)
      -> cat_comp u (pb_pr2 P) = cat_comp v (pb_pr2 P) -> u = v.
  Proof.
    intros p q.
    pose (r := assoc' _ _ _ @ ap (cat_comp u) pb_square @ assoc _ _ _
                 : cat_comp (cat_comp u (pb_pr1 P)) f = cat_comp (cat_comp u (pb_pr2 P)) g).
    exact (ap pr1 (@path_contr _ (snd (pb_ispullback P) d _ _ r)
                     (u; (idpath, idpath)) (v; (p^, q^)))).
  Qed.

End PullbackLaws.

(** * 5. Meets *)

Section Meet.

  Context {C : PreCategory} (PB : Pullbacks C) {c : C}.

  (** The pullback of [T]'s monic along [S]'s, composed with [S]'s. *)
  Definition sub_meet (S T : Subobject c) : Subobject c
    := Build_Subobject (pb_ob (PB _ _ _ (sub_mor S) (sub_mor T)))
         (cat_comp (pb_pr1 (PB _ _ _ (sub_mor S) (sub_mor T))) (sub_mor S))
         (ismonic_comp _ _ (ismonic_pullback (pb_ispullback _) (sub_monic T)) (sub_monic S)).

  Definition sub_meet_l (S T : Subobject c) : sub_meet S T ≤ S
    := (pb_pr1 (PB _ _ _ (sub_mor S) (sub_mor T)); idpath).

  Definition sub_meet_r (S T : Subobject c) : sub_meet S T ≤ T
    := (pb_pr2 (PB _ _ _ (sub_mor S) (sub_mor T)); (pb_square _)^).

  Definition sub_meet_glb {S T U : Subobject c} (us : U ≤ S) (ut : U ≤ T) : U ≤ sub_meet S T.
  Proof.
    exists (pb_lift (PB _ _ _ (sub_mor S) (sub_mor T)) us.1 ut.1 (us.2 @ ut.2^)).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w (sub_mor S)) (pb_lift_pr1 _ _ _ _) @ us.2).
  Defined. (* data: its morphism is computed with *)

  Lemma sub_meet_glb_iff (S T U : Subobject c) : U ≤ sub_meet S T <-> (U ≤ S) * (U ≤ T).
  Proof.
    split.
    - intro u. exact (sub_le_trans u (sub_meet_l S T), sub_le_trans u (sub_meet_r S T)).
    - intros [us ut]. exact (sub_meet_glb us ut).
  Qed.

  Lemma sub_meet_mono {S S' T T' : Subobject c}
    : S ≤ S' -> T ≤ T' -> sub_meet S T ≤ sub_meet S' T'.
  Proof.
    intros s t. apply sub_meet_glb.
    - exact (sub_le_trans (sub_meet_l S T) s).
    - exact (sub_le_trans (sub_meet_r S T) t).
  Qed.

  Lemma sub_meet_top_l (S : Subobject c) : S ≤ sub_meet (sub_top c) S.
  Proof. exact (sub_meet_glb (sub_le_top S) (sub_le_refl S)). Qed.

End Meet.

Example sub_meet_mor {C : PreCategory} (PB : Pullbacks C) {c : C} (S T : Subobject c)
  : sub_mor (sub_meet PB S T)
    = cat_comp (pb_pr1 (PB _ _ _ (sub_mor S) (sub_mor T))) (sub_mor S) := idpath.

Example sub_meet_l_mor {C : PreCategory} (PB : Pullbacks C) {c : C} (S T : Subobject c)
  : (sub_meet_l PB S T).1 = pb_pr1 (PB _ _ _ (sub_mor S) (sub_mor T)) := idpath.

Example sub_meet_r_mor {C : PreCategory} (PB : Pullbacks C) {c : C} (S T : Subobject c)
  : (sub_meet_r PB S T).1 = pb_pr2 (PB _ _ _ (sub_mor S) (sub_mor T)) := idpath.

Example sub_meet_glb_mor {C : PreCategory} (PB : Pullbacks C) {c : C} {S T U : Subobject c}
  (us : U ≤ S) (ut : U ≤ T)
  : cat_comp (sub_meet_glb PB us ut).1 (pb_pr1 (PB _ _ _ (sub_mor S) (sub_mor T))) = us.1
  := pb_lift_pr1 _ _ _ _.
