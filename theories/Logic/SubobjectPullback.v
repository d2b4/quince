(** Substitution of subobjects: pullback along a morphism. Given
    chosen pullbacks and [h : c' -> c], the pullback of a monic into
    [c] along [h] is a monic into [c'] ([sub_pull]), the subobject
    [h^*S], which in logic is substitution of [h] into the predicate
    [S]. A subobject [U] of [c'] lies below [h^*S] exactly when [h]
    restricted to [U] factors through [S] ([sub_le_pull_iff]); every
    law below comes from that. Substitution is monotone, preserves the
    greatest subobject and meets, and pulling back along the identity
    or along a composite agrees with doing nothing or pulling back in
    turn, each up to equivalence in the preorder of subobjects: the
    contravariant functor [SubObj_Functor] of UniMath, before the
    quotient. In sets, pullbacks are chosen by [pullback_hset], a family
    of propositions cuts out a subobject ([hset_subobject]), and the
    pullback of a subset along a function is its inverse image.

    Translated from UniMath CategoryTheory.Subobjects
    ([PullbackSubobject], [SubObj_Functor_data],
    [SubObj_Functor_isfunctor]), by Tomi Pannila and Anders Mörtberg,
    into the Coq-HoTT foundation, re-proved on the preorder of monics
    from the universal property, without the quotient to sets. The
    characterisation of [U ≤ h^*S] and the preservation of the top and
    of meets are original, following Jacobs, *Categorical Logic and
    Type Theory* (Elsevier, 1999), section 1.3 (p. 43): monos form a
    fibration "because a pullback of a mono along an arbitrary map is a
    mono again"; and Examples 1.8.3 (iii) (p. 81): with finite limits
    the subobject fibration has fibred finite limits, so reindexing
    preserves [⊤] and [∧].

    Contents:
    1. Pullback along a morphism
    2. Monotone, the top and meets preserved
    3. The identity and composites
    4. Sets: pullbacks, subsets and inverse images

    Layer: Logic.

    Provenance: UniMath; module UniMath.CategoryTheory.Subobjects
    (`PullbackSubobject`, section 3); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 391 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category MonicEpi Equalizer LimitMonic.
From Quince.Logic Require Import Subobject.
Local Open Scope hierarchy_scope.

(** * 1. Pullback along a morphism *)

Section Pull.

  Context {C : PreCategory} (PB : Pullbacks C).

  (** [h^*S]: the pullback of [S]'s monic along [h]. *)
  Definition sub_pull {c' c : C} (h : hom c' c) (S : Subobject c) : Subobject c'
    := Build_Subobject (pb_ob (PB _ _ _ h (sub_mor S))) (pb_pr1 (PB _ _ _ h (sub_mor S)))
         (ismonic_pullback (pb_ispullback _) (sub_monic S)).

  Context {c' c : C} (h : hom c' c).

  (** [U ≤ h^*S] from a factorisation of [h] on [U] through [S]. *)
  Definition sub_le_pull {S : Subobject c} {U : Subobject c'} (k : hom (sub_dom U) (sub_dom S))
    (p : cat_comp (sub_mor U) h = cat_comp k (sub_mor S)) : U ≤ sub_pull h S
    := (pb_lift (PB _ _ _ h (sub_mor S)) (sub_mor U) k p; pb_lift_pr1 _ _ _ _).

  (** And back: [U ≤ h^*S] gives the factorisation. *)
  Definition sub_pull_factor {S : Subobject c} {U : Subobject c'} (u : U ≤ sub_pull h S)
    : {k : hom (sub_dom U) (sub_dom S) & cat_comp (sub_mor U) h = cat_comp k (sub_mor S)}
    := (cat_comp u.1 (pb_pr2 (PB _ _ _ h (sub_mor S)));
        (ap (fun w => cat_comp w h) u.2)^ @ assoc' _ _ _
        @ ap (cat_comp u.1) (pb_square _) @ assoc _ _ _).

  Lemma sub_le_pull_iff (S : Subobject c) (U : Subobject c')
    : U ≤ sub_pull h S
      <-> {k : hom (sub_dom U) (sub_dom S) & cat_comp (sub_mor U) h = cat_comp k (sub_mor S)}.
  Proof.
    split.
    - exact sub_pull_factor.
    - intros [k p]. exact (sub_le_pull k p).
  Qed.

End Pull.

Example sub_pull_mor {C : PreCategory} (PB : Pullbacks C) {c' c : C} (h : hom c' c)
  (S : Subobject c) : sub_mor (sub_pull PB h S) = pb_pr1 (PB _ _ _ h (sub_mor S)) := idpath.

Example sub_le_pull_mor {C : PreCategory} (PB : Pullbacks C) {c' c : C} (h : hom c' c)
  {S : Subobject c} {U : Subobject c'} (k : hom (sub_dom U) (sub_dom S))
  (p : cat_comp (sub_mor U) h = cat_comp k (sub_mor S))
  : cat_comp (sub_le_pull PB h k p).1 (pb_pr2 (PB _ _ _ h (sub_mor S))) = k
  := pb_lift_pr2 _ _ _ _.

Example sub_pull_factor_mor {C : PreCategory} (PB : Pullbacks C) {c' c : C} (h : hom c' c)
  {S : Subobject c} {U : Subobject c'} (u : U ≤ sub_pull PB h S)
  : (sub_pull_factor PB h u).1 = cat_comp u.1 (pb_pr2 (PB _ _ _ h (sub_mor S))) := idpath.

(** * 2. Monotone, the top and meets preserved *)

Section Laws.

  Context {C : PreCategory} (PB : Pullbacks C) {c' c : C} (h : hom c' c).

  Lemma sub_pull_mono {S T : Subobject c} : S ≤ T -> sub_pull PB h S ≤ sub_pull PB h T.
  Proof.
    intros st. destruct (sub_pull_factor PB h (sub_le_refl (sub_pull PB h S))) as [k p].
    apply (sub_le_pull PB h (cat_comp k st.1)).
    exact (p @ ap (cat_comp k) st.2^ @ assoc _ _ _).
  Qed.

  Lemma sub_pull_top : sub_top c' ≤ sub_pull PB h (sub_top c).
  Proof.
    refine (sub_le_pull PB h (S := sub_top c) (U := sub_top c') h _).
    exact (id_left _ @ (id_right _)^).
  Qed.

  Lemma sub_pull_meet (S T : Subobject c)
    : (sub_pull PB h (sub_meet PB S T) ≤ sub_meet PB (sub_pull PB h S) (sub_pull PB h T))
      * (sub_meet PB (sub_pull PB h S) (sub_pull PB h T) ≤ sub_pull PB h (sub_meet PB S T)).
  Proof.
    split.
    - apply sub_meet_glb; apply sub_pull_mono; [apply sub_meet_l | apply sub_meet_r].
    - pose (U := sub_meet PB (sub_pull PB h S) (sub_pull PB h T)).
      destruct (sub_pull_factor PB h (sub_le_trans (sub_meet_l PB _ _) (sub_le_refl _)
                                       : U ≤ sub_pull PB h S)) as [kS pS].
      destruct (sub_pull_factor PB h (sub_meet_r PB _ _ : U ≤ sub_pull PB h T)) as [kT pT].
      pose (P := PB _ _ _ (sub_mor S) (sub_mor T)).
      refine (sub_le_pull PB h (S := sub_meet PB S T) (U := U) (pb_lift P kS kT (pS^ @ pT)) _).
      exact (pS @ ap (fun w => cat_comp w (sub_mor S)) (pb_lift_pr1 P _ _ _)^ @ assoc' _ _ _).
  Qed.

End Laws.

(** * 3. The identity and composites *)

Section Functorial.

  Context {C : PreCategory} (PB : Pullbacks C).

  Lemma sub_pull_id {c : C} (S : Subobject c)
    : (sub_pull PB (cat_id c) S ≤ S) * (S ≤ sub_pull PB (cat_id c) S).
  Proof.
    split.
    - exact (pb_pr2 (PB _ _ _ (cat_id c) (sub_mor S)); (pb_square _)^ @ id_right _).
    - refine (sub_le_pull PB (cat_id c) (S := S) (U := S) (cat_id _) _). exact (id_right _ @ (id_left _)^).
  Qed.

  Lemma sub_pull_comp {c'' c' c : C} (g : hom c'' c') (h : hom c' c) (S : Subobject c)
    : (sub_pull PB (cat_comp g h) S ≤ sub_pull PB g (sub_pull PB h S))
      * (sub_pull PB g (sub_pull PB h S) ≤ sub_pull PB (cat_comp g h) S).
  Proof.
    split.
    - destruct (sub_pull_factor PB (cat_comp g h) (sub_le_refl (sub_pull PB (cat_comp g h) S)))
        as [k p].
      pose (P := PB _ _ _ h (sub_mor S)).
      refine (sub_le_pull PB g (S := sub_pull PB h S) (U := sub_pull PB (cat_comp g h) S) (pb_lift P (cat_comp (sub_mor (sub_pull PB (cat_comp g h) S)) g) k
                                (assoc' _ _ _ @ p)) _).
      exact (pb_lift_pr1 P _ _ _)^.
    - destruct (sub_pull_factor PB g (sub_le_refl (sub_pull PB g (sub_pull PB h S)))) as [k p].
      destruct (sub_pull_factor PB h (sub_le_refl (sub_pull PB h S))) as [l q].
      refine (sub_le_pull PB (cat_comp g h) (S := S) (U := sub_pull PB g (sub_pull PB h S))
                (cat_comp k l) _).
      refine (assoc _ _ _ @ ap (fun w => cat_comp w h) p @ assoc' _ _ _ @ _ @ assoc _ _ _).
      exact (ap (cat_comp k) q).
  Qed.

End Functorial.

(** * 4. Sets: pullbacks, subsets and inverse images *)

Section Sets.

  Context `{Funext}.

  (** Pullbacks of sets: pairs agreeing in the base. *)
  Definition hset_pullbacks : Pullbacks hset_precategory
    := fun a b c f g => Build_PullbackOf (C := hset_precategory) (f := f) (g := g)
         (pullback_hset f g : hset_precategory) _ _ (ispullback_hset f g).

  (** The subset of a set cut out by a family of propositions. *)
  Definition hset_subobject {A : HSet} (P : A -> Type) `{forall x, IsHProp (P x)}
    : @Subobject hset_precategory A
    := Build_Subobject (C := hset_precategory) (Build_HSet {x : A & P x}) pr1
         (snd (ismonic_hset (pr1 : Build_HSet {x : A & P x} -> A))
            (fun u v p => path_sigma_hprop u v p)).

End Sets.

Example hset_pullbacks_point `{Funext} {A B Z : HSet} (f : A -> Z) (g : B -> Z)
  (x : A) (y : B) (e : f x = g y)
  : pb_pr1 (hset_pullbacks A B Z f g) (((x, y); e) : pullback_hset f g) = x := idpath.

Example hset_meet_point `{Funext} {A : HSet} (P Q : A -> Type)
  `{forall x, IsHProp (P x)} `{forall x, IsHProp (Q x)} (x : A) (p : P x) (q : Q x)
  : sub_mor (sub_meet hset_pullbacks (hset_subobject P) (hset_subobject Q))
      ((((x; p), (x; q)); idpath) : pullback_hset (A := Build_HSet {x : A & P x})
                                     (B := Build_HSet {x : A & Q x}) pr1 pr1)
    = x := idpath.

Example hset_pull_point `{Funext} {A B : HSet} (f : A -> B) (P : B -> Type)
  `{forall y, IsHProp (P y)} (x : A) (p : P (f x))
  : sub_mor (sub_pull hset_pullbacks (c' := A) f (hset_subobject P))
      ((((x, (f x; p)); idpath)
        : pullback_hset (B := Build_HSet {y : B & P y}) f pr1))
    = x := idpath.

(** The inverse image of [P] lies below the pullback of [P] along [f]. *)
Lemma hset_inverse_image_le `{Funext} {A B : HSet} (f : A -> B) (P : B -> Type)
  `{forall y, IsHProp (P y)}
  : hset_subobject (fun x => P (f x)) ≤ sub_pull hset_pullbacks (c' := A) f (hset_subobject P).
Proof.
  refine (sub_le_pull hset_pullbacks (c' := A) f (S := hset_subobject P)
           (U := hset_subobject (fun x => P (f x))) (fun u : {x : A & P (f x)} => (f u.1; u.2) : {y : B & P y}) _).
  reflexivity.
Qed.

Lemma hset_pull_le_inverse_image `{Funext} {A B : HSet} (f : A -> B) (P : B -> Type)
  `{forall y, IsHProp (P y)}
  : sub_pull hset_pullbacks (c' := A) f (hset_subobject P) ≤ hset_subobject (fun x => P (f x)).
Proof.
  exists (fun u : pullback_hset (B := Build_HSet {y : B & P y}) f pr1 =>
            (fst u.1; transport P u.2^ (snd u.1).2)).
  reflexivity.
Qed.
