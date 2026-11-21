(** Subobject classifiers: a morphism [true : 1 -> Ω] such that every
    monic [m : a -> c] is the pullback of [true] along exactly one
    [χ : c -> Ω], its characteristic map ([sc_char]).

    [true] is monic ([sc_true_monic]). A morphism [χ] is the
    characteristic map of [S] as soon as [S]'s monic factors every
    [h] with [h · χ = ! · true] ([ispullback_true], [sc_char_unique]).
    Two subobjects have the same characteristic map exactly when each
    is below the other ([sc_char_eq_iff]), the identity's is
    [! · true] ([sc_char_top]) and [true]'s is the identity
    ([sc_char_true]). Given chosen pullbacks, pulling [true] back along
    [φ : c -> Ω] gives a subobject [sc_sub φ] whose characteristic map
    is [φ] ([sc_char_sub]), and every subobject is equivalent to the
    one of its characteristic map ([sc_sub_char]): morphisms [c -> Ω]
    are the subobjects of [c] up to equivalence. Characteristic maps
    are natural: [χ(h^*S) = h · χ(S)] ([sc_char_pull]).

    Adapted from UniMath CategoryTheory.SubobjectClassifier.SubobjectClassifier
    ([is_subobject_classifier], [true_is_monic],
    [characteristic_morphism], [subobject_classifier_map_eq'],
    [characteristic_morphism_true], and the bijection behind
    [SubobjectClassifier_nat_z_iso]; the file names no author), into
    the Coq-HoTT foundation.
    Here subobjects are the preorder of monics of [Logic/Subobject], not
    its quotient, so the natural isomorphism with [hom(-, Ω)] is stated
    as two inverse maps up to the preorder's equivalence; the proofs are
    written fresh, through [ispullback_true].

    Contents:
    1. Subobject classifiers
    2. Characteristic maps
    3. Equal characteristic maps
    4. The subobject of a morphism into [Ω]
    5. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.SubobjectClassifier.SubobjectClassifier
    (Definition, Accessors, the natural isomorphism); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 469 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Terminal MonicEpi Equalizer.
From Quince.Logic Require Import Subobject SubobjectPullback.

Local Open Scope hierarchy_scope.

(** * 1. Subobject classifiers *)

Section Definitions.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z).

  (** UniMath's [is_subobject_classifier]: each monic is the pullback
      of [true] along exactly one [χ], with [!] as the other leg. *)
  Definition IsSubobjectClassifier {Ω : C} (tru : hom z Ω) : Type
    := forall (a c : C) (m : hom a c), IsMonic m
       -> Contr {χ : hom c Ω & IsPullback χ tru m (@center _ (tz a))}.

  Record SubobjectClassifier := {
    sc_ob : C ;
    sc_true : hom z sc_ob ;
    sc_is : IsSubobjectClassifier sc_true }.

End Definitions.

Arguments sc_ob {C z tz} _.
Arguments sc_true {C z tz} _.
Arguments sc_is {C z tz} _ a c m _.

(** The pullback condition for a monic [m]: a commuting square
    through which every [h] with [h · χ = ! · true] factors. *)
Lemma ispullback_true {C : PreCategory} {z : C} (tz : IsTerminal z) {Ω : C} (tru : hom z Ω)
  {a c : C} (m : hom a c) (hm : IsMonic m) (χ : hom c Ω)
  (sq : cat_comp m χ = cat_comp (@center _ (tz a)) tru)
  (lift : forall (d : C) (h : hom d c), cat_comp h χ = cat_comp (@center _ (tz d)) tru
          -> {u : hom d a & cat_comp u m = h})
  : IsPullback χ tru m (@center _ (tz a)).
Proof.
  refine (sq, _). intros d h k e.
  destruct (lift d h (e @ ap (fun w => cat_comp w tru) (@path_contr _ (tz d) k _))) as [u p].
  snapply Build_Contr.
  - exact (u; (p, @path_contr _ (tz d) _ _)).
  - intros [v [q q2]]. apply path_sigma_hprop. cbn.
    exact (hm d u v (p @ q^)).
Qed.

(** * 2. Characteristic maps *)

Section Laws.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} (O : SubobjectClassifier tz).

  Local Notation bang a := (@center _ (tz a)).
  Local Notation Ω := (sc_ob O).
  Local Notation tru := (sc_true O).

  Lemma bang_unique {a : C} (f g : hom a z) : f = g.
  Proof. exact (@path_contr _ (tz a) f g). Qed.

  Lemma sc_true_monic : IsMonic tru.
  Proof. intros d g h _. exact (bang_unique g h). Qed.

  (** [true] as a subobject of [Ω]. *)
  Definition sc_true_sub : Subobject Ω := Build_Subobject z tru sc_true_monic.

  Definition sc_char {c : C} (S : Subobject c) : hom c Ω
    := (@center _ (sc_is O _ _ (sub_mor S) (sub_monic S))).1.

  Lemma sc_char_pullback {c : C} (S : Subobject c)
    : IsPullback (sc_char S) tru (sub_mor S) (bang _).
  Proof. exact (@center _ (sc_is O _ _ (sub_mor S) (sub_monic S))).2. Qed.

  Lemma sc_char_square {c : C} (S : Subobject c)
    : cat_comp (sub_mor S) (sc_char S) = cat_comp (bang _) tru.
  Proof. exact (fst (sc_char_pullback S)). Qed.

  Lemma sc_char_unique {c : C} (S : Subobject c) (χ : hom c Ω)
    : IsPullback χ tru (sub_mor S) (bang _) -> χ = sc_char S.
  Proof.
    intro p.
    exact (ap pr1 (@path_contr _ (sc_is O _ _ (sub_mor S) (sub_monic S)) (χ; p) _)).
  Qed.

  (** [S]'s monic factors every [h] that [χ(S)] sends into [true]. *)
  Lemma sc_char_factor {c d : C} (S : Subobject c) (h : hom d c)
    (e : cat_comp h (sc_char S) = cat_comp (bang d) tru)
    : {u : hom d (sub_dom S) & cat_comp u (sub_mor S) = h}.
  Proof.
    pose (u := @center _ (snd (sc_char_pullback S) d h (bang d) e)).
    exact (u.1; fst u.2).
  Qed.

  (** * 3. Equal characteristic maps *)

  Lemma sc_char_eq_le {c : C} {S T : Subobject c} : sc_char S = sc_char T -> S ≤ T.
  Proof.
    intro e.
    exact (sc_char_factor T (sub_mor S) (ap (cat_comp (sub_mor S)) e^ @ sc_char_square S)).
  Qed.

  Lemma sc_char_equiv {c : C} {S T : Subobject c} : S ≤ T -> T ≤ S -> sc_char S = sc_char T.
  Proof.
    intros [k p] [l q]. symmetry. apply sc_char_unique. apply (ispullback_true tz tru _ (sub_monic _)).
    - refine (ap (fun w => cat_comp w (sc_char T)) p^ @ assoc' _ _ _ @ _).
      refine (ap (cat_comp k) (sc_char_square T) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w tru) (bang_unique _ _)).
    - intros d h e. destruct (sc_char_factor T h e) as [u r].
      exact (cat_comp u l; assoc' _ _ _ @ ap (cat_comp u) q @ r).
  Qed.

  Theorem sc_char_eq_iff {c : C} (S T : Subobject c)
    : sc_char S = sc_char T <-> (S ≤ T) * (T ≤ S).
  Proof.
    split.
    - intro e. exact (sc_char_eq_le e, sc_char_eq_le e^).
    - intros [st ts]. exact (sc_char_equiv st ts).
  Qed.

  Lemma sc_char_top (c : C) : sc_char (sub_top c) = cat_comp (bang c) tru.
  Proof.
    symmetry. apply sc_char_unique. apply (ispullback_true tz tru _ (sub_monic _)).
    - exact (id_left _).
    - intros d h e. exact (h; id_right h).
  Qed.

  Lemma sc_char_true : sc_char sc_true_sub = cat_id Ω.
  Proof.
    symmetry. apply sc_char_unique. apply (ispullback_true tz tru _ (sub_monic _)).
    - exact (id_right _ @ (ap (fun w => cat_comp w tru) (bang_unique _ (cat_id z))
                           @ id_left _)^).
    - intros d h e. exact (bang d; ((id_right h)^ @ e)^).
  Qed.

  (** * 4. The subobject of a morphism into [Ω] *)

  Context (PB : Pullbacks C).

  (** [φ^*(true)]. *)
  Definition sc_sub {c : C} (φ : hom c Ω) : Subobject c := sub_pull PB φ sc_true_sub.

  Lemma sc_char_sub {c : C} (φ : hom c Ω) : sc_char (sc_sub φ) = φ.
  Proof.
    symmetry. apply sc_char_unique.
    exact (bang_unique (pb_pr2 (PB _ _ _ φ tru)) _ # pb_ispullback (PB _ _ _ φ tru)).
  Qed.

  Theorem sc_sub_char {c : C} (S : Subobject c)
    : (sc_sub (sc_char S) ≤ S) * (S ≤ sc_sub (sc_char S)).
  Proof. exact (fst (sc_char_eq_iff _ _) (sc_char_sub (sc_char S))). Qed.

  Theorem sc_char_pull {c' c : C} (h : hom c' c) (S : Subobject c)
    : sc_char (sub_pull PB h S) = cat_comp h (sc_char S).
  Proof.
    symmetry. apply sc_char_unique. apply (ispullback_true tz tru _ (sub_monic _)).
    - refine (assoc _ _ _ @ ap (fun w => cat_comp w (sc_char S)) (pb_square (PB _ _ _ h (sub_mor S)))
              @ assoc' _ _ _ @ ap (cat_comp _) (sc_char_square S) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w tru) (bang_unique _ _)).
    - intros d p e. destruct (sc_char_factor S (cat_comp p h) (assoc' _ _ _ @ e)) as [u q].
      exact (pb_lift (PB _ _ _ h (sub_mor S)) p u q^; pb_lift_pr1 _ _ _ _).
  Qed.

End Laws.

(** * 5. Examples *)

Example sc_true_sub_mor {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz)
  : sub_mor (sc_true_sub O) = sc_true O := idpath.

Example sc_char_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) {c : C} (S : Subobject c)
  : sc_char O S = (@center _ (sc_is O _ _ (sub_mor S) (sub_monic S))).1 := idpath.

Example sc_sub_mor {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (PB : Pullbacks C) {c : C} (φ : hom c (sc_ob O))
  : sub_mor (sc_sub O PB φ) = pb_pr1 (PB _ _ _ φ (sc_true O)) := idpath.
