(** The subobject classifier of sets: with univalence and
    propositional resizing, the propositions of a lower universe form a
    set [Ω] ([hset_omega]), [true] picks out [Unit] ([hset_true]), and a
    monic [m : a -> c] is classified by [y ↦ (the fibre of m over y)],
    resized into that universe ([hset_char]). Univalence makes [HProp]
    a set and identifies propositions that imply each other; resizing
    puts the fibre, a proposition of the universe of [c], into the
    lower universe, where the objects of the category of sets can reach
    it ([hset_classifier]).

    Adapted from UniMath CategoryTheory.Categories.HSET.Structures,
    section "Subobject classifier" ([isaprop_hfiber_monic],
    [hProp_eq_unit], [subobject_classifier_HSET]), into the Coq-HoTT
    foundation. UniMath classifies by [hProp_set], an object of its
    category of sets; here the fibres are resized into a lower universe
    ([PropResizing]) so that their propositions form one, and
    [Univalence] gives what UniMath takes from [weqtopathshProp]. The proof is written fresh, through
    [ispullback_true] of [Logic/SubobjectClassifier].

    Contents:
    1. Truth values
    2. The characteristic map of a monic
    3. Sets have a subobject classifier
    4. Examples

    Layer: Logic.
    Dependencies: SubobjectClassifier, Subobject, SubobjectPullback;
    Categories Category, Terminal, MonicEpi, Equalizer;
    HoTT Basics, Types, Universes.TruncType, Universes.HProp.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Universes.TruncType Universes.HProp.
From Quince.Categories Require Import Category Terminal MonicEpi Equalizer.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectClassifier.

(** * 1. Truth values *)

Section Sets.

  Context `{Univalence} `{PropResizing}.

  (** The propositions of a lower universe, a set by univalence. *)
  Definition hset_omega : hset_precategory := Build_HSet HProp.

  Definition hset_true : hom (unit_hset : hset_precategory) hset_omega
    := fun _ => Build_HProp Unit.

  (** * 2. The characteristic map of a monic *)

  Local Instance ishprop_hfiber_ismonic {a c : HSet} (m : a -> c)
    (hm : IsMonic (C := hset_precategory) (a := a) (b := c) m) (y : c)
    : IsHProp (hfiber m y).
  Proof.
    apply hprop_allpath. intros [s p] [t q].
    srapply path_sigma_hprop. exact (fst (ismonic_hset _) hm s t (p @ q^)).
  Qed.

  (** The fibre of [m] over [y], resized. *)
  Definition hset_char {a c : HSet} (m : a -> c)
    (hm : IsMonic (C := hset_precategory) (a := a) (b := c) m)
    : hom (c : hset_precategory) hset_omega
    := fun y => @Build_HProp
                  (@smalltype (hfiber m y) (issmall_hprop _ (ishprop_hfiber_ismonic m hm y)))
                  (istrunc_equiv_istrunc _ (equiv_smalltype _)^-1
                     (IsTrunc0 := ishprop_hfiber_ismonic m hm y)).

  Lemma hset_char_iff {a c : HSet} (m : a -> c)
    (hm : IsMonic (C := hset_precategory) (a := a) (b := c) m) (y : c)
    : hset_char m hm y <-> hfiber m y.
  Proof. exact (fun u => equiv_smalltype _ u, fun v => (equiv_smalltype _)^-1 v). Qed.

  Lemma hset_true_path (P : HProp) : P -> P = Build_HProp Unit.
  Proof. intro p. exact (path_iff_hprop (fun _ => tt) (fun _ => p)). Qed.

  Lemma hset_char_pullback {a c : HSet} (m : a -> c)
    (hm : IsMonic (C := hset_precategory) (a := a) (b := c) m)
    : IsPullback (C := hset_precategory) (hset_char m hm) hset_true m
        (@center _ (isterminal_unit a)).
  Proof.
    apply (ispullback_true isterminal_unit hset_true m hm).
    - apply path_forall. intro x.
      exact (hset_true_path _ (snd (hset_char_iff m hm (m x)) (x; idpath))).
    - intros d h e.
      pose (f := fun w : d => fst (hset_char_iff m hm (h w))
                                (transport idmap (ap trunctype_type (ap10 e w))^ tt)).
      exact ((fun w => (f w).1); path_forall _ _ (fun w => (f w).2)).
  Qed.

  (** * 3. Sets have a subobject classifier *)

  Theorem hset_classifier : IsSubobjectClassifier (C := hset_precategory) isterminal_unit hset_true.
  Proof.
    intros a c m hm.
    snapply Build_Contr.
    - exact (hset_char m hm; hset_char_pullback m hm).
    - intros [χ p]. apply path_sigma_hprop. cbn.
      apply path_forall. intro y. apply path_iff_hprop.
      + intro u. destruct (fst (hset_char_iff m hm y) u) as [x r]. destruct r.
        exact (transport idmap (ap trunctype_type (ap10 (fst p) x))^ tt).
      + intro u. apply (snd (hset_char_iff m hm y)).
        pose (w := @center _ (snd p (unit_hset : hset_precategory) (fun _ => y) idmap
                                (path_forall _ _ (fun t => hset_true_path _ u)))).
        exact (w.1 tt; ap10 (fst w.2) tt).
  Qed.

  Definition hset_subobject_classifier : SubobjectClassifier (C := hset_precategory) isterminal_unit
    := {| sc_ob := hset_omega ; sc_true := hset_true ; sc_is := hset_classifier |}.

End Sets.

(** * 4. Examples *)

Example hset_true_point `{Univalence} `{PropResizing} : hset_true tt = Build_HProp Unit
  := idpath.

Example hset_char_point `{Univalence} `{PropResizing} {a c : HSet} (m : a -> c)
  (hm : IsMonic (C := hset_precategory) (a := a) (b := c) m) (y : c)
  : trunctype_type (hset_char m hm y)
    = @smalltype (hfiber m y) (issmall_hprop _ (ishprop_hfiber_ismonic m hm y)) := idpath.
