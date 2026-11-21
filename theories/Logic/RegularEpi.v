(** Regular epimorphisms. A morphism is a regular epi when it merely
    coequalizes some parallel pair ([IsRegularEpi]); a proposition. A
    regular epi is epi ([isepi_regular_epi]), and has the unique left
    lifting property against monics: a commuting square from a regular
    epi to a monic has exactly one diagonal ([regular_epi_lift],
    [ishprop_lift_epi]). Regular epis are stable under the chosen
    pullbacks when the pullback of one along any morphism is one
    ([RegularEpiPullbackStable]). In sets the regular epis are exactly
    the surjections ([hset_regular_epi_surj], [hset_surj_regular_epi]),
    so they are stable under pullback ([hset_regular_epi_pb_stable]).

    Translated from UniMath CategoryTheory.RegularAndExact.RegularEpi
    ([is_regular_epi], [is_epi_regular_epi],
    [regular_epi_chosen_pb_stable]) and RegularEpiFacts, section 3
    ([is_strong_epi_regular_epi]), by Niels van der Weide, into the
    Coq-HoTT foundation; the coequalizing pair is merely given, as
    there, and the equation is part of [IsCoequalizer]. Stability takes
    the regular epi as the second map of the chosen pullback, where
    upstream's takes it as the first. The lift is
    given as the centre of a proposition, not through [is_strong_epi].
    The sets section is original.

    Contents:
    1. Regular epis
    2. Lifting against monics
    3. Stability under pullback
    4. Sets

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.RegularAndExact.RegularEpi (sections 1, 3, 5),
    RegularEpiFacts (section 3); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1340 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category MonicEpi Equalizer Coequalizer.
From Quince.Logic Require Import Subobject SubobjectPullback.

(** * 1. Regular epis *)

Definition IsRegularEpi {C : PreCategory} {a b : C} (e : hom a b) : Type
  := merely {w : C & {g1 : hom w a & {g2 : hom w a & IsCoequalizer g1 g2 e}}}.

Definition isregularepi_coequalizer {C : PreCategory} {w a b : C} {g1 g2 : hom w a}
  {e : hom a b} (E : IsCoequalizer g1 g2 e) : IsRegularEpi e
  := tr (w; (g1; (g2; E))).

Example isregularepi_coequalizer_unfold {C : PreCategory} {w a b : C} {g1 g2 : hom w a}
  {e : hom a b} (E : IsCoequalizer g1 g2 e)
  : isregularepi_coequalizer E = tr (w; (g1; (g2; E))) := idpath.

Lemma isepi_regular_epi {C : PreCategory} {a b : C} {e : hom a b}
  : IsRegularEpi e -> IsEpi e.
Proof.
  intros R z k l p. strip_truncations. destruct R as [w [g1 [g2 E]]].
  exact (isepi_coequalizer E z k l p).
Qed.

(** * 2. Lifting against monics *)

Section Lift.

  Context {C : PreCategory} {a b x y : C} (e : hom a b) (m : hom x y)
    (u : hom a x) (v : hom b y).

  (** Diagonals of the square [e · v = u · m]. *)
  Definition SquareLift : Type := {d : hom b x & prod (cat_comp e d = u) (cat_comp d m = v)}.

  Global Instance ishprop_lift_epi (ee : IsEpi e) : IsHProp SquareLift.
  Proof.
    apply hprop_allpath. intros [d [p q]] [d' [p' q']].
    srapply path_sigma_hprop. exact (ee _ d d' (p @ p'^)).
  Qed.

  (** The diagonal, built from a coequalizing pair. *)
  Definition coeq_lift {w : C} {g1 g2 : hom w a} (E : IsCoequalizer g1 g2 e) (mm : IsMonic m)
    (sq : cat_comp e v = cat_comp u m) : SquareLift.
  Proof.
    assert (r : cat_comp g1 u = cat_comp g2 u).
    { apply mm. refine (assoc' _ _ _ @ ap (cat_comp g1) sq^ @ _ @ ap (cat_comp g2) sq @ assoc _ _ _).
      exact (assoc _ _ _ @ ap (fun z => cat_comp z v) (fst E) @ assoc' _ _ _). }
    exists (coeq_out E u r). split; [exact (coeq_out_comm E u r) |].
    apply (isepi_coequalizer E).
    exact (assoc _ _ _ @ ap (fun z => cat_comp z m) (coeq_out_comm E u r) @ sq^).
  Defined. (* data: the diagonal is computed with *)

  Definition regular_epi_lift (R : IsRegularEpi e) (mm : IsMonic m)
    (sq : cat_comp e v = cat_comp u m) : SquareLift.
  Proof.
    refine (Trunc_rec (IsTrunc0 := ishprop_lift_epi (isepi_regular_epi R)) _ R).
    intros [w [g1 [g2 E]]]. exact (coeq_lift E mm sq).
  Defined. (* data: the diagonal is used as a morphism *)

End Lift.

Example coeq_lift_mor {C : PreCategory} {a b x y : C} (e : hom a b) (m : hom x y)
  (u : hom a x) (v : hom b y) {w : C} {g1 g2 : hom w a} (E : IsCoequalizer g1 g2 e)
  (mm : IsMonic m) (sq : cat_comp e v = cat_comp u m)
  : cat_comp e (coeq_lift e m u v E mm sq).1 = u := fst (coeq_lift e m u v E mm sq).2.

Example regular_epi_lift_mor {C : PreCategory} {a b x y : C} (e : hom a b) (m : hom x y)
  (u : hom a x) (v : hom b y) (R : IsRegularEpi e) (mm : IsMonic m)
  (sq : cat_comp e v = cat_comp u m)
  : cat_comp (regular_epi_lift e m u v R mm sq).1 m = v
  := snd (regular_epi_lift e m u v R mm sq).2.

(** * 3. Stability under pullback *)

(** The chosen pullback of a regular epi along any morphism is one. *)
Definition RegularEpiPullbackStable {C : PreCategory} (PB : Pullbacks C) : Type
  := forall (l i j : C) (w : hom l j) (e : hom i j),
       IsRegularEpi e -> IsRegularEpi (pb_pr1 (PB _ _ _ w e)).

Example regularepipullbackstable_unfold {C : PreCategory} (PB : Pullbacks C)
  (st : RegularEpiPullbackStable PB) {l i j : C} (w : hom l j) (e : hom i j)
  (R : IsRegularEpi e) : IsRegularEpi (pb_pr1 (PB _ _ _ w e)) := st l i j w e R.

(** * 4. Sets *)

Section Sets.

  Context `{Funext}.

  Lemma hset_regular_epi_surj {A B : HSet} (f : A -> B) (surj : forall y : B, merely (hfiber f y))
    : IsRegularEpi (C := hset_precategory) (a := A) (b := B) f.
  Proof. exact (isregularepi_coequalizer (iscoequalizer_hset_surj f surj)). Qed.

  (** A regular epi factors through its image, the factor having a
      section; so it is surjective. *)
  Lemma hset_surj_regular_epi {A B : HSet} (f : A -> B)
    (R : IsRegularEpi (C := hset_precategory) (a := A) (b := B) f) (y : B)
    : merely (hfiber f y).
  Proof.
    strip_truncations. destruct R as [W [g1 [g2 E]]].
    pose (I := Build_HSet {z : B & merely (hfiber f z)}).
    pose (f' := (fun x => (f x; tr (x; idpath))) : A -> I).
    assert (r : @cat_comp hset_precategory _ _ W A I g1 f'
                = @cat_comp hset_precategory _ _ W A I g2 f').
    { apply path_forall. intro t. srapply path_sigma_hprop. exact (ap10 (fst E) t). }
    pose (k := coeq_out E (c := I) f' r).
    assert (s : (fun z => (k z).1) = idmap).
    { refine (isepi_coequalizer E B (@cat_comp hset_precategory _ _ B I B k pr1)
                (cat_id B) _).
      exact (path_forall _ _ (fun x => ap (fun g => (g x).1) (coeq_out_comm E _ r))). }
    exact (transport (fun z => merely (hfiber f z)) (ap10 s y) (k y).2).
  Qed.

  Lemma hset_regular_epi_pb_stable : RegularEpiPullbackStable hset_pullbacks.
  Proof.
    intros L I J w e R. apply hset_regular_epi_surj. intro x.
    pose proof (hset_surj_regular_epi e R (w x)) as m. strip_truncations.
    destruct m as [i p]. exact (tr ((((x, i); p^) : pullback_hset w e); idpath)).
  Qed.

End Sets.
