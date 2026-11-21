(** Coequalizers. A morphism [q : b -> Q] with [f q = g q]
    coequalizes [f, g : a -> b] when every morphism [h] out of [b]
    with [f h = g h] factors through [q] in a contractible way
    ([IsCoequalizer]); it is a proposition under Funext. The factoring
    morphism is [coeq_out], and two morphisms out of [Q] agreeing after
    [q] are equal ([coeq_hom_unique]), so a coequalizer is epi
    ([isepi_coequalizer]). In sets a surjection coequalizes its kernel
    pair, the pairs it identifies ([iscoequalizer_hset_surj]): the
    factoring map is defined on a point of the codomain from any of its
    preimages, by [MerelyRecHSet]'s [surjective_factor_aux], which
    applies since the codomain is a set.

    Translated from UniMath CategoryTheory.Limits.Coequalizers
    ([isCoequalizer], [CoequalizerOut], [CoequalizerCommutes],
    [CoequalizerOutsEq]; Tomi Pannila) into the Coq-HoTT foundation; the
    universal property is the kernel's [Contr], dual to
    [Categories/Equalizer], and the equation [f q = g q] is part of
    [IsCoequalizer] where upstream takes it as a parameter. The sets
    section is original.

    Contents:
    1. Coequalizers
    2. Sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Coequalizers
    (isCoequalizer, CoequalizerOut, CoequalizerCommutes, CoequalizerOutsEq);
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 605 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import MerelyRecHSet.
From Quince.Categories Require Import Category MonicEpi Equalizer.

(** * 1. Coequalizers *)

Definition IsCoequalizer {C : PreCategory} {a b Q : C} (f g : hom a b) (q : hom b Q) : Type
  := (cat_comp f q = cat_comp g q)
     * (forall (c : C) (h : hom b c), cat_comp f h = cat_comp g h
          -> Contr {k : hom Q c & cat_comp q k = h}).

Global Instance ishprop_iscoequalizer `{Funext} {C : PreCategory} {a b Q : C}
  (f g : hom a b) (q : hom b Q) : IsHProp (IsCoequalizer f g q).
Proof. unfold IsCoequalizer. exact _. Qed.

Section CoequalizerLaws.

  Context {C : PreCategory} {a b Q : C} {f g : hom a b} {q : hom b Q}
    (E : IsCoequalizer f g q).

  (** The morphism out of the coequalizer. *)
  Definition coeq_out {c : C} (h : hom b c) (p : cat_comp f h = cat_comp g h) : hom Q c
    := (@center _ (snd E c h p)).1.

  Definition coeq_out_comm {c : C} (h : hom b c) (p : cat_comp f h = cat_comp g h)
    : cat_comp q (coeq_out h p) = h
    := (@center _ (snd E c h p)).2.

  Lemma coeq_hom_unique {c : C} (k l : hom Q c) : cat_comp q k = cat_comp q l -> k = l.
  Proof.
    intro r.
    pose (p := assoc _ _ _ @ ap (fun z => cat_comp z k) (fst E) @ assoc' _ _ _
                 : cat_comp f (cat_comp q k) = cat_comp g (cat_comp q k)).
    exact (ap pr1 (@path_contr _ (snd E c _ p) (k; idpath) (l; r^))).
  Qed.

End CoequalizerLaws.

Lemma isepi_coequalizer {C : PreCategory} {a b Q : C} {f g : hom a b} {q : hom b Q}
  (E : IsCoequalizer f g q) : IsEpi q.
Proof. intros z k l. exact (coeq_hom_unique E k l). Qed.

(** * 2. Sets *)

Section Sets.

  Context `{Funext}.

  (** The kernel pair of a function: the pairs it identifies. *)
  Definition kernel_pair_hset {A B : HSet} (f : A -> B) : HSet := pullback_hset f f.

  Context {A B : HSet} (f : A -> B) (surj : forall y : B, merely (hfiber f y)).

  (** On a point of [B], the value of [h] at any of its preimages:
      [surjective_factor_aux] of [MerelyRecHSet] at the given preimage. *)
  Definition surj_out {Z : HSet} (h : A -> Z)
    (p : forall x x' : A, f x = f x' -> h x = h x') : B -> Z
    := fun y => surjective_factor_aux h f p y (surj y).

  Lemma surj_out_comm {Z : HSet} (h : A -> Z) (p : forall x x' : A, f x = f x' -> h x = h x')
    (x : A) : surj_out h p (f x) = h x.
  Proof.
    exact (ap (surjective_factor_aux h f p (f x)) (path_ishprop (surj (f x)) (tr (x; idpath)))).
  Qed.

  Lemma iscoequalizer_hset_surj
    : IsCoequalizer (C := hset_precategory) (Q := B) (b := A) (a := kernel_pair_hset f)
        (fun w => fst w.1) (fun w => snd w.1) f.
  Proof.
    split.
    - exact (path_forall _ _ (fun w => w.2)).
    - intros Z h e.
      pose (p := fun x x' (r : f x = f x') => ap10 e ((x, x'); r)
                 : h x = h x').
      apply (Build_Contr _ (surj_out h p; path_forall _ _ (surj_out_comm h p))).
      intros [k r]. srapply path_sigma_hprop. apply path_forall. intro y; cbn.
      pose proof (surj y) as m. strip_truncations. destruct m as [x q]. destruct q.
      exact (surj_out_comm h p x @ (ap10 r x)^).
  Qed.

End Sets.

Example kernel_pair_hset_point `{Funext} {A B : HSet} (f : A -> B) (x : A)
  : (((x, x); idpath) : kernel_pair_hset f).1 = (x, x) := idpath.

Example surj_out_point `{Funext} {A B : HSet} (f : A -> B)
  (surj : forall y : B, merely (hfiber f y)) {Z : HSet} (h : A -> Z)
  (p : forall x x' : A, f x = f x' -> h x = h x') (x : A)
  : surj_out f surj h p (f x) = h x := surj_out_comm f surj h p x.
