(** Equalizers and pullbacks. A morphism [e : E -> a] with [e f = e g]
    equalizes [f, g : a -> b] when every morphism [h] with [h f = h g]
    factors through [e] in a contractible way; a commuting square is a
    pullback when every commuting square over the same cospan factors
    through it in a contractible way. Both are propositions under
    Funext. In the precategory of sets the subset where two functions
    agree is an equalizer, and the set of pairs agreeing over the base
    is a pullback.

    Translated from UniMath CategoryTheory.Limits.Equalizers
    ([isEqualizer]; Tomi Pannila, Langston Barrett) and
    CategoryTheory.Limits.Pullbacks ([isPullback]; the UniMath
    contributors) into the Coq-HoTT foundation; the universal
    properties are the kernel's [Contr].

    Contents:
    1. Equalizers
    2. Pullbacks
    3. Sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Equalizers,
    Limits.Pullbacks; commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 2716
    upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category.

(** * 1. Equalizers *)

Definition IsEqualizer {C : PreCategory} {a b E : C} (f g : hom a b) (e : hom E a) : Type
  := (cat_comp e f = cat_comp e g)
     * (forall (c : C) (h : hom c a), cat_comp h f = cat_comp h g
          -> Contr {k : hom c E & cat_comp k e = h}).

Global Instance ishprop_isequalizer `{Funext} {C : PreCategory} {a b E : C}
  (f g : hom a b) (e : hom E a) : IsHProp (IsEqualizer f g e).
Proof. unfold IsEqualizer. exact _. Qed.

(** * 2. Pullbacks *)

Definition IsPullback {C : PreCategory} {a b c P : C} (f : hom a c) (g : hom b c)
  (p1 : hom P a) (p2 : hom P b) : Type
  := (cat_comp p1 f = cat_comp p2 g)
     * (forall (d : C) (h : hom d a) (k : hom d b), cat_comp h f = cat_comp k g
          -> Contr {u : hom d P & prod (cat_comp u p1 = h) (cat_comp u p2 = k)}).

Global Instance ishprop_ispullback `{Funext} {C : PreCategory} {a b c P : C}
  (f : hom a c) (g : hom b c) (p1 : hom P a) (p2 : hom P b) : IsHProp (IsPullback f g p1 p2).
Proof. unfold IsPullback. exact _. Qed.

(** * 3. Sets *)

Section Sets.

  Context `{Funext}.

  Definition equalizer_hset {A B : HSet} (f g : A -> B) : HSet := Build_HSet {x : A & f x = g x}.

  Lemma isequalizer_hset {A B : HSet} (f g : A -> B)
    : IsEqualizer (C := hset_precategory) (E := equalizer_hset f g) f g pr1.
  Proof.
    split; [apply path_forall; intros [x q]; exact q |].
    intros c h p. change (f o h = g o h) in p.
    snapply Build_Contr.
    - exists (fun y => (h y; ap10 p y)). reflexivity.
    - intros [k q]. srapply path_sigma_hprop. cbn. apply path_forall. intro y.
      srapply path_sigma_hprop. exact (ap10 q y)^.
  Qed.

  Definition pullback_hset {A B Z : HSet} (f : A -> Z) (g : B -> Z) : HSet
    := Build_HSet {xy : A * B & f (fst xy) = g (snd xy)}.

  Lemma ispullback_hset {A B Z : HSet} (f : A -> Z) (g : B -> Z)
    : IsPullback (C := hset_precategory) (P := pullback_hset f g) f g
        (fun xy => fst xy.1) (fun xy => snd xy.1).
  Proof.
    split; [apply path_forall; intros [xy q]; exact q |].
    intros d h k p. change (f o h = g o k) in p.
    snapply Build_Contr.
    - exists (fun y => ((h y, k y); ap10 p y)). exact (idpath, idpath).
    - intros [u [q1 q2]]. srapply path_sigma_hprop. cbn. apply path_forall. intro y.
      srapply path_sigma_hprop. exact (path_prod' (ap10 q1 y) (ap10 q2 y))^.
  Qed.

  Example equalizer_hset_point {A B : HSet} (f g : A -> B) (x : A) (e : f x = g x)
    : equalizer_hset f g := (x; e).

End Sets.
