(** Existential quantification along a morphism: the image of a
    composite. Given chosen images and [u : a -> c], the subobject
    [∃_u S] of [c] is the image of [S]'s monic followed by [u]
    ([sub_exists]); in logic it is [∃x. S(x) ∧ u(x) = y]. With chosen
    pullbacks it is left adjoint to substitution: [∃_u S ≤ T] exactly
    when [S ≤ u^*T] ([sub_exists_adj]), with unit [S ≤ u^*∃_u S] and
    counit [∃_u u^*T ≤ T]. It is monotone. Along a monic [u] it is
    composition with [u] ([sub_exists_monic]); along the identity it
    does nothing, and along a composite it is quantification in turn
    ([sub_exists_comp]), each up to equivalence. In sets, [∃_u] sends
    a subset to the points merely hit from it.
    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.4.4, the proof of (i) ⇒ (iii)
    (pp. 258-259): "∐_u(m) = (Im(u ∘ m) ↣ J)", "simply u ∘ m if u is a
    mono (as in Observation 4.4.1)", and the bijective correspondence
    [∐_u(m) ≤ n] over [m ≤ u^*(n)]: "if m ≤ u^*(n), then u ∘ m factors
    through n and thus ∐_u(m), being the least mono for which this
    holds, satisfies ∐_u(m) ≤ n". Composition with a monic is shown to
    be [∃] only given chosen images ([sub_exists_monic]): Observation
    4.4.1 (pp. 256-257), the adjunction along monics without images
    and its Beck-Chevalley and Frobenius, is in [SubobjectMonic].

    Contents:
    1. Quantification along a morphism
    2. Left adjoint to substitution
    3. Monics, the identity and composites
    4. Sets

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category MonicEpi.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage.
Local Open Scope hierarchy_scope.

(** * 1. Quantification along a morphism *)

Section Exists.

  Context {C : PreCategory} (IM : Images C) {a c : C} (u : hom a c).

  (** [∃_u S]: the image of [S]'s monic followed by [u]. *)
  Definition sub_exists (S : Subobject a) : Subobject c
    := im_sub (IM _ _ (cat_comp (sub_mor S) u)).

  Definition sub_exists_factor (S : Subobject a)
    : FactorsThrough (cat_comp (sub_mor S) u) (sub_exists S)
    := im_factor _.

  Lemma sub_exists_le_iff (S : Subobject a) (T : Subobject c)
    : sub_exists S ≤ T <-> FactorsThrough (cat_comp (sub_mor S) u) T.
  Proof. exact (image_le_iff _ T). Qed.

  Lemma sub_exists_mono {S S' : Subobject a} : S ≤ S' -> sub_exists S ≤ sub_exists S'.
  Proof.
    intro s. apply (im_least _).
    refine (transport (fun v => FactorsThrough v _) _
              (factors_precomp s.1 (sub_exists_factor S'))).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w u) s.2).
  Qed.

End Exists.

Example sub_exists_mor {C : PreCategory} (IM : Images C) {a c : C} (u : hom a c)
  (S : Subobject a) : sub_mor (sub_exists IM u S) = sub_mor (im_sub (IM _ _ (cat_comp (sub_mor S) u)))
  := idpath.

Example sub_exists_factor_mor {C : PreCategory} (IM : Images C) {a c : C} (u : hom a c)
  (S : Subobject a) : (sub_exists_factor IM u S).1 = (im_factor (IM _ _ (cat_comp (sub_mor S) u))).1
  := idpath.

(** [∃_u] of the top is the image of [u], up to the identity. *)
Example sub_exists_top {C : PreCategory} (IM : Images C) {a c : C} (u : hom a c)
  : sub_exists IM u (sub_top a) = im_sub (IM _ _ (cat_comp (cat_id a) u)) := idpath.

(** * 2. Left adjoint to substitution *)

Section Adjunction.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C) {a c : C} (u : hom a c).

  Lemma sub_exists_adj (S : Subobject a) (T : Subobject c)
    : sub_exists IM u S ≤ T <-> S ≤ sub_pull PB u T.
  Proof.
    split.
    - intro e. destruct (factors_le (sub_exists_factor IM u S) e) as [k p].
      exact (sub_le_pull PB u k p^).
    - intro s. destruct (sub_pull_factor PB u s) as [k p].
      exact (im_least _ T (k; p^)).
  Qed.

  Lemma sub_exists_unit (S : Subobject a) : S ≤ sub_pull PB u (sub_exists IM u S).
  Proof. exact (fst (sub_exists_adj S _) (sub_le_refl _)). Qed.

  Lemma sub_exists_counit (T : Subobject c) : sub_exists IM u (sub_pull PB u T) ≤ T.
  Proof. exact (snd (sub_exists_adj _ T) (sub_le_refl _)). Qed.

End Adjunction.

(** * 3. Monics, the identity and composites *)

(** Composition with a monic. *)
Definition sub_postcomp {C : PreCategory} {a c : C} (u : hom a c) (mu : IsMonic u)
  (S : Subobject a) : Subobject c
  := Build_Subobject (sub_dom S) (cat_comp (sub_mor S) u) (ismonic_comp _ _ (sub_monic S) mu).

Example sub_postcomp_mor {C : PreCategory} {a c : C} (u : hom a c) (mu : IsMonic u)
  (S : Subobject a) : sub_mor (sub_postcomp u mu S) = cat_comp (sub_mor S) u := idpath.

Section Functorial.

  Context {C : PreCategory} (IM : Images C).

  Lemma sub_exists_monic {a c : C} (u : hom a c) (mu : IsMonic u) (S : Subobject a)
    : (sub_exists IM u S ≤ sub_postcomp u mu S) * (sub_postcomp u mu S ≤ sub_exists IM u S).
  Proof.
    split.
    - exact (im_least _ _ (sub_le_refl (sub_postcomp u mu S))).
    - exact (sub_exists_factor IM u S).
  Qed.

  Lemma sub_exists_id {a : C} (S : Subobject a)
    : (sub_exists IM (cat_id a) S ≤ S) * (S ≤ sub_exists IM (cat_id a) S).
  Proof.
    split.
    - exact (im_least _ S (cat_id _; id_left _ @ (id_right _)^)).
    - destruct (sub_exists_factor IM (cat_id a) S) as [k p]. exact (k; p @ id_right _).
  Qed.

  Lemma sub_exists_comp_le {a b c : C} (g : hom a b) (h : hom b c) (S : Subobject a)
    : sub_exists IM (cat_comp g h) S ≤ sub_exists IM h (sub_exists IM g S).
  Proof.
    apply (im_least _).
    destruct (sub_exists_factor IM g S) as [k p].
    refine (transport (fun v => FactorsThrough v _) _
              (factors_precomp k (sub_exists_factor IM h (sub_exists IM g S)))).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w h) p @ assoc' _ _ _).
  Qed.

  Lemma sub_exists_comp (PB : Pullbacks C) {a b c : C} (g : hom a b) (h : hom b c)
    (S : Subobject a)
    : (sub_exists IM (cat_comp g h) S ≤ sub_exists IM h (sub_exists IM g S))
      * (sub_exists IM h (sub_exists IM g S) ≤ sub_exists IM (cat_comp g h) S).
  Proof.
    split; [exact (sub_exists_comp_le g h S) |].
    apply (sub_exists_adj PB IM h), (sub_exists_adj PB IM g).
    exact (sub_le_trans (sub_exists_unit PB IM (cat_comp g h) S) (fst (sub_pull_comp PB g h _))).
  Qed.

End Functorial.

(** * 4. Sets *)

Example hset_exists_point `{Funext} {A B : HSet} (f : A -> B) (P : A -> Type)
  `{forall x, IsHProp (P x)} (x : A) (p : P x)
  : (sub_exists_factor hset_images (c := B) f (hset_subobject P)).1 (x; p)
    = (f x; tr ((x; p); idpath)) := idpath.

(** A point merely hit from the subset lies in its image. *)
Lemma hset_exists_mem `{Funext} {A B : HSet} (f : A -> B) (P : A -> Type)
  `{forall x, IsHProp (P x)} (y : B)
  : let S := sub_exists hset_images (c := B) f (hset_subobject P) in
    merely {x : A & prod (P x) (f x = y)} -> hfiber (sub_mor S : sub_dom S -> B) y.
Proof.
  intros S m. refine ((y; _); idpath).
  strip_truncations. destruct m as [x [p q]]. exact (tr ((x; p); q)).
Qed.
