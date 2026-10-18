(** Monomorphisms and epimorphisms. A morphism [f] is monic when
    [g · f = h · f] forces [g = h], and epi when [f · g = f · h] does;
    both are propositions under Funext. Identities are monic and epi,
    composites of monics are monic and of epis epi, and if [f · g] is
    monic so is [f], and if it is epi so is [g]. Isomorphisms are both.
    A monic of [C] is an epi of the opposite precategory. Under Funext a
    map of sets is monic exactly when it is injective.

    Translated from UniMath CategoryTheory.Monics ([isMonic],
    [identity_isMonic], [isMonic_comp], [isMonic_postcomp],
    [is_iso_isMonic]) and CategoryTheory.Epis ([isEpi],
    [identity_isEpi], [isEpi_comp], [isEpi_precomp], [is_iso_isEpi]);
    the modules name no author; into the Coq-HoTT foundation. The sets
    characterisation from UniMath CategoryTheory.Categories.HSET.MonoEpiIso
    ([MonosAreInjective_HSET]), re-proved.

    Contents:
    1. Monics and epis
    2. Identities, composites, cancellation
    3. Isomorphisms and the opposite precategory
    4. Monics of sets

    Layer: Categories.
    Dependencies: Category, Iso; Hierarchy Operations, Notations; HoTT
    Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso.

(** * 1. Monics and epis *)

Section MonicEpi.

  Context {C : PreCategory}.

  Definition IsMonic {a b : C} (f : hom a b) : Type
    := forall (z : C) (g h : hom z a), cat_comp g f = cat_comp h f -> g = h.

  Definition IsEpi {a b : C} (f : hom a b) : Type
    := forall (z : C) (g h : hom b z), cat_comp f g = cat_comp f h -> g = h.

  Global Instance ishprop_ismonic `{Funext} {a b : C} (f : hom a b) : IsHProp (IsMonic f).
  Proof. unfold IsMonic. exact _. Defined.

  Global Instance ishprop_isepi `{Funext} {a b : C} (f : hom a b) : IsHProp (IsEpi f).
  Proof. unfold IsEpi. exact _. Defined.

  (** * 2. Identities, composites, cancellation *)

  Lemma ismonic_id (a : C) : IsMonic (cat_id a).
  Proof. intros z g h p. exact ((id_right g)^ @ p @ id_right h). Qed.

  Lemma isepi_id (a : C) : IsEpi (cat_id a).
  Proof. intros z g h p. exact ((id_left g)^ @ p @ id_left h). Qed.

  Lemma ismonic_comp {a b c : C} (f : hom a b) (g : hom b c)
    : IsMonic f -> IsMonic g -> IsMonic (cat_comp f g).
  Proof.
    intros mf mg z h k p. apply mf, mg.
    exact ((assoc h f g)^ @ p @ assoc k f g).
  Qed.

  Lemma isepi_comp {a b c : C} (f : hom a b) (g : hom b c)
    : IsEpi f -> IsEpi g -> IsEpi (cat_comp f g).
  Proof.
    intros ef eg z h k p. apply eg, ef.
    exact (assoc f g h @ p @ (assoc f g k)^).
  Qed.

  Lemma ismonic_cancel {a b c : C} (f : hom a b) (g : hom b c)
    : IsMonic (cat_comp f g) -> IsMonic f.
  Proof.
    intros m z h k p. apply m.
    exact (assoc h f g @ ap (fun w => cat_comp w g) p @ (assoc k f g)^).
  Qed.

  Lemma isepi_cancel {a b c : C} (f : hom a b) (g : hom b c)
    : IsEpi (cat_comp f g) -> IsEpi g.
  Proof.
    intros ep z h k p. apply ep.
    exact ((assoc f g h)^ @ ap (cat_comp f) p @ assoc f g k).
  Qed.

  (** * 3. Isomorphisms and the opposite precategory *)

  Lemma ismonic_iso {a b : C} (f : Iso a b) : IsMonic f.
  Proof.
    apply (ismonic_cancel f (iso_inv (iso_is_iso f))).
    rewrite (iso_sect (iso_is_iso f)). exact (ismonic_id a).
  Qed.

  Lemma isepi_iso {a b : C} (f : Iso a b) : IsEpi f.
  Proof.
    apply (isepi_cancel (iso_inv (iso_is_iso f)) f).
    rewrite (iso_retr (iso_is_iso f)). exact (isepi_id b).
  Qed.

End MonicEpi.

Example ismonic_opposite {C : PreCategory} {a b : C} (f : hom a b)
  : IsMonic f = @IsEpi (opposite C) b a f := idpath.

(** * 4. Monics of sets *)

Section Sets.

  Context `{Funext}.

  Theorem ismonic_hset {A B : HSet} (f : A -> B)
    : IsMonic (C := hset_precategory) (a := A) (b := B) f <-> (forall x y : A, f x = f y -> x = y).
  Proof.
    split.
    - intros m x y p.
      refine (ap10 (m (Build_HSet Unit) (fun _ => x) (fun _ => y) _) tt).
      exact (path_forall _ _ (fun _ => p)).
    - intros i z g h p. apply path_forall. intro u. exact (i _ _ (ap10 p u)).
  Qed.

End Sets.
