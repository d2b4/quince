(** The presheaf of terms of a split type-category. A term in [Γ] is a
    type [A] in [Γ] with a section [s : Γ -> Γ.A] of [π_A]; along
    [f : Γ' -> Γ] it becomes the type [f*A] with the section of
    [π_{f*A}] lifted from [(f · s, 1)] through the square of
    [q(f, A)]. The first projection is a natural transformation to the
    presheaf of types, the typing of the natural model built in
    [ModelOfTypeCategory].

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Construction 3.15 (page 9): "[Tm(Γ)] is the set of
    pairs [(A, s)] ... Its functorial action [f*] involves pulling back
    sections along the pullback squares given by the q-morphism
    structure". The functor laws, which the paper leaves to its
    formalization, come from the split laws [qm_id] and [qm_comp].

    Contents:
    1. Sections and terms
    2. Substitution in terms
    3. The functor laws
    4. The presheaf of terms and its typing

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Equalizer; TypeTheory CwF, TypeCategory, TypeCategoryLift; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Equalizer.
From Quince.TypeTheory Require Import CwF TypeCategory TypeCategoryLift.

Section SectionTerms.

  Context `{Funext} {C : PreCategory} (T : SplitTypeCat C).

  Local Notation X := (stc_objext T).
  Local Notation Z := (stc_qmor T).
  Local Notation Ty := (ox_ty X).

  (** * 1. Sections and terms *)

  (** Sections of [π_A]. *)
  Definition ExtSection (Γ : C) (A : Ty Γ) : Type
    := {s : hom Γ (ox_ext X Γ A) & cat_comp s (ox_proj X Γ A) = cat_id Γ}.

  Definition stc_tm_set (Γ : C) : HSet := Build_HSet {A : Ty Γ & ExtSection Γ A}.

  (** Terms are equal when their types are, along a path whose [Δ]
      carries one section to the other. *)
  Lemma path_stc_tm {Γ : C} {A B : Ty Γ} (e : A = B) (s : ExtSection Γ A) (t : ExtSection Γ B)
    (h : cat_comp s.1 (ext_delta X e) = t.1)
    : ((A; s) : stc_tm_set Γ) = (B; t).
  Proof.
    destruct e. apply (path_sigma' _ idpath). apply path_sigma_hprop.
    exact ((id_right _)^ @ h).
  Qed.

  (** * 2. Substitution in terms *)

  Definition stc_sec_comm {Γ Γ' : C} (f : hom Γ' Γ) {A : Ty Γ} (s : ExtSection Γ A)
    : cat_comp (cat_comp f s.1) (ox_proj X Γ A) = cat_comp (cat_id Γ') f
    := assoc' _ _ _ @ ap (cat_comp f) s.2 @ id_right f @ (id_left f)^.

  (** [f*s], the section of [π_{f*A}] lifted from [(f · s, 1)]. *)
  Definition stc_sec_subst {Γ Γ' : C} (f : hom Γ' Γ) {A : Ty Γ} (s : ExtSection Γ A)
    : ExtSection Γ' (ty_subst Ty f A)
    := (qm_lift Z f A (cat_comp f s.1) (cat_id Γ') (stc_sec_comm f s);
        qm_lift_proj Z f A _ _ _).

  Definition stc_tm_subst {Γ Γ' : C} (f : hom Γ' Γ) (a : stc_tm_set Γ) : stc_tm_set Γ'
    := (ty_subst Ty f a.1; stc_sec_subst f a.2).

  Example stc_tm_subst_type {Γ Γ' : C} (f : hom Γ' Γ) (a : stc_tm_set Γ)
    : (stc_tm_subst f a).1 = ty_subst Ty f a.1 := idpath.

  Lemma stc_sec_subst_q {Γ Γ' : C} (f : hom Γ' Γ) {A : Ty Γ} (s : ExtSection Γ A)
    : cat_comp (stc_sec_subst f s).1 (qm_q Z f A) = cat_comp f s.1.
  Proof. exact (qm_lift_q Z f A _ _ _). Qed.

  (** * 3. The functor laws *)

  Lemma stc_tm_subst_id {Γ : C} (a : stc_tm_set Γ) : stc_tm_subst (cat_id Γ) a = a.
  Proof.
    destruct a as [A s]. apply (path_stc_tm (ty_subst_id Ty A)).
    refine (ap (cat_comp _) (qm_id Z Γ A)^ @ _).
    exact (stc_sec_subst_q _ s @ id_left _).
  Qed.

  Lemma stc_tm_subst_comp {Γ Γ' Γ'' : C} (f : hom Γ' Γ) (f' : hom Γ'' Γ') (a : stc_tm_set Γ)
    : stc_tm_subst (cat_comp f' f) a = stc_tm_subst f' (stc_tm_subst f a).
  Proof.
    destruct a as [A s]. apply (path_stc_tm (ty_subst_comp Ty f' f A)); cbn.
    apply (qm_hom_ext Z f' (ty_subst Ty f A)).
    - rewrite qm_lift_q. apply (qm_hom_ext Z f A).
      + rewrite !assoc', <- (qm_comp Z f f' A), !qm_lift_q. exact (assoc' _ _ _).
      + rewrite !assoc', (qm_comm Z f' (ty_subst Ty f A)).
        rewrite (assoc (ext_delta _ _)), ext_delta_proj, assoc, !qm_lift_proj, id_left.
        exact (id_right _)^.
    - rewrite !assoc', ext_delta_proj, !qm_lift_proj. reflexivity.
  Qed.

  (** * 4. The presheaf of terms and its typing *)

  Definition stc_tm : Functor (opposite C) hset_precategory.
  Proof.
    snapply (Build_Functor (opposite C) hset_precategory stc_tm_set
               (fun Γ Γ' (f : hom Γ' Γ) => stc_tm_subst f)).
    - intro Γ. apply path_forall. exact stc_tm_subst_id.
    - intros Γ Γ' Γ'' f f'. apply path_forall. exact (stc_tm_subst_comp f f').
  Defined. (* data: the functor, its action [stc_tm_fmor] by computation *)

  Example stc_tm_fmor {Γ Γ' : C} (f : hom Γ' Γ) (a : stc_tm Γ)
    : ty_subst stc_tm f a = stc_tm_subst f a := idpath.

  (** The type of a term. *)
  Definition stc_typing : NatTrans stc_tm Ty.
  Proof.
    snapply (Build_NatTrans _ _ stc_tm Ty (fun Γ (a : stc_tm Γ) => a.1)).
    intros Γ Γ' f. reflexivity.
  Defined. (* data: the components, used by [stc_typing_subst] *)

  Example stc_typing_subst {Γ Γ' : C} (f : hom Γ' Γ) (a : stc_tm Γ)
    : stc_typing Γ' (ty_subst stc_tm f a) = ty_subst Ty f (stc_typing Γ a) := idpath.

End SectionTerms.
