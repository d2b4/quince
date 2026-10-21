(** A term-structure compatible with a q-morphism structure [Z] is
    isomorphic to the section terms of [Z]: a section [s] of [π_A] goes
    to the term [te_A[s]], and a term [t] to its type with the section
    [(1, t)]. Naturality is compatibility, [te_{f*A}[f*s] =
    te_A[q(f, A)][f*s] = te_A[f · s]], and the diagonal goes to the
    generic term since [δ_A · q(π_A, A) = 1]. So, under Univalence, the
    term-structures compatible with [Z] form a contractible type.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Construction 3.17 (page 9): "for each term-structure,
    the compatible q-morphism structure constructed above is in fact the
    unique compatible such structure, and vice versa"; this is the
    "vice versa".

    Contents:
    1. From sections to terms
    2. The isomorphism
    3. Uniqueness of compatible term-structures

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation;
    TypeTheory CwF, NaturalModel, TypeCategory, TypeCategoryLift,
    TypeCategoryOfModel, SectionTerms, ModelOfTypeCategory,
    TermStructure, TermStructurePath; Hierarchy Operations, Notations;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation.
From Quince.TypeTheory Require Import CwF NaturalModel TypeCategory TypeCategoryLift
  TypeCategoryOfModel SectionTerms ModelOfTypeCategory TermStructure TermStructurePath.

Section TermStructureIso.

  Context `{Funext} {C : PreCategory} (Ty : Functor (opposite C) hset_precategory)
    (ext : forall Γ : C, Ty Γ -> C) (p : forall (Γ : C) (A : Ty Γ), hom (ext Γ A) Γ)
    (Z : QMor (Build_ObjExt _ C Ty ext p)).

  Local Notation X := (Build_ObjExt _ C Ty ext p).
  Local Notation S := (Build_SplitTypeCat _ C X Z).

  Context (T : TermStr X) (hT : TsCompatible Ty ext p T Z).

  Local Notation M := (ts_nm X T).
  Local Notation Tm := (ts_tm T).

  (** * 1. From sections to terms *)

  (** [(A, s) ↦ te_A[s]]. *)
  Definition sec_to_tm {Γ : C} (a : stc_tm S Γ) : Tm Γ := ty_subst Tm a.2.1 (ts_te T Γ a.1).

  (** [t ↦ (A, (1, t))], for [t] of type [A]. *)
  Definition tm_to_sec {Γ : C} (t : Tm Γ) : stc_tm S Γ
    := (ts_typing T Γ t;
        (nm_pair M (cat_id Γ) t (ty_subst_id Ty _)^; nm_p_pair M (cat_id Γ) t _)).

  Example tm_to_sec_type {Γ : C} (t : Tm Γ) : (tm_to_sec t).1 = ts_typing T Γ t := idpath.

  (** [te_A[s]] has type [A]. *)
  Definition sec_to_tm_type {Γ : C} (a : stc_tm S Γ) : ts_typing T Γ (sec_to_tm a) = a.1
    := repn_over (ts_typing T) (p Γ a.1) (ts_te T Γ a.1) (ts_te_over T Γ a.1) a.2.1
       @ ap (fun u => ty_subst Ty u a.1) a.2.2 @ ty_subst_id Ty a.1.

  Lemma sec_to_tm_to_sec {Γ : C} (t : Tm Γ) : sec_to_tm (tm_to_sec t) = t.
  Proof. exact (nm_q_pair M _ t _). Qed.

  Lemma tm_to_sec_to_tm {Γ : C} (a : stc_tm S Γ) : tm_to_sec (sec_to_tm a) = a.
  Proof.
    apply (path_stc_tm S (sec_to_tm_type a)).
    destruct a as [A [s hs]]; cbn.
    apply (nm_hom_ext M).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (ext_delta_proj X _) @ _).
      exact (nm_p_pair M _ _ _ @ hs^).
    - refine (ty_subst_comp Tm _ _ _ @ ap (ty_subst Tm _) (nm_q_delta M _) @ _).
      exact (nm_q_pair M _ _ _).
  Qed.

  (** * 2. The isomorphism *)

  Definition equiv_sec_tm (Γ : C) : stc_tm S Γ <~> Tm Γ
    := equiv_adjointify sec_to_tm tm_to_sec sec_to_tm_to_sec tm_to_sec_to_tm.

  Example equiv_sec_tm_apply (Γ : C) (a : stc_tm S Γ) : equiv_sec_tm Γ a = sec_to_tm a := idpath.

  Lemma sec_to_tm_natural {Γ Γ' : C} (f : hom Γ' Γ) (a : stc_tm S Γ)
    : sec_to_tm (ty_subst (stc_tm S) f a) = ty_subst Tm f (sec_to_tm a).
  Proof.
    destruct a as [A s]. unfold sec_to_tm; cbn.
    refine (ap (ty_subst Tm _) (hT Γ Γ' f A)^ @ (ty_subst_comp Tm _ _ _)^ @ _).
    refine (ap (fun u => ty_subst Tm u _) (stc_sec_subst_q S f s) @ _).
    exact (ty_subst_comp Tm _ _ _).
  Qed.

  Lemma sec_to_tm_te (Γ : C) (A : Ty Γ) : sec_to_tm (stc_te S Γ A) = ts_te T Γ A.
  Proof.
    unfold sec_to_tm; cbn.
    refine (ap (ty_subst Tm _) (hT _ _ (p Γ A) A)^ @ (ty_subst_comp Tm _ _ _)^ @ _).
    refine (ap (fun u => ty_subst Tm u _) (qm_lift_q Z _ A _ _ _) @ _).
    exact (ty_subst_id Tm _).
  Qed.

  Definition tsiso_sec_tm : TsIso (stc_ts S) T
    := (equiv_sec_tm; ((@sec_to_tm_natural, @sec_to_tm_type), sec_to_tm_te)).

End TermStructureIso.

(** * 3. Uniqueness of compatible term-structures *)

(** Under Univalence, the term-structures compatible with [Z] form a
    contractible type, its centre the section terms of [Z]. *)
Theorem contr_tscompatible_ts `{Univalence} {C : PreCategory}
  (Ty : Functor (opposite C) hset_precategory) (ext : forall Γ : C, Ty Γ -> C)
  (p : forall (Γ : C) (A : Ty Γ), hom (ext Γ A) Γ) (Z : QMor (Build_ObjExt _ C Ty ext p))
  : Contr {T : TermStr (Build_ObjExt _ C Ty ext p) & TsCompatible Ty ext p T Z}.
Proof.
  snapply (Build_Contr _ (stc_ts (Build_SplitTypeCat _ C _ Z); tscompatible_stc_ts Ty ext p Z)).
  intros [T hT]. apply path_sigma_hprop.
  exact (path_tsiso _ T (tsiso_sec_tm Ty ext p Z T hT)).
Qed.
