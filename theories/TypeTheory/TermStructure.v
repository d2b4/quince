(** Term-structures over an object extension. A term-structure over
    [X] is a presheaf of terms with a typing into the types of [X], and
    a generic term [te_A] in [Γ.A] of type [π_A*A] making the typing
    representable with the extensions and projections of [X]. A natural
    model is exactly an object extension with a term-structure. A
    term-structure is compatible with a q-morphism structure [Z] when
    [te_A[q(f, A)] = te_{f*A}]; for each term-structure the compatible
    [Z] are a contractible type, and the section terms of [Z] are one
    term-structure compatible with it.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Definitions 3.5 and 3.11 (pages 7-8) and Problem 3.16
    (page 9), the pair types of its second paragraph. A term-structure
    keeps the representability of [NaturalModel] with its object part
    fixed, so a natural model is a pair by reshuffling; over an object
    extension written as [Build_ObjExt Ty ext p], the extension of the
    natural model of a term-structure is that one by computation, as
    c1's statements need.

    Contents:
    1. Term-structures
    2. Natural models as pairs
    3. Compatibility

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Equalizer; TypeTheory CwF, NaturalModel, TypeCategory,
    TypeCategoryOfModel, SectionTerms, ModelOfTypeCategory; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Equalizer.
From Quince.TypeTheory Require Import CwF NaturalModel TypeCategory TypeCategoryOfModel
  SectionTerms ModelOfTypeCategory.

(** * 1. Term-structures *)

Record TermStr `{Funext} {C : PreCategory} (X : ObjExt C) := {
  ts_tm : Functor (opposite C) hset_precategory ;
  ts_typing : NatTrans ts_tm (ox_ty X) ;
  ts_te : forall (Γ : C) (A : ox_ty X Γ), ts_tm (ox_ext X Γ A) ;
  ts_te_over : forall (Γ : C) (A : ox_ty X Γ),
    ts_typing _ (ts_te Γ A) = ty_subst (ox_ty X) (ox_proj X Γ A) A ;
  ts_repn : forall (Γ : C) (A : ox_ty X Γ) (d : C),
    IsEquiv (repn_map ts_typing (ox_proj X Γ A) (ts_te Γ A) (ts_te_over Γ A) d) }.

Arguments ts_tm {_ C X} T : rename.
Arguments ts_typing {_ C X} T : rename.
Arguments ts_te {_ C X} T Γ A : rename.
Arguments ts_te_over {_ C X} T Γ A : rename.
Arguments ts_repn {_ C X} T Γ A d : rename.

(** * 2. Natural models as pairs *)

Section Pairs.

  Context `{Funext} {C : PreCategory}.

  Definition ts_nm (X : ObjExt C) (T : TermStr X) : NaturalModel C
    := Build_NaturalModel _ C (ox_ty X) (ts_tm T) (ts_typing T)
         (@Build_Representability _ C _ _ (ts_typing T) (ox_ext X) (ox_proj X) (ts_te T)
            (ts_te_over T) (ts_repn T)).

  Example ts_nm_q (X : ObjExt C) (T : TermStr X) (Γ : C) (A : ox_ty X Γ)
    : nm_q (ts_nm X T) Γ A = ts_te T Γ A := idpath.

  Definition nm_ts (M : NaturalModel C) : TermStr (nm_objext M)
    := Build_TermStr _ C (nm_objext M) (nm_tm M) (nm_typing M) (nm_q M) (nm_q_type M)
         (repn_equiv (nm_repn M)).

  Example nm_ts_te (M : NaturalModel C) (Γ : C) (A : nm_ty M Γ)
    : ts_te (nm_ts M) Γ A = nm_q M Γ A := idpath.

  (** A natural model is an object extension with a term-structure. *)
  Definition equiv_nm_objext_ts : NaturalModel C <~> {X : ObjExt C & TermStr X}.
  Proof.
    snapply (equiv_adjointify (fun M => (nm_objext M; nm_ts M)) (fun W => ts_nm W.1 W.2)).
    - intros [[Ty ext p] [tm typ te over repn]]. reflexivity.
    - intros [Ty tm typ [ob proj el over repn]]. reflexivity.
  Defined. (* data: its two maps are read off by computation *)

  Example equiv_nm_objext_ts_proj (M : NaturalModel C) (Γ : C) (A : nm_ty M Γ)
    : ox_proj (equiv_nm_objext_ts M).1 Γ A = nm_p M Γ A := idpath.

  (** The section terms of a split type-category. *)
  Definition stc_ts (T : SplitTypeCat C) : TermStr (stc_objext T)
    := Build_TermStr _ C (stc_objext T) (stc_tm T) (stc_typing T) (stc_te T) (fun _ _ => idpath)
         (isequiv_stc_repn_map T).

  Example stc_ts_te (T : SplitTypeCat C) (Γ : C) (A : ox_ty (stc_objext T) Γ)
    : ts_te (stc_ts T) Γ A = stc_te T Γ A := idpath.

End Pairs.

(** * 3. Compatibility *)

Section Compatible.

  Context `{Funext} {C : PreCategory} (Ty : Functor (opposite C) hset_precategory)
    (ext : forall Γ : C, Ty Γ -> C) (p : forall (Γ : C) (A : Ty Γ), hom (ext Γ A) Γ).

  Local Notation X := (Build_ObjExt _ C Ty ext p).

  (** [te_A[q(f, A)] = te_{f*A}]; for [ts_nm X T] it is c1's
      [IsCompatible]. *)
  Definition TsCompatible (T : TermStr X) (Z : QMor X) : Type
    := forall (Γ Γ' : C) (f : hom Γ' Γ) (A : Ty Γ),
         ty_subst (ts_tm T) (qm_q Z f A) (ts_te T Γ A) = ts_te T Γ' (ty_subst Ty f A).

  Example tscompatible_iscompatible (T : TermStr X) (Z : QMor X)
    : TsCompatible T Z = IsCompatible (ts_nm X T) Z := idpath.

  Global Instance ishprop_tscompatible (T : TermStr X) (Z : QMor X) : IsHProp (TsCompatible T Z).
  Proof. unfold TsCompatible. exact _. Qed.

  (** For each term-structure the compatible q-morphism structures form
      a contractible type. *)
  Theorem contr_tscompatible_qmor (T : TermStr X) : Contr {Z : QMor X & TsCompatible T Z}.
  Proof. exact (contr_compatible_qmor (ts_nm X T)). Qed.

  (** The section terms of [Z] are compatible with [Z]. *)
  Lemma tscompatible_stc_ts (Z : QMor X) : TsCompatible (stc_ts (Build_SplitTypeCat _ C X Z)) Z.
  Proof. intros Γ Γ' f A. exact (stc_te_q (Build_SplitTypeCat _ C X Z) f A). Qed.

End Compatible.
