(** Natural models and split type-categories are equivalent, under
    Univalence. Over an object extension, a relation between
    term-structures and q-morphism structures, compatibility, in which
    each side has exactly one partner, is an equivalence; its functions
    are c1's q-morphisms of a natural model and c2a's section terms.
    With natural models as pairs of an object extension and a
    term-structure, and split type-categories as pairs of an object
    extension and a q-morphism structure, the equivalence of the two
    structures on a category follows.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Problems 3.16 and 3.18 with Constructions 3.17 and
    3.19 (page 9). The paper ends at categories with families, through
    its Constructions 3.7 and 3.10; here the chain ends at natural
    models, which [NaturalModelRoundTrip] relates to categories with
    families up to isomorphism.

    Contents:
    1. A relation with unique partners is an equivalence
    2. Term-structures and q-morphism structures
    3. Natural models and split type-categories

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor; TypeTheory CwF,
    NaturalModel, TypeCategory, TypeCategoryOfModel, SectionTerms,
    ModelOfTypeCategory, TermStructure, TermStructureIso; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModel TypeCategory TypeCategoryOfModel
  SectionTerms ModelOfTypeCategory TermStructure TermStructureIso.

(** * 1. A relation with unique partners is an equivalence *)

Definition equiv_contr_rel {A B : Type} (R : A -> B -> Type)
  (hA : forall a : A, Contr {b : B & R a b}) (hB : forall b : B, Contr {a : A & R a b})
  : A <~> B
  := equiv_sigma_contr (fun b => {a : A & R a b})
     oE equiv_sigma_symm (fun a b => R a b)
     oE (equiv_sigma_contr (fun a => {b : B & R a b}))^-1.

(** The partner of [a] is the centre of its contractible type. *)
Example equiv_contr_rel_apply {A B : Type} (R : A -> B -> Type)
  (hA : forall a : A, Contr {b : B & R a b}) (hB : forall b : B, Contr {a : A & R a b}) (a : A)
  : equiv_contr_rel R hA hB a = (@center _ (hA a)).1 := idpath.

(** Its value is the partner of [a]. *)
Lemma equiv_contr_rel_rel {A B : Type} (R : A -> B -> Type)
  (hA : forall a : A, Contr {b : B & R a b}) (hB : forall b : B, Contr {a : A & R a b}) (a : A)
  : R a (equiv_contr_rel R hA hB a).
Proof. exact (@center _ (hA a)).2. Qed.

Lemma equiv_contr_rel_inv_rel {A B : Type} (R : A -> B -> Type)
  (hA : forall a : A, Contr {b : B & R a b}) (hB : forall b : B, Contr {a : A & R a b}) (b : B)
  : R ((equiv_contr_rel R hA hB)^-1 b) b.
Proof.
  pose (a := (equiv_contr_rel R hA hB)^-1 b).
  exact (transport (R a) (eisretr (equiv_contr_rel R hA hB) b) (equiv_contr_rel_rel R hA hB a)).
Qed.

(** * 2. Term-structures and q-morphism structures *)

Section Structures.

  Context `{Univalence} {C : PreCategory} (Ty : Functor (opposite C) hset_precategory)
    (ext : forall Γ : C, Ty Γ -> C) (p : forall (Γ : C) (A : Ty Γ), hom (ext Γ A) Γ).

  Local Notation X := (Build_ObjExt _ C Ty ext p).

  Definition equiv_termstr_qmor_ext : TermStr X <~> QMor X
    := equiv_contr_rel (TsCompatible Ty ext p) (contr_tscompatible_qmor Ty ext p)
         (contr_tscompatible_ts Ty ext p).

  (** The function is c1's: the q-morphisms of the natural model. *)
  Theorem equiv_termstr_qmor_ext_apply (T : TermStr X)
    : equiv_termstr_qmor_ext T = nm_qmor (ts_nm X T).
  Proof.
    pose (hT := contr_tscompatible_qmor Ty ext p T).
    exact (ap pr1 (path_contr (equiv_termstr_qmor_ext T; equiv_contr_rel_rel _ _ _ T)
                     (nm_qmor (ts_nm X T); iscompatible_nm_qmor (ts_nm X T)))).
  Qed.

  (** Its inverse is c2a's: the section terms. *)
  Theorem equiv_termstr_qmor_ext_inv (Z : QMor X)
    : equiv_termstr_qmor_ext^-1 Z = stc_ts (Build_SplitTypeCat _ C X Z).
  Proof.
    pose (hZ := contr_tscompatible_ts Ty ext p Z).
    pose (r := equiv_contr_rel_inv_rel (TsCompatible Ty ext p) (contr_tscompatible_qmor Ty ext p)
                 (contr_tscompatible_ts Ty ext p) Z).
    exact (ap pr1 (path_contr ((equiv_termstr_qmor_ext^-1 Z; r)
                                : {T : TermStr X & TsCompatible Ty ext p T Z})
                     (stc_ts (Build_SplitTypeCat _ C X Z); tscompatible_stc_ts Ty ext p Z))).
  Qed.

End Structures.

(** Over any object extension. *)
Definition equiv_termstr_qmor `{Univalence} {C : PreCategory} (X : ObjExt C)
  : TermStr X <~> QMor X
  := match X as X0 return TermStr X0 <~> QMor X0 with
     | Build_ObjExt Ty ext p => equiv_termstr_qmor_ext Ty ext p
     end.

Example equiv_termstr_qmor_ext_eq `{Univalence} {C : PreCategory}
  (Ty : Functor (opposite C) hset_precategory) (ext : forall Γ : C, Ty Γ -> C)
  (p : forall (Γ : C) (A : Ty Γ), hom (ext Γ A) Γ)
  : equiv_termstr_qmor (Build_ObjExt _ C Ty ext p) = equiv_termstr_qmor_ext Ty ext p := idpath.

(** * 3. Natural models and split type-categories *)

Definition issig_split_type_cat `{Funext} (C : PreCategory)
  : {X : ObjExt C & QMor X} <~> SplitTypeCat C.
Proof.
  snapply (equiv_adjointify (fun W => Build_SplitTypeCat _ C W.1 W.2)
             (fun T => (stc_objext T; stc_qmor T))).
  - intros [X Z]. reflexivity.
  - intros [X Z]. reflexivity.
Defined. (* data: its two maps are read off by computation *)

Example issig_split_type_cat_apply `{Funext} {C : PreCategory} (X : ObjExt C) (Z : QMor X)
  : issig_split_type_cat C (X; Z) = Build_SplitTypeCat _ C X Z := idpath.

(** Natural models and split type-categories on [C] are equivalent. *)
Definition equiv_nm_split_type_cat `{Univalence} (C : PreCategory)
  : NaturalModel C <~> SplitTypeCat C
  := issig_split_type_cat C oE equiv_functor_sigma_id equiv_termstr_qmor oE equiv_nm_objext_ts.

(** The equivalence sends a natural model to its split type-category. *)
Theorem equiv_nm_split_type_cat_apply `{Univalence} {C : PreCategory} (M : NaturalModel C)
  : equiv_nm_split_type_cat C M = nm_split_type_cat M.
Proof.
  destruct M as [Ty Tm typ [ob proj el over repn]].
  exact (ap (Build_SplitTypeCat _ C _) (equiv_termstr_qmor_ext_apply Ty ob proj _)).
Qed.
