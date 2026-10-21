(** Split type-categories. An object extension structure on [C] is a
    presheaf [Ty] of types with, for each type [A] in [Γ], an object
    [Γ.A] and a projection [π_A : Γ.A -> Γ]. Over it, a q-morphism
    structure gives for each [f : Γ' -> Γ] a map
    [q(f, A) : Γ'.f*A -> Γ.A] over [f] whose square with the two
    projections is a pullback, with [q(1, A) = Δ] and
    [q(f' f, A) = Δ · q(f', f*A) · q(f, A)], where [Δ] is the map
    between the extensions by equal types, [Δ_e : Γ.B -> Γ.A] for
    [e : B = A]. A split type-category is the two together.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Definition 3.3 (pages 6-7), after Pitts and Cartmell,
    in the regrouped form of Definitions 3.4 and 3.8 (pages 7-8) and
    Construction 3.10; [Δ] is Definition 3.2, by path induction here
    rather than [idtoiso]. Splitness (items 7 to 9 (a)) is the
    functoriality of [Ty], and items 8 (b) and 9 (b) are [qm_id] and
    [qm_comp].

    Contents:
    1. Object extension structures
    2. Maps between extensions by equal types
    3. q-morphism structures and split type-categories

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, Equalizer; TypeTheory
    CwF; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Equalizer.
From Quince.TypeTheory Require Import CwF.

(** * 1. Object extension structures *)

Record ObjExt `{Funext} (C : PreCategory) := {
  ox_ty : Functor (opposite C) hset_precategory ;
  ox_ext : forall Γ : C, ox_ty Γ -> C ;
  ox_proj : forall (Γ : C) (A : ox_ty Γ), hom (ox_ext Γ A) Γ }.

Arguments ox_ty {_ C} X : rename.
Arguments ox_ext {_ C} X Γ A : rename.
Arguments ox_proj {_ C} X Γ A : rename.

(** * 2. Maps between extensions by equal types *)

Section Delta.

  Context `{Funext} {C : PreCategory} (X : ObjExt C).

  (** [Δ_e : Γ.B -> Γ.A] for [e : B = A]. *)
  Definition ext_delta {Γ : C} {A B : ox_ty X Γ} (e : B = A) : hom (ox_ext X Γ B) (ox_ext X Γ A)
    := match e with idpath => cat_id _ end.

  Example ext_delta_idpath {Γ : C} (A : ox_ty X Γ) : ext_delta (idpath A) = cat_id _ := idpath.

  (** [Δ_e · π_A = π_B]. *)
  Lemma ext_delta_proj {Γ : C} {A B : ox_ty X Γ} (e : B = A)
    : cat_comp (ext_delta e) (ox_proj X Γ A) = ox_proj X Γ B.
  Proof. destruct e. exact (id_left _). Qed.

  (** [Δ] depends only on its endpoints, the types forming a set. *)
  Lemma ext_delta_irrel {Γ : C} {A B : ox_ty X Γ} (e e' : B = A) : ext_delta e = ext_delta e'.
  Proof. exact (ap ext_delta (path_ishprop e e')). Qed.

End Delta.

(** * 3. q-morphism structures and split type-categories *)

Section QMorphisms.

  Context `{Funext} {C : PreCategory} (X : ObjExt C).

  Local Notation Ty := (ox_ty X).

  (** [q(f, A) : Γ'.f*A -> Γ.A] for [f : Γ' -> Γ], with its pullback
      square and the split laws. *)
  Record QMor := {
    qm_q : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : Ty Γ),
      hom (ox_ext X Γ' (ty_subst Ty f A)) (ox_ext X Γ A) ;
    qm_pullback : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : Ty Γ),
      IsPullback (ox_proj X Γ A) f (qm_q Γ Γ' f A) (ox_proj X Γ' (ty_subst Ty f A)) ;
    qm_id : forall (Γ : C) (A : Ty Γ), qm_q Γ Γ (cat_id Γ) A = ext_delta X (ty_subst_id Ty A) ;
    qm_comp : forall (Γ Γ' Γ'' : C) (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : Ty Γ),
      qm_q Γ Γ'' (cat_comp f' f) A
      = cat_comp (ext_delta X (ty_subst_comp Ty f' f A))
          (cat_comp (qm_q Γ' Γ'' f' (ty_subst Ty f A)) (qm_q Γ Γ' f A)) }.

End QMorphisms.

Arguments qm_q {_ C X} Z {Γ Γ'} f A : rename.
Arguments qm_pullback {_ C X} Z {Γ Γ'} f A : rename.
Arguments qm_id {_ C X} Z Γ A : rename.
Arguments qm_comp {_ C X} Z {Γ Γ' Γ''} f f' A : rename.

(** [q(f, A)] lies over [f]. *)
Lemma qm_comm `{Funext} {C : PreCategory} {X : ObjExt C} (Z : QMor X) {Γ Γ' : C} (f : hom Γ' Γ)
  (A : ox_ty X Γ)
  : cat_comp (qm_q Z f A) (ox_proj X Γ A) = cat_comp (ox_proj X Γ' (ty_subst (ox_ty X) f A)) f.
Proof. exact (fst (qm_pullback Z f A)). Qed.

Definition issig_qmor `{Funext} {C : PreCategory} (X : ObjExt C) : _ <~> QMor X := ltac:(issig).

(** q-morphism structures are equal when their maps are: the rest is
    property. *)
Lemma path_qmor `{Funext} {C : PreCategory} {X : ObjExt C} (Z Z' : QMor X)
  (e : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : ox_ty X Γ), qm_q Z f A = qm_q Z' f A)
  : Z = Z'.
Proof.
  apply ((equiv_ap' (issig_qmor X)^-1 Z Z')^-1). apply path_sigma_hprop.
  apply path_forall; intro Γ. apply path_forall; intro Γ'.
  apply path_forall; intro f. apply path_forall; intro A. exact (e Γ Γ' f A).
Qed.

Record SplitTypeCat `{Funext} (C : PreCategory) := {
  stc_objext : ObjExt C ;
  stc_qmor : QMor stc_objext }.

Arguments stc_objext {_ C} T : rename.
Arguments stc_qmor {_ C} T : rename.
