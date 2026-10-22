(** Split type-categories as comprehension categories. Over an object
    extension structure [X] on [C], with types [Ty], the q-morphism
    structures on [X] are equivalent to the comprehension maps over the
    fibration of elements of [Ty] with extension [(Γ, A) ↦ Γ.A] and
    projection [π_A]. The map of [(s, e) : (Δ, B) -> (Γ, A)], with
    [e : s*A = B], is [Δ_{e⁻¹} · q(s, A)]; back, [q(s, A)] is the map of
    [(s, 1) : (Δ, s*A) -> (Γ, A)]. Every morphism of elements being
    cartesian, the pullback squares of the two agree, and the split laws
    of [q] are the functoriality of the comprehension. So a split
    type-category is a comprehension category over the elements of its
    types.

    Original, after Ahrens and Lumsdaine, "Displayed Categories", LMCS
    15(1) (2019), arXiv 1705.04296v4, Problem 6.3 (p. 20:13: a category
    with attributes induces a comprehension category with the same
    base) and Construction 6.4 (p. 20:14: its types as a discrete
    fibration), which credit Blanco, "Relating categorical approaches
    to type theory" (master's thesis, Nijmegen, 1991), Theorem 2.3.
    Jacobs, "Categorical Logic and Type Theory" (1999), Exercise
    10.4.6, p. 622, is the nearest there: a category with families
    gives a split full comprehension category. The type-categories are
    those of Ahrens, Lumsdaine and Voevodsky, arXiv 1705.04310v2,
    Definitions 3.3, 3.4 and 3.8.

    Contents:
    1. The comprehension maps of a q-morphism structure
    2. The q-morphism structure of comprehension maps
    3. The equivalence; the comprehension category of a split type-category

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, Elements, Equalizer,
    CartesianMorphism, ElementsFibration; TypeTheory CwF, TypeCategory,
    TypeCategoryLift, ComprehensionCat; Hierarchy Operations, Notations;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements Equalizer CartesianMorphism
  ElementsFibration.
From Quince.TypeTheory Require Import CwF TypeCategory TypeCategoryLift ComprehensionCat.

Section ComprehensionTypeCat.

  Context `{Funext} {C : PreCategory} (X : ObjExt C).

  Local Notation Ty := (ox_ty X).
  Local Notation E := (elements_total Ty).
  Local Notation p := (elements_proj Ty).

  Definition elements_ext (a : E) : C := ox_ext X a.1 a.2.

  Definition elements_ext_proj (a : E) : hom (elements_ext a) (p a) := ox_proj X a.1 a.2.

  Local Notation CM := (CompMor p elements_ext elements_ext_proj).

  (** * 1. The comprehension maps of a q-morphism structure *)

  Definition compmor_qmor_mor (Z : QMor X) {a b : E} (m : hom a b)
    : hom (elements_ext a) (elements_ext b)
    := cat_comp (ext_delta X m.2^) (qm_q Z m.1 b.2).

  Section Laws.

    Context (Z : QMor X) {Θ Δ Γ : C} {A : Ty Γ} {B : Ty Δ} {D : Ty Θ}.

    Lemma compmor_qmor_square (s : hom Δ Γ) (e : ty_subst Ty s A = B)
      : cat_comp (cat_comp (ext_delta X e^) (qm_q Z s A)) (ox_proj X Γ A)
        = cat_comp (ox_proj X Δ B) s.
    Proof.
      destruct e. refine ((assoc _ _ _)^ @ ap (cat_comp _) (qm_comm Z s A) @ assoc _ _ _ @ _).
      exact (ap (fun k => cat_comp k s) (ext_delta_proj X _)).
    Qed.

    Lemma compmor_qmor_comp (u : hom Θ Δ) (s : hom Δ Γ) (e₁ : ty_subst Ty u B = D)
      (e₂ : ty_subst Ty s A = B) (e : ty_subst Ty (cat_comp u s) A = D)
      : cat_comp (ext_delta X e^) (qm_q Z (cat_comp u s) A)
        = cat_comp (cat_comp (ext_delta X e₁^) (qm_q Z u B)) (cat_comp (ext_delta X e₂^) (qm_q Z s A)).
    Proof.
      destruct e₂, e₁. cbn. rewrite (qm_comp Z), assoc, ext_delta_concat, ext_delta_loop, !id_left.
      reflexivity.
    Qed.

    Lemma compmor_qmor_pullback (s : hom Δ Γ) (e : ty_subst Ty s A = B)
      : IsPullback (ox_proj X Γ A) s (cat_comp (ext_delta X e^) (qm_q Z s A)) (ox_proj X Δ B).
    Proof.
      destruct e. exact (transport (fun k => IsPullback _ _ k _) (id_left _)^ (qm_pullback Z s A)).
    Qed.

  End Laws.

  Definition compmor_qmor (Z : QMor X) : CM.
  Proof.
    snapply (@Build_CompMor _ _ p elements_ext elements_ext_proj (fun a b m => compmor_qmor_mor Z m)).
    - intros [Δ B] [Γ A] [s e]. exact (compmor_qmor_square Z s e).
    - intros [Γ A]. unfold compmor_qmor_mor. cbn.
      rewrite (qm_id Z), ext_delta_concat. exact (ext_delta_loop X _).
    - intros [Θ D] [Δ B] [Γ A] [u e₁] [s e₂]. exact (compmor_qmor_comp Z u s e₁ e₂ _).
    - intros [Δ B] [Γ A] [s e] _. exact (compmor_qmor_pullback Z s e).
  Defined. (* data: its maps are computed with *)

  Example compmor_qmor_canonical (Z : QMor X) {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ)
    : cm_mor (compmor_qmor Z) (elements_total_mor Ty s A) = cat_comp (cat_id _) (qm_q Z s A)
    := idpath.

  (** * 2. The q-morphism structure of comprehension maps *)

  (** A comprehension map of [(s, e)] is [Δ_{e⁻¹}] before that of
      [(s, 1)]. *)
  Lemma cm_mor_delta (W : CM) {Δ Γ : C} {A : Ty Γ} {B : Ty Δ} (s : hom Δ Γ)
    (e : ty_subst Ty s A = B)
    : cm_mor W (e' := (Δ; B)) (e := (Γ; A)) (s; e)
      = cat_comp (ext_delta X e^) (cm_mor W (elements_total_mor Ty s A)).
  Proof. destruct e. exact (id_left _)^. Qed.

  (** [Δ_e · u = v] from [u = Δ_{e⁻¹} · v]. *)
  Lemma ext_delta_solve {Γ d : C} {A B : Ty Γ} (e : B = A) (u : hom (ox_ext X Γ A) d)
    (v : hom (ox_ext X Γ B) d)
    : u = cat_comp (ext_delta X e^) v -> v = cat_comp (ext_delta X e) u.
  Proof.
    intro r. destruct e. refine (_ @ ap (cat_comp _) r^). exact (id_left _ @ id_left _)^.
  Qed.

  Definition qmor_compmor (W : CM) : QMor X.
  Proof.
    snapply (@Build_QMor _ _ X (fun Γ Δ s A => cm_mor W (elements_total_mor Ty s A))).
    - intros Γ Δ s A. exact (cm_pullback W (elements_total_mor Ty s A) (iscartesian_elements_proj Ty _)).
    - intros Γ A. refine (ext_delta_solve _ _ _ ((cm_id W (Γ; A))^ @ cm_mor_delta W _ _) @ _).
      refine (id_right _ @ ext_delta_irrel X _ _).
    - intros Γ Δ Θ s u A.
      refine (ext_delta_solve _ _ _ ((cm_comp W (elements_total_mor Ty u _)
                (elements_total_mor Ty s A))^ @ cm_mor_delta W _ _) @ _).
      exact (ap (fun k => cat_comp k _) (ext_delta_irrel X _ _)).
  Defined. (* data: its maps are computed with *)

  Example qmor_compmor_q (W : CM) {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ)
    : qm_q (qmor_compmor W) s A = cm_mor W (elements_total_mor Ty s A) := idpath.

  (** * 3. The equivalence; the comprehension category of a split type-category *)

  Theorem equiv_qmor_compmor : QMor X <~> CM.
  Proof.
    snapply (equiv_adjointify compmor_qmor qmor_compmor).
    - intro W. apply path_compmor. intros [Δ B] [Γ A] [s e].
      exact (cm_mor_delta W s e)^.
    - intro Z. apply path_qmor. intros Γ Δ s A. exact (id_left _).
  Defined. (* data: the two constructions, computed with *)

End ComprehensionTypeCat.

Definition comprehension_cat_typecat `{Funext} {C : PreCategory} (T : SplitTypeCat C)
  : ComprehensionCat C
  := Build_ComprehensionCat C (elements_total (ox_ty (stc_objext T)))
       (elements_proj (ox_ty (stc_objext T))) (cleaving_elements_proj (ox_ty (stc_objext T)))
       (@Build_ComprehensionStr _ _ _ (elements_ext (stc_objext T))
          (elements_ext_proj (stc_objext T)) (compmor_qmor (stc_objext T) (stc_qmor T))).

Example comprehension_cat_typecat_ext `{Funext} {C : PreCategory} (T : SplitTypeCat C)
  (Γ : C) (A : ox_ty (stc_objext T) Γ)
  : cs_ext (cc_str (comprehension_cat_typecat T)) (Γ; A) = ox_ext (stc_objext T) Γ A := idpath.
