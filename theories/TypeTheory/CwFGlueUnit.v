(** Unit types and a base type in the glued cwf. For a pseudo
    cwf-morphism [Q : N -> M] with functor of contexts [F] that preserves
    unit types up to isomorphism, [Q(1_X) ≅ 1_{FX}], the glued unit type
    over [(Γ, X, φ)] is [(1_Γ, 1_X, ψ)], with [ψ : 1_Γ = 1_{FX}[φ] ≅ Q(1_X)[φ]]
    ([glue_unit_ty]). Any two morphisms of types into a type isomorphic to
    a unit type are equal, its terms in every context being unique
    ([contr_ty_hom_unit]); so the glued unit type is stable under
    substitution, and its glued terms are unique, since each of [a], [b]
    and the condition [ψ(a) = Q(b)[φ]] is. This is a unit structure on
    [Gl(Q)] ([glue_unit]). A base type [o'] of [M] and [o] of [N] with
    [Q(o) ≅ o'[!⁻¹]] give the glued base type [(o', o, ψ)] over the
    terminal glued context ([glue_base]), [ψ] from [!⁻¹ ∘ φ = id] on the
    terminal context of [M]. Both projections of [Gl(Q)] preserve the
    unit types and the base type on the nose.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical Methods
    in Computer Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1
    (pages 11-12), in place of that paper's induction on the rules.

    Contents:
    1. Types isomorphic to a unit type
    2. The glued unit type
    3. The glued base type

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPseudoMor CwFUnit
  CwFMorUnitId CwFPseudoPreserves CwFGlueTy CwFGlueTm CwFGlueExt CwFGlue.

(** * 1. Types isomorphic to a unit type *)

Section UnitIso.

  Context `{Funext} {C : PreCategory} {M : CwF C} (U : UnitStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** A type isomorphic to [1] has exactly one term. *)
  Lemma contr_tm_unit_iso {Γ : C} {B : Ty Γ} (i : Iso (C := ty_precategory M Γ) B (unit_ty U Γ))
    : Contr (Tm (Γ; B)).
  Proof.
    pose proof (unit_tm_contr U Γ). exact (contr_equiv' _ (ty_iso_tm M Γ i)^-1).
  Qed.

  (** [B[s] ≅ 1[s] = 1]. *)
  Definition unit_iso_subst {Γ Δ : C} (s : hom Δ Γ) {B : Ty Γ}
    (i : Iso (C := ty_precategory M Γ) B (unit_ty U Γ))
    : Iso (C := ty_precategory M Δ) (ty_subst Ty s B) (unit_ty U Δ)
    := iso_comp (functor_on_iso (ty_subst_functor M s) i)
         (idtoiso (C := ty_precategory M Δ) (unit_ty_subst U s)).

  Example unit_iso_subst_mor {Γ Δ : C} (s : hom Δ Γ) {B : Ty Γ}
    (i : Iso (C := ty_precategory M Γ) B (unit_ty U Γ))
    : iso_mor (unit_iso_subst s i)
      = ty_comp M Δ (ty_subst_hom M s (iso_mor i))
          (iso_mor (idtoiso (C := ty_precategory M Δ) (unit_ty_subst U s)))
    := idpath.

  (** There is exactly one morphism of types into a type isomorphic to [1]. *)
  Lemma contr_ty_hom_unit {Γ : C} (A : Ty Γ) {B : Ty Γ}
    (i : Iso (C := ty_precategory M Γ) B (unit_ty U Γ))
    : Contr (ty_hom M Γ A B).
  Proof.
    refine (contr_equiv' _ (ty_hom_tm M Γ A B)^-1).
    exact (contr_tm_unit_iso (unit_iso_subst (cwf_p M Γ A) i)).
  Qed.

End UnitIso.

Section Glue.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmM := (cwf_tm M).
  Local Notation TmN := (cwf_tm N).
  Local Notation TyIso Γ := (Iso (C := ty_precategory M Γ)).

  (** * 2. The glued unit type *)

  Section Unit.

    Context (U : UnitStr N) (U' : UnitStr M) (h : PseudoPreservesUnit P U U').

    (** [Q(1_X)[φ] ≅ 1_{FX}[φ] = 1_Γ]. *)
    Definition glue_unit_iso_inv (x : glue_ctx P)
      : TyIso x.1 (ty_subst TyM x.2.2 (pm_ty P (unit_ty U x.2.1))) (unit_ty U' x.1)
      := unit_iso_subst U' x.2.2 (h x.2.1).

    Definition glue_unit_ty (x : glue_ctx P) : GlueTy P x
      := (unit_ty U' x.1; (unit_ty U x.2.1; iso_inverse (glue_unit_iso_inv x))).

    Example glue_unit_ty_base (x : glue_ctx P) : (glue_unit_ty x).2.1 = unit_ty U x.2.1 := idpath.

    Lemma glue_unit_subst {x y : glue_ctx P} (m : hom y x)
      : cwf_glue_subst P m (glue_unit_ty x) = glue_unit_ty y.
    Proof.
      srapply path_glue_ty.
      - exact (unit_ty_subst U' (fst m.1)).
      - exact (unit_ty_subst U (snd m.1)).
      - exact (@path_contr _ (contr_ty_hom_unit U' _ (glue_unit_iso_inv y)) _ _).
    Qed.

    (** A glued term of the glued unit type is unique. *)
    Lemma contr_glue_unit_el (x : glue_ctx P) : Contr (GlueEl P x (glue_unit_ty x)).
    Proof.
      pose proof (contr_tm_unit_iso U' (glue_unit_iso_inv x)).
      pose proof (unit_tm_contr U' x.1). pose proof (unit_tm_contr U x.2.1).
      exact _.
    Qed.

    Lemma contr_glue_unit_tm (x : glue_ctx P)
      : Contr (cwf_tm (cwf_glue P) (x; glue_unit_ty x)).
    Proof.
      pose proof (contr_glue_unit_el x).
      exact (contr_equiv' _ (hfiber_fibration (glue_unit_ty x) (GlueEl P x))).
    Qed.

    Definition glue_unit : UnitStr (cwf_glue P)
      := @Build_UnitStr _ _ (cwf_glue P) glue_unit_ty (fun x y m => glue_unit_subst m)
           contr_glue_unit_tm.

    Example glue_unit_ty_def (x : glue_ctx P) : unit_ty glue_unit x = glue_unit_ty x := idpath.

    Definition glue_pr_m_preserves_unit : PreservesUnit (cwf_glue_pr_m P) glue_unit U'
      := fun x => idpath.

    Definition glue_pr_n_preserves_unit : PreservesUnit (cwf_glue_pr_n P) glue_unit U
      := fun x => idpath.

    Example glue_pr_m_preserves_unit_app (x : glue_ctx P) : glue_pr_m_preserves_unit x = idpath
      := idpath.

    Example glue_pr_n_preserves_unit_app (x : glue_ctx P) : glue_pr_n_preserves_unit x = idpath
      := idpath.

  End Unit.

  (** * 3. The glued base type *)

  Section Base.

    Context (ob : TyN (cwf_empty N)) (ob' : TyM (cwf_empty M))
      (h : PseudoPreservesBase P ob ob').

    Local Notation φ := (glue_empty P).2.2.

    (** [o'[!⁻¹][φ] = o'[φ · !⁻¹] = o'[id] = o'] on the terminal context of [M]. *)
    Definition glue_base_path : ty_subst TyM φ (ty_subst TyM (pm_bang_inv P) ob') = ob'
      := (ty_subst_comp TyM φ (pm_bang_inv P) ob')^
         @ ap (fun s => ty_subst TyM s ob') (@path_contr _ (cwf_empty_terminal M _) _ (cat_id _))
         @ ty_subst_id TyM ob'.

    (** [Q(o)[φ] ≅ o'[!⁻¹][φ] = o']. *)
    Definition glue_base_iso_inv : TyIso (cwf_empty M) (ty_subst TyM φ (pm_ty P ob)) ob'
      := iso_comp (functor_on_iso (ty_subst_functor M φ) h)
           (idtoiso (C := ty_precategory M _) glue_base_path).

    Definition glue_base : cwf_ty (cwf_glue P) (cwf_empty (cwf_glue P))
      := (ob'; (ob; iso_inverse glue_base_iso_inv)).

    Example glue_base_base : glue_base.2.1 = ob := idpath.

    Definition glue_pr_m_preserves_base : PreservesBase (cwf_glue_pr_m P) glue_base ob' := idpath.

    Definition glue_pr_n_preserves_base : PreservesBase (cwf_glue_pr_n P) glue_base ob := idpath.

    Example glue_pr_m_preserves_base_def : glue_pr_m_preserves_base = idpath := idpath.

    Example glue_pr_n_preserves_base_def : glue_pr_n_preserves_base = idpath := idpath.

  End Base.

End Glue.
