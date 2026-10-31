(** Monomorphisms into a constant partial setoid are formulas, in a
    first-order hyperdoctrine. A monomorphism [f] from a partial setoid
    [X] into the constant partial setoid on [A] has the image formula
    [χ(a) = ∃x. f(x, a)] ([ps_image_form]). The converse of [f] is a
    morphism from the partial setoid of [χ] to [X]
    ([ps_image_mor]) and [f] itself one back ([ps_image_inv]); the
    first is single-valued because [f] is monic. They are inverse
    ([ps_image_iso]), and the isomorphism carries [f] to the inclusion
    of [χ]: the functor from formulas to monomorphisms into constant
    partial setoids is split essentially surjective
    ([ps_formula_ess_split_surj]). With [Logic/PartialSetoidPoint]'s
    [ps_formula_ff], monomorphisms into a constant partial setoid are
    the same as formulas on it.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms,
    section 5 ([partial_setoids_disp_functor_eso_form],
    [partial_setoids_disp_functor_eso_mor_form],
    [partial_setoids_disp_functor_eso_mor_laws],
    [partial_setoids_disp_functor_eso_mor],
    [partial_setoids_disp_functor_eso_mor_comm],
    [partial_setoids_disp_functor_eso_inv_form],
    [partial_setoids_disp_functor_eso_inv_laws],
    [partial_setoids_disp_functor_eso_inv],
    [partial_setoids_disp_functor_eso_inv_comm],
    [partial_setoids_disp_functor_ess_split_surj]; the file names no
    author), into the Coq-HoTT foundation, over the first-order
    hyperdoctrines of [Logic/Hyperdoctrine], as
    [Logic/PartialSetoidFormula] is. Quince has no displayed functors:
    UniMath's displayed isomorphism in the monomorphisms over the
    identity is here an isomorphism of partial setoids with the
    commuting triangle, and its two inverse laws, which UniMath has
    from the monomorphisms forming a locally propositional displayed
    category, are proved from the two triangles and the monomorphism
    property of [f] and of the inclusion. The single-valuedness of the
    converse uses [Logic/PartialSetoidPoint]'s [ps_mono_eq], whose
    conclusion is truncated, so this file assumes the fibres' order
    propositional ([hle]), as it is in UniMath; [Univalence] is used as
    in [Logic/PartialSetoidEqualizer].

    Contents:
    1. The image formula
    2. The converse of a monomorphism
    3. The monomorphism, into the partial setoid of its image
    4. Split essential surjectivity
    5. Examples

    Layer: Logic.
    Dependencies: PartialSetoidPoint, PartialSetoidFormula,
    PartialSetoidConstant, PartialSetoidEqualizer, PartialSetoidProduct,
    PartialSetoidCategory, PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoid, HyperdoctrineSoundness, HyperdoctrineLaws,
    Hyperdoctrine, HeytingPreorder, ExtensionSquare, FinitePowers,
    Subobject; Categories Category, MonicEpi, Iso, Terminal, BinProduct;
    Hierarchy Operations, Notations, Orders; HoTT Basics, Types,
    Truncations.Core, Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category MonicEpi Iso Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws HyperdoctrineSoundness PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory PartialSetoidProduct PartialSetoidEqualizer PartialSetoidConstant
  PartialSetoidFormula PartialSetoidPoint.

Local Open Scope hierarchy_scope.

Section MonoFormula.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0).

  Local Notation rx := (rx0 _ _).
  Local Notation ex := (ex0 _ _).
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation eqm := (hd_eqm tz PB (rx0 := rx0) (eq0 := eq0)).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation along := (per_at_along tz PB D).
  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation cls := (ps_class tz PB).
  Local Notation E := (eq_partial_setoid tz PB D).
  Local Notation F := (ps_formula tz PB D).
  Local Notation incl := (ps_formula_incl tz PB D).
  Local Notation FA := (ps_formula_at tz PB D).
  Local Notation EQ := (per_at_eq_per tz PB D).

  Local Instance hd_heyting_fibre_psmf (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Lemma eqm_top {A B : C} (u : hom A B) (x : P A) : x ≤ eqm u u.
  Proof. exact (le_trans (hpo_top _) (hd_eqm_refl tz PB D u)). Qed.

  Context {A : C} {X : PS} (f : PsMor X (E A)).

  Local Notation φ := (psm_rel tz PB f).
  Local Notation ρ := (rel X).

  (** * 1. The image formula *)

  (** UniMath's [partial_setoids_disp_functor_eso_form]:
      [χ(a) = ∃x. f(x, a)]. *)
  Definition ps_image_form : P A := ex (per_at φ pr2 pr1).

  Local Notation χ := ps_image_form.

  (** UniMath's [partial_setoids_disp_functor_eso_mor_form]: the
      converse [f(x, a)] of [f], over [A × X]. *)
  Definition ps_image_mor_rel : P (prod A (ob X)) := per_at φ pr2 pr1.

  Lemma ps_image_mor_at {B : C} (u : hom B A) (v : hom B (ob X))
    : (per_at ps_image_mor_rel u v ≤ per_at φ v u) * (per_at φ v u ≤ per_at ps_image_mor_rel u v).
  Proof. exact (along φ (pair u v) (pbpair_pr2 tz PB u v) (pbpair_pr1 tz PB u v)). Qed.

  (** [f(x, a)] gives [χ(a)]. *)
  Lemma ps_image_intro {B : C} (x : hom B (ob X)) (a : hom B A) : per_at φ x a ≤ rx a χ.
  Proof.
    exact (le_trans (snd (ps_image_mor_at a x)) (ex_intro_along tz PB D _ a x)).
  Qed.

  (** * 2. The converse of a monomorphism *)

  Section Converse.

    Context `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
      (hf : IsMonic (C := PSC) (cls f)).

    (** UniMath's [partial_setoids_disp_functor_eso_mor_laws], at
        every context; single-valuedness is [ps_mono_eq]. *)
    Theorem ispsm_image_mor : IsPsMorphism tz PB (ex0 := ex0) (F χ) X ps_image_mor_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros B u v.
        refine (le_trans (fst (ps_image_mor_at u v)) (le_trans _ (snd (FA χ u u)))).
        exact (hpo_meet_intro _ _ _ (eqm_top u _) (ps_image_intro v u)).
      - intros B u v.
        exact (le_trans (fst (ps_image_mor_at u v)) (psm_dom_defined tz PB D f v u)).
      - intros B u1 u2 v1 v2.
        refine (le_trans _ (snd (ps_image_mor_at u2 v2))).
        refine (le_trans _ (psm_eq_defined tz PB D f v1 v2 u1 u2)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        + exact (le_trans meet_l meet_r).
        + exact (le_trans meet_l (le_trans meet_l (le_trans (fst (FA χ u1 u2))
                                                    (le_trans meet_l (snd (EQ u1 u2)))))).
        + exact (le_trans meet_r (fst (ps_image_mor_at u1 v1))).
      - intros B u v1 v2.
        pose (Δ := per_at ps_image_mor_rel u v1 ⊓ per_at ps_image_mor_rel u v2).
        exact (Trunc_rec (IsTrunc0 := hle _ _ _) idmap
                 (ps_mono_eq tz PB D Δ f v1 v2 u (le_trans meet_l (fst (ps_image_mor_at u v1)))
                    (le_trans meet_r (fst (ps_image_mor_at u v2))) hf)).
      - intros B u.
        refine (le_trans (fst (FA χ u u)) (le_trans meet_r _)).
        refine (le_trans (hd_ex_bc D u _) (hd_ex_mono D _)).
        refine (le_trans (hd_rx_mono D _ (fst (per_at_pr tz PB D ps_image_mor_rel))) _).
        exact (fst (along ps_image_mor_rel _ (hd_times_pr1 (pbprod_binproduct tz PB) (ob X) u)
                      (hd_times_pr2 (pbprod_binproduct tz PB) (ob X) u))).
    Qed.

    (** UniMath's [partial_setoids_disp_functor_eso_mor]. *)
    Definition ps_image_mor : PsMor (F χ) X
      := Build_PsMorphism tz PB (ex0 := ex0) (F χ) X ps_image_mor_rel ispsm_image_mor.

  End Converse.

  (** UniMath's [partial_setoids_disp_functor_eso_mor_comm]: the
      converse followed by [f] is the inclusion of [χ]. If [f(x, a)]
      and [f(x, a')], then [a = a'] and [χ(a)]. *)
  Theorem ps_image_mor_comm `{Univalence} hle hf
    : cls (ps_comp tz PB D (ps_image_mor hle hf) f) = cls (incl χ).
  Proof.
    apply (ps_class_path tz PB (φ := ps_comp tz PB D (ps_image_mor hle hf) f) (ψ := incl χ)).
    apply (rel_le_of_at tz PB D).
    apply (ps_comp_elim' tz PB D).
    refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 pr1 pr2))).
    refine (le_trans _ (snd (FA χ _ _))).
    refine (le_trans (hpo_meet_mono (fst (ps_image_mor_at _ _)) (le_refl _)) _).
    apply hpo_meet_intro.
    - exact (le_trans (psm_unique_im tz PB D f _ _ _) (fst (EQ _ _))).
    - exact (le_trans meet_l (ps_image_intro _ _)).
  Qed.

  (** * 3. The monomorphism, into the partial setoid of its image *)

  (** UniMath's [partial_setoids_disp_functor_eso_inv_laws], at every
      context: [f] lands in [χ]. *)
  Theorem ispsm_image_inv : IsPsMorphism tz PB (ex0 := ex0) X (F χ) φ.
  Proof.
    apply (ispsm_of_at tz PB D).
    - intros B u v. exact (psm_dom_defined tz PB D f u v).
    - intros B u v.
      refine (le_trans _ (snd (FA χ v v))).
      exact (hpo_meet_intro _ _ _ (eqm_top v _) (ps_image_intro u v)).
    - intros B u1 u2 v1 v2.
      refine (le_trans _ (psm_eq_defined tz PB D f u1 u2 v1 v2)).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      + exact (le_trans meet_l meet_l).
      + exact (le_trans meet_l (le_trans meet_r (le_trans (fst (FA χ v1 v2))
                                                  (le_trans meet_l (snd (EQ v1 v2)))))).
      + exact meet_r.
    - intros B u v1 v2.
      refine (le_trans _ (snd (FA χ v1 v2))).
      apply hpo_meet_intro.
      + exact (le_trans (psm_unique_im tz PB D f u v1 v2) (fst (EQ v1 v2))).
      + exact (le_trans meet_l (ps_image_intro u v1)).
    - intros B u. exact (psm_hom_exists tz PB D f u).
  Qed.

  (** UniMath's [partial_setoids_disp_functor_eso_inv]. *)
  Definition ps_image_inv : PsMor X (F χ)
    := Build_PsMorphism tz PB (ex0 := ex0) X (F χ) φ ispsm_image_inv.

  (** UniMath's [partial_setoids_disp_functor_eso_inv_comm]: [f] into
      [χ], followed by the inclusion, is [f]. *)
  Theorem ps_image_inv_comm : cls (ps_comp tz PB D ps_image_inv (incl χ)) = cls f.
  Proof.
    apply (ps_class_path tz PB (φ := ps_comp tz PB D ps_image_inv (incl χ)) (ψ := f)).
    apply (rel_le_of_at tz PB D).
    apply (ps_comp_elim' tz PB D).
    refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 pr1 pr2))).
    refine (le_trans _ (psm_eq_defined tz PB D f _ _ pr2 _)).
    apply hpo_meet_intro; [apply hpo_meet_intro |].
    - exact (le_trans meet_l (psm_dom_defined tz PB D f _ _)).
    - exact (le_trans meet_r (le_trans (fst (FA χ _ _)) (le_trans meet_l (snd (EQ _ _))))).
    - exact meet_l.
  Qed.

  (** * 4. Split essential surjectivity *)

  Section Surjective.

    Context `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
      (hf : IsMonic (C := PSC) (cls f)).

    (** The converse and [f] are inverse: each composite, followed by
        a monomorphism, is that monomorphism. *)
    Definition ps_image_iso : Iso (C := PSC) (F χ) X.
    Proof.
      snapply (Build_Iso PSC _ _ (cls (ps_image_mor hle hf))).
      snapply (Build_IsIso PSC _ _ _ (cls ps_image_inv)).
      - apply (ismonic_ps_formula_incl tz PB D χ).
        refine ((assoc _ _ _)^ @ _ @ (id_left _)^).
        exact (ap (cat_comp (cls (ps_image_mor hle hf))) ps_image_inv_comm
               @ ps_image_mor_comm hle hf).
      - apply hf.
        refine ((assoc _ _ _)^ @ _ @ (id_left _)^).
        exact (ap (cat_comp (cls ps_image_inv)) (ps_image_mor_comm hle hf) @ ps_image_inv_comm).
    Defined. (* data: its morphism is the class of the converse *)

    (** UniMath's [partial_setoids_disp_functor_ess_split_surj]: every
        monomorphism into the constant partial setoid on [A] is, up to
        an isomorphism over [A], the inclusion of a formula. *)
    Theorem ps_formula_ess_split_surj
      : {ψ : P A & {i : Iso (C := PSC) (F ψ) X & cat_comp (iso_mor i) (cls f) = cls (incl ψ)}}.
    Proof. exact (χ; (ps_image_iso; ps_image_mor_comm hle hf)). Defined. (* data: the formula *)

  End Surjective.

End MonoFormula.

(** * 5. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (A : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).

  (** In the constant hyperdoctrine of the booleans, the image formula
      of the inclusion of a formula [b] is [b]. *)
  Example const_ps_image_form (b : Bool)
    : ps_image_form tz PB D (ps_formula_incl tz PB D (A := A) b) = b := idpath.

  (** The converse relation of that inclusion is [b]. *)
  Example const_ps_image_mor_rel (b : Bool)
    : ps_image_mor_rel tz PB D (ps_formula_incl tz PB D (A := A) b) = b := idpath.

  (** The inclusion, into the partial setoid of its image, relates by
      [b]. *)
  Example const_ps_image_inv_rel (b : Bool)
    : psm_rel tz PB (ex0 := @const_quant C Bool)
        (ps_image_inv tz PB D (ps_formula_incl tz PB D (A := A) b)) = b := idpath.

End Examples.
