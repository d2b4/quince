(** Models of a first-order theory as morphisms of fibrations
    ([Logic/FibredModel]) and as structures satisfying the theory
    ([Logic/HyperdoctrineSoundness]) give each other. A structure [M]
    satisfying [T] is a model with [N = ⟦-⟧] ([fm_of_hd_model]), monotone
    by [hd_soundness] and commuting with reindexing by
    [hinterp_fosubst]; the other conditions hold by the definition of
    [⟦-⟧]. A model [F] restricts to a structure, each predicate symbol
    [Q] read as [N(Q(x₁, …, xₖ))] ([hd_of_fm]); by induction on [φ],
    with [N] commuting with reindexing at the atoms, [N φ] and [⟦φ⟧]
    are equivalent ([fm_hinterp]), so the structure satisfies [T]
    ([hd_model_of_fm]). From a structure and back, each predicate is
    recovered up to equivalence ([hd_of_fm_of_hd]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.3, pp. 246-249, where a model is the
    morphism [(M, N)] of fibrations and [N] on compound formulas is
    given by the clauses of pp. 247-248 from its values on the
    predicate symbols; the passage both ways is not stated there.

    Contents:
    1. From structures to models and back
    2. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Syntax FirstOrderSyntax FirstOrderCalculus
  Subobject FinitePowers ExtensionSquare TermInterp HeytingPreorder Hyperdoctrine HyperdoctrineLaws
  HyperdoctrineSemantics HyperdoctrineSoundness ClassifyingFibration FibredModel.

Local Open Scope hierarchy_scope.

(** * 1. From structures to models and back *)

Section Structures.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {Sg : FolSig} (T : FoTheory Sg).

  Local Notation rx := (rx0 _ _).
  Local Notation fsame x y := (prod (x ≤ y) (y ≤ x)).

  Local Instance fms_heyting_fibre (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation FoFibModel := (FoFibModel tz PB (rx0 := rx0) (imp0 := imp0) (ex0 := ex0)
    (all0 := all0) (eq0 := eq0) T).
  Local Notation fm_form := (fm_form tz PB T).
  Local Notation fm_carrier := (fm_carrier tz PB T).
  Local Notation fm_func := (fm_func tz PB T).
  Local Notation fm_rx := (fm_rx tz PB T).
  Local Notation fm_top := (fm_top tz PB T).
  Local Notation fm_bot := (fm_bot tz PB T).
  Local Notation fm_eq := (fm_eq tz PB T).
  Local Notation fm_and := (fm_and tz PB T).
  Local Notation fm_or := (fm_or tz PB T).
  Local Notation fm_imp := (fm_imp tz PB T).
  Local Notation fm_ex := (fm_ex tz PB T).
  Local Notation fm_all := (fm_all tz PB T).
  Local Notation fm_axiom := (fm_axiom tz PB T).

  Local Notation hinterp := (hinterp tz PB rx0 imp0 ex0 all0 eq0).
  Local Notation HdModel := (HdModel tz PB (rx0 := rx0) (imp0 := imp0) (ex0 := ex0)
    (all0 := all0) (eq0 := eq0)).

  (** A structure satisfying [T] is a model, with [N = ⟦-⟧]. *)
  Definition fm_of_hd_model (M : HdStructure tz PB P Sg) (mT : HdModel M T) : FoFibModel.
  Proof.
    refine (Build_FoFibModel tz PB T (rx0 := rx0) (imp0 := imp0) (ex0 := ex0) (all0 := all0)
      (eq0 := eq0) (hs_carrier M) (hs_func M) (fun n φ => hinterp M φ)
      _ _ _ _ _ _ _ _ _ _).
    - intros n φ ψ d. strip_truncations. exact (hd_soundness tz PB D M T mT d).
    - intros m n σ φ. exact (hinterp_fosubst tz PB D M φ σ).
    - intro n. exact (le_refl _, le_refl _).
    - intro n. exact (le_refl _, le_refl _).
    - intros n s t. exact (le_refl _, le_refl _).
    - intros n φ ψ. exact (le_refl _, le_refl _).
    - intros n φ ψ. exact (le_refl _, le_refl _).
    - intros n φ ψ. exact (le_refl _, le_refl _).
    - intros n φ. exact (le_refl _, le_refl _).
    - intros n φ. exact (le_refl _, le_refl _).
  Defined. (* data: its value is computed with *)

  (** A model restricts to a structure: [Q] read as [N(Q(x₁, …, xₖ))]. *)
  Definition hd_of_fm (F : FoFibModel) : HdStructure tz PB P Sg
    := Build_HdStructure (fm_carrier F) (fm_func F) (fun Q => fm_form F (foatom Q tvar)).

  (** [N φ] and [⟦φ⟧] agree up to equivalence. *)
  Theorem fm_hinterp (F : FoFibModel) {n : nat} (φ : foform Sg n)
    : fsame (fm_form F φ) (hinterp (hd_of_fm F) φ).
  Proof.
    induction φ as [n | n | n s t | n Q ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                    | n φ IHφ ψ IHψ | n φ IHφ | n φ IHφ].
    - exact (fm_top F n).
    - exact (fm_bot F n).
    - exact (fm_eq F s t).
    - exact (fm_rx F ts (foatom Q tvar)).
    - exact (le_trans (fst (fm_and F φ ψ)) (hpo_meet_mono (fst IHφ) (fst IHψ)),
             le_trans (hpo_meet_mono (snd IHφ) (snd IHψ)) (snd (fm_and F φ ψ))).
    - exact (le_trans (fst (fm_or F φ ψ)) (hpo_join_mono (fst IHφ) (fst IHψ)),
             le_trans (hpo_join_mono (snd IHφ) (snd IHψ)) (snd (fm_or F φ ψ))).
    - exact (le_trans (fst (fm_imp F φ ψ)) (hpo_imp_mono (snd IHφ) (fst IHψ)),
             le_trans (hpo_imp_mono (fst IHφ) (snd IHψ)) (snd (fm_imp F φ ψ))).
    - exact (le_trans (fst (fm_ex F φ)) (hd_ex_mono D (fst IHφ)),
             le_trans (hd_ex_mono D (snd IHφ)) (snd (fm_ex F φ))).
    - exact (le_trans (fst (fm_all F φ)) (hd_all_mono D (fst IHφ)),
             le_trans (hd_all_mono D (snd IHφ)) (snd (fm_all F φ))).
  Qed.

  (** The restricted structure satisfies [T]. *)
  Theorem hd_model_of_fm (F : FoFibModel) : HdModel (hd_of_fm F) T.
  Proof.
    intros n φ ψ a.
    exact (le_trans (snd (fm_hinterp F φ)) (le_trans (fm_axiom F a) (fst (fm_hinterp F ψ)))).
  Qed.

  (** From a structure and back, each predicate is recovered up to
      equivalence. *)
  Lemma hd_of_fm_of_hd (M : HdStructure tz PB P Sg) (mT : HdModel M T) (Q : fol_pred Sg)
    : fsame (hs_pred (hd_of_fm (fm_of_hd_model M mT)) Q) (hs_pred M Q).
  Proof.
    pose (e := ftuple_fproj tz PB (hs_carrier M) (n := fol_pred_arity Q)).
    exact (le_trans (hd_rx_path D e _) (ipo_id_le (hd_indexed D) _),
           le_trans (ipo_le_id (hd_indexed D) _) (hd_rx_path D e^ _)).
  Qed.


End Structures.

(** * 2. Examples *)

Section Examples.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {Sg : FolSig} `{IsHSet (fol_func Sg)}.

  Local Notation hinterp := (hinterp tz PB rx0 imp0 ex0 all0 eq0).
  Local Notation FoFibModel := (FoFibModel tz PB (rx0 := rx0) (imp0 := imp0) (ex0 := ex0)
    (all0 := all0) (eq0 := eq0)).

  (** Every structure is a model of the empty theory, with [N = ⟦-⟧]. *)
  Example fm_of_hd_model_form (M : HdStructure tz PB P Sg) {n : nat} (φ : foform Sg n)
    : fm_form tz PB _ (fm_of_hd_model tz PB D (fo_empty_theory Sg) M
        (hd_empty_model tz PB (rx0 := rx0) (imp0 := imp0) (ex0 := ex0) (all0 := all0)
          (eq0 := eq0) M)) φ
      = hinterp M φ
    := idpath.

  Example hd_of_fm_pred (T : FoTheory Sg) (F : FoFibModel T) (Q : fol_pred Sg)
    : hs_pred (hd_of_fm tz PB T F) Q = fm_form tz PB T F (foatom Q tvar) := idpath.

End Examples.
