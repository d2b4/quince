(** The eta rule of partial setoids, in a first-order hyperdoctrine
    with power objects. For a morphism [ψ : Z -> ps_exp X Y], the
    abstraction of the composite [ζ = ⟨π₁ ; 1, π₂ ; ψ⟩ ; ev] of
    [Logic/PartialSetoidExpComm] contains [ψ] ([ps_lam_eta_at],
    [ps_lam_eta]): if [ψ(z, f)], then [f] agrees with [ζ] at [z], since
    any [f'] with [ψ(z, f')] is equal to [f]. Abstraction respects
    inclusion ([ps_lam_mono]), so it is defined on classes
    ([ps_hom_lam]); on classes the beta rule holds ([ps_hom_lam_comm])
    and a class [h] whose composite [ps_hom_exp_comm h] is [g] is the
    abstraction of [g] ([ps_hom_lam_unique]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs, section
    3 ([lam_partial_setoid_unique_left], [lam_partial_setoid_unique];
    the file names no author), into the Coq-HoTT foundation, over the
    first-order hyperdoctrines of [Logic/Hyperdoctrine] with the power
    objects of [Logic/Tripos], as [Logic/PartialSetoidLamBeta] is.
    UniMath assumes [φ = ζ] and proves both inclusions between [ψ] and
    [λφ]; here [φ] is [ζ] itself, one inclusion is enough for an
    equation of classes ([ps_class_path]), and the hypothesis is moved
    to classes, where abstraction is well defined by [ps_lam_mono]
    (original), so UniMath's [lam_partial_setoid_unique_right] is not
    needed.

    Contents:
    1. The eta rule
    2. Abstraction of classes
    3. Examples

    Layer: Logic.
    Dependencies: PartialSetoidLamBeta, PartialSetoidExpComm,
    PartialSetoidLam, PartialSetoidExpEval, PartialSetoidExpPer,
    PartialSetoidFunRel, PartialSetoidCategory, PartialSetoidProduct,
    PartialSetoidCompose, PartialSetoidMorphism, PartialSetoid, Tripos,
    HyperdoctrineLaws, Hyperdoctrine, HeytingPreorder, FinitePowers,
    ExtensionSquare, Subobject; Categories Category, Terminal,
    BinProduct; Hierarchy Operations, Notations, Orders; HoTT Basics,
    Types, Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  PartialSetoid PartialSetoidMorphism PartialSetoidCompose PartialSetoidProduct PartialSetoidCategory
  PartialSetoidFunRel PartialSetoidExpPer PartialSetoidExpEval PartialSetoidLam PartialSetoidExpComm
  PartialSetoidLamBeta.

Local Open Scope hierarchy_scope.

Section LamEta.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0).

  Local Notation rx := (rx0 _ _).
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation mrel := (psm_rel tz PB).

  Local Instance hd_heyting_fibre_psle (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PS).

  Local Notation Pw := (tp_pow T (prod (ob X) (ob Y))).
  Local Notation E := (ps_exp tz PB D T X Y).
  Local Notation mem := (ps_exp_in tz PB T X Y).

  (** * 1. The eta rule *)

  Section Eta.

    Context (ψ : PsMor Z E).

    Local Notation ζ := (ps_exp_comm tz PB D T X Y Z ψ).
    Local Notation lam := (ps_lam tz PB D T X Y Z ζ).

    (** [ψ(z, f)] gives [λζ(z, f)]. *)
    Lemma ps_lam_eta_at {A : C} (z : hom A (ob Z)) (f : hom A Pw)
      : per_at (mrel ψ) z f ≤ per_at (mrel lam) z f.
    Proof.
      refine (le_trans _ (snd (ps_lam_at tz PB D T X Y Z ζ z f))).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (psm_dom_defined tz PB D ψ z f).
      - refine (le_trans (psm_cod_defined tz PB D ψ z f) _).
        exact (le_trans (fst (ps_exp_rel_at tz PB D T X Y f f)) meet_l).
      - apply (ps_lam_eq_intro tz PB D T X Y Z ζ); intros A' k x y.
        + (* [ψ(z, f)] and [ψ(z, f')] give [f ~ f'], so [(x, y) ∈ f'] moves to [f] *)
          apply (ps_exp_comm_elim tz PB D T X Y Z ψ); intros A'' k' f'.
          pose (w := cat_comp k' (cat_comp k z)).
          pose (g := cat_comp k' (cat_comp k f)).
          assert (hg : rx k' (rx k (per_at (mrel ψ) z f)) ≤ per_at (mrel ψ) w g).
          { refine (le_trans (hd_rx_mono D k' (fst (per_at_rx tz PB D _ k z f))) _).
            exact (fst (per_at_rx tz PB D _ k' _ _)). }
          assert (e2 : cat_comp k' (cat_comp (pair x (cat_comp k z)) pr2) = w)
            by exact (ap (cat_comp k') (pbpair_pr2 tz PB _ _)).
          assert (e1 : cat_comp k' (cat_comp (pair x (cat_comp k z)) pr1) = cat_comp k' x)
            by exact (ap (cat_comp k') (pbpair_pr1 tz PB _ _)).
          assert (he : rx k' (rx k (per_at (mrel ψ) z f))
                       ⊓ per_at (mrel ψ) (cat_comp k' (cat_comp (pair x (cat_comp k z)) pr2)) f'
                       ≤ per_at (ps_exp_eq tz PB (imp0 := imp0) (all0 := all0) T X Y) g f').
          { refine (le_trans _ (le_trans (fst (ps_exp_rel_at tz PB D T X Y g f')) meet_r)).
            refine (le_trans _ (psm_unique_im tz PB D ψ w g f')).
            exact (hpo_meet_mono hg (per_at_path tz PB D _ e2 idpath)). }
          refine (le_trans _ (snd (ps_exp_in_along tz PB D T X Y k' idpath idpath idpath))).
          refine (le_trans _ (ps_exp_eq_elim_r tz PB D T X Y g f' _ _)).
          apply hpo_meet_intro.
          * exact (le_trans (hpo_meet_mono (le_refl _) meet_l) he).
          * exact (le_trans meet_r (le_trans meet_r (ps_exp_in_path tz PB D T X Y idpath e1 idpath))).
        + refine (le_trans _ (ps_exp_comm_intro tz PB D T X Y Z ψ (pair x (cat_comp k z)) (cat_comp k f) y)).
          apply hpo_meet_mono.
          * refine (le_trans (fst (per_at_rx tz PB D _ k z f)) _).
            exact (per_at_path tz PB D _ (pbpair_pr2 tz PB _ _)^ idpath).
          * exact (ps_exp_in_path tz PB D T X Y idpath (pbpair_pr1 tz PB _ _)^ idpath).
    Qed.

    (** UniMath's [lam_partial_setoid_unique_left], for [φ := ζ]. *)
    Theorem ps_lam_eta : mrel ψ ≤ mrel lam.
    Proof. exact (rel_le_of_at tz PB D _ _ (ps_lam_eta_at pr1 pr2)). Qed.

  End Eta.

  (** * 2. Abstraction of classes *)

  Local Notation XZ := (prod_partial_setoid tz PB D X Z).
  Local Notation lamof φ := (ps_lam tz PB D T X Y Z φ).
  Local Notation cls := (ps_class tz PB).
  Local Notation pcomp := (ps_hom_comp tz PB D).

  (** Abstraction is monotone: an inclusion [φ ≤ φ'] is an equivalence
      ([psm_le_ge]), so [φ] and [φ'] agree with the same [f]. *)
  Lemma ps_lam_mono {φ φ' : PsMor XZ Y} (p : mrel φ ≤ mrel φ') : mrel (lamof φ) ≤ mrel (lamof φ').
  Proof.
    pose (q := psm_le_ge tz PB D φ φ' p).
    apply (rel_le_of_at tz PB D).
    refine (le_trans (fst (ps_lam_at tz PB D T X Y Z φ pr1 pr2))
              (le_trans _ (snd (ps_lam_at tz PB D T X Y Z φ' pr1 pr2)))).
    apply hpo_meet_mono; [exact (le_refl _) |].
    apply (ps_lam_eq_intro tz PB D T X Y Z φ'); intros A' k x y.
    - refine (le_trans (hpo_meet_mono (fst (per_at_rx tz PB D _ k _ _)) (hd_rx_mono D _ q))
                (ps_lam_eq_elim_l tz PB D T X Y Z φ _ _ x y)).
    - refine (le_trans _ (hd_rx_mono D _ p)).
      exact (le_trans (hpo_meet_mono (fst (per_at_rx tz PB D _ k _ _)) (le_refl _))
               (ps_lam_eq_elim_r tz PB D T X Y Z φ _ _ x y)).
  Qed.

  (** Abstraction of classes, well defined by [ps_lam_mono]. *)
  Definition ps_hom_lam : ps_hom tz PB XZ Y -> ps_hom tz PB Z E
    := Quotient_rec (psm_incl tz PB XZ Y) _ (fun φ => cls (lamof φ))
         (fun φ φ' p => ps_class_path tz PB (φ := lamof φ) (ψ := lamof φ') (ps_lam_mono p)).

  (** The composite [⟨π₁ ; 1, π₂ ; h⟩ ; ev] of a class [h : Z -> E]. *)
  Definition ps_hom_exp_comm (h : ps_hom tz PB Z E) : ps_hom tz PB XZ Y
    := pcomp (ps_hom_pair tz PB D (pcomp (cls (ps_pr1 tz PB D X Z)) (ps_hom_id tz PB D X))
                (pcomp (cls (ps_pr2 tz PB D X Z)) h))
         (cls (ps_eval tz PB D T X Y)).

  (** The beta rule for classes: [ps_hom_lam_beta] on a representative. *)
  Theorem ps_hom_lam_comm (g : ps_hom tz PB XZ Y) : ps_hom_exp_comm (ps_hom_lam g) = g.
  Proof.
    revert g. srapply Quotient_ind_hprop. intro φ.
    exact (ps_hom_lam_beta tz PB D T X Y Z φ).
  Qed.

  (** UniMath's [lam_partial_setoid_unique]: a class [h] with
      [⟨π₁ ; 1, π₂ ; h⟩ ; ev = g] is the abstraction of [g]. *)
  Theorem ps_hom_lam_unique (g : ps_hom tz PB XZ Y) (h : ps_hom tz PB Z E)
    (e : ps_hom_exp_comm h = g) : h = ps_hom_lam g.
  Proof.
    destruct e. revert h. srapply Quotient_ind_hprop. intro ψ.
    exact (ps_class_path tz PB (φ := ψ) (ψ := lamof (ps_exp_comm tz PB D T X Y Z ψ)) (ps_lam_eta ψ)).
  Qed.

End LamEta.

(** * 3. Examples *)

Section Examples.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PartialSetoid tz PB (rx0 := rx0)).

  (** Abstraction of a class is the class of the abstraction. *)
  Example ps_hom_lam_class (φ : PsMorphism tz PB (ex0 := ex0) (prod_partial_setoid tz PB D X Z) Y)
    : ps_hom_lam tz PB D T X Y Z (ps_class tz PB φ) = ps_class tz PB (ps_lam tz PB D T X Y Z φ)
    := idpath.

  (** The composite of a class is the class of the composite. *)
  Example ps_hom_exp_comm_class (ψ : PsMorphism tz PB (ex0 := ex0) Z (ps_exp tz PB D T X Y))
    : ps_hom_exp_comm tz PB D T X Y Z (ps_class tz PB ψ)
      = ps_class tz PB (ps_exp_comm tz PB D T X Y Z ψ)
    := idpath.

  (** The eta rule, read back on [ψ]: [ψ] is the abstraction of its composite. *)
  Example ps_hom_lam_eta_class (ψ : PsMorphism tz PB (ex0 := ex0) Z (ps_exp tz PB D T X Y))
    : ps_class tz PB ψ = ps_hom_lam tz PB D T X Y Z (ps_hom_exp_comm tz PB D T X Y Z (ps_class tz PB ψ))
    := ps_hom_lam_unique tz PB D T X Y Z _ (ps_class tz PB ψ) idpath.

End Examples.
