(** The category of partial setoids in a first-order hyperdoctrine.
    The composite [∃y. φ(x, y) ⊓ ψ(y, z)] of [Logic/PartialSetoidCompose]
    has an introduction rule ([ps_comp_intro]) and an elimination rule
    ([ps_comp_elim]) at every context. From them, composition of
    relations is monotone ([ps_comp_mono]) and associative up to
    inclusion ([ps_comp_assoc]), and the partial equivalence relations
    are its units up to inclusion on morphisms ([ps_comp_id_l],
    [ps_comp_id_r]). The fibres are preorders, so two morphisms with the
    same graph up to entailment need not be equal; the morphisms of the
    category are therefore the set quotient of [PsMorphism X Y] by
    inclusion ([ps_hom]), which by [psm_le_ge] is mutual entailment,
    and composition passes to the quotient ([ps_hom_comp]). The result
    is the precategory [partial_setoid_precategory].

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERCategory, section 3
    ([precategory_ob_mor_of_partial_setoids],
    [precategory_data_of_partial_setoids],
    [precategory_of_partial_setoids_laws]; the file names no author),
    into the Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidCompose] is. UniMath's
    fibres are posets, so its morphisms are equal when their formulas
    entail each other ([eq_partial_setoid_morphism]) and it proves both
    directions of each law; here one inclusion of each law suffices, as
    it is a generating relation of the quotient. The introduction and
    elimination rules, monotonicity, the quotient and the two-argument
    recursor [quotient_rec2] are original.

    Contents:
    1. Introduction and elimination of the composite
    2. The laws up to inclusion
    3. Morphisms up to inclusion
    4. The precategory
    5. Examples

    Layer: Logic.
    Dependencies: PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoid, HyperdoctrineLaws, Hyperdoctrine, HeytingPreorder,
    ExtensionSquare, FinitePowers, Subobject; Categories Category,
    Terminal, BinProduct; Hierarchy Operations, Notations, Orders; HoTT
    Basics, Types, Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws PartialSetoid PartialSetoidMorphism PartialSetoidCompose.

Local Open Scope hierarchy_scope.

(** A recursor in two arguments, for quotients of two types. As in
    Coq-HoTT's [Quotient_ind2], the second argument is taken apart
    before the first, so no function extensionality is needed. *)
Definition quotient_rec2 {A B : Type} (R : Relation A) (S : Relation B) (E : Type) `{IsHSet E}
  (d : A -> B -> E)
  (dl : forall a a' b, R a a' -> d a b = d a' b)
  (dr : forall a b b', S b b' -> d a b = d a b')
  : Quotient R -> Quotient S -> E.
Proof.
  intro x.
  srapply Quotient_rec.
  - intro b. revert x. srapply Quotient_rec.
    + exact (fun a => d a b).
    + intros a a' p. exact (dl a a' b p).
  - intros b b' p. revert x. srapply Quotient_ind_hprop.
    intro a. exact (dr a b b' p).
Defined. (* data: composition in the precategory computes with it *)

Section Category.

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
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation along := (per_at_along tz PB D).
  Local Notation comp_rel := (ps_comp_rel tz PB (rx0 := rx0) (ex0 := ex0)).
  Local Notation comp_at := (ps_comp_at tz PB D).

  Local Instance hd_heyting_fibre_psk (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 f) = cat_comp u f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr1 tz PB u v).

  (** * 1. Introduction and elimination of the composite *)

  (** [φ(u, v) ⊓ ψ(v, w) ≤ (φ ; ψ)(u, w)]: the composite is introduced
      at a middle term [v]. *)
  Lemma ps_comp_intro {X Y Z A : C} (φ : P (prod X Y)) (ψ : P (prod Y Z))
    (u : hom A X) (v : hom A Y) (w : hom A Z)
    : per_at φ u v ⊓ per_at ψ v w ≤ per_at (comp_rel φ ψ) u w.
  Proof.
    refine (le_trans _ (snd (comp_at φ ψ u w))).
    refine (le_trans _ (ex_intro tz PB D _ v)).
    refine (le_trans _ (hd_rx_meet D _ _ _)).
    pose (e1 := pair_pr1_comp (cat_id A) v u @ id_left u).
    pose (e2 := pair_pr1_comp (cat_id A) v w @ id_left w).
    pose (e3 := pbpair_pr2 tz PB (cat_id A) v).
    exact (hpo_meet_mono (snd (along φ _ e1 e3)) (snd (along ψ _ e3 e2))).
  Qed.

  (** To bound [γ ⊓ (φ ; ψ)(u, w)] over [A], it suffices to bound
      [γ ⊓ φ(u, y) ⊓ ψ(y, w)] over [A × Y], at the generic [y]. *)
  Lemma ps_comp_elim {X Y Z A : C} (φ : P (prod X Y)) (ψ : P (prod Y Z))
    (u : hom A X) (w : hom A Z) (γ θ : P A)
    (h : rx pr1 γ ⊓ (per_at φ (cat_comp pr1 u) pr2 ⊓ per_at ψ pr2 (cat_comp pr1 w))
         ≤ rx pr1 θ)
    : γ ⊓ per_at (comp_rel φ ψ) u w ≤ θ.
  Proof.
    refine (le_trans (hpo_meet_mono (le_refl _) (fst (comp_at φ ψ u w))) _).
    refine (le_trans (hd_ex_frobenius D _ _) _).
    exact (snd (hd_ex_adj D _ _) h).
  Qed.

  (** The same without a side formula. *)
  Lemma ps_comp_elim' {X Y Z A : C} (φ : P (prod X Y)) (ψ : P (prod Y Z))
    (u : hom A X) (w : hom A Z) (θ : P A)
    (h : per_at φ (cat_comp pr1 u) pr2 ⊓ per_at ψ pr2 (cat_comp pr1 w) ≤ rx pr1 θ)
    : per_at (comp_rel φ ψ) u w ≤ θ.
  Proof.
    exact (le_trans (fst (comp_at φ ψ u w)) (snd (hd_ex_adj D _ _) h)).
  Qed.

  (** A relation is included in another when it is at the generic
      elements. *)
  Lemma rel_le_of_at {X Y : C} (φ ψ : P (prod X Y))
    : per_at φ pr1 pr2 ≤ per_at ψ pr1 pr2 -> φ ≤ ψ.
  Proof.
    intro h.
    exact (le_trans (fst (per_at_pr tz PB D φ)) (le_trans h (snd (per_at_pr tz PB D ψ)))).
  Qed.

  (** * 2. The laws up to inclusion *)

  (** UniMath proves each law as an equality of morphisms; here each is
      one inclusion of relations, which [psm_le_ge] makes mutual. *)

  Theorem ps_comp_mono {X Y Z : C} {φ φ' : P (prod X Y)} {ψ ψ' : P (prod Y Z)}
    : φ ≤ φ' -> ψ ≤ ψ' -> comp_rel φ ψ ≤ comp_rel φ' ψ'.
  Proof.
    intros p q. apply (hd_ex_mono D).
    exact (hpo_meet_mono (hd_rx_mono D _ p) (hd_rx_mono D _ q)).
  Qed.

  (** [∃y. φ(x, y) ⊓ (∃z. ψ(y, z) ⊓ χ(z, w))] entails
      [∃z. (∃y. φ(x, y) ⊓ ψ(y, z)) ⊓ χ(z, w)]. *)
  Theorem ps_comp_assoc {W X Y Z : C} (φ : P (prod W X)) (ψ : P (prod X Y))
    (χ : P (prod Y Z))
    : comp_rel φ (comp_rel ψ χ) ≤ comp_rel (comp_rel φ ψ) χ.
  Proof.
    apply rel_le_of_at.
    apply ps_comp_elim'.
    refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 _ _))).
    apply ps_comp_elim.
    refine (le_trans (hpo_meet_mono (fst (per_at_rx tz PB D _ pr1 _ _)) (le_refl _)) _).
    refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 _ _))).
    refine (le_trans _ (ps_comp_intro _ _ _ pr2 _)).
    apply hpo_meet_intro.
    - refine (le_trans _ (ps_comp_intro _ _ _ (cat_comp pr1 pr2) _)).
      exact (hpo_meet_intro _ _ _ meet_l (le_trans meet_r meet_l)).
    - exact (le_trans meet_r meet_r).
  Qed.

  Section Units.

    Context {X Y : PS} (φ : PsMor X Y).

    Local Notation f := (psm_rel tz PB φ).

    (** [∃x'. x ~ x' ⊓ φ(x', y)] entails [φ(x, y)]. *)
    Theorem ps_comp_id_l : comp_rel (rel X) f ≤ f.
    Proof.
      apply rel_le_of_at.
      apply ps_comp_elim'.
      refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 _ _))).
      refine (le_trans _ (psm_eq_defined tz PB D φ pr2 _ _ _)).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (le_trans meet_l (per_sym tz PB D (ps_isper tz PB X) _ _)).
      - exact (le_trans meet_r (psm_cod_defined tz PB D φ _ _)).
      - exact meet_r.
    Qed.

    (** [∃y'. φ(x, y') ⊓ y' ~ y] entails [φ(x, y)]. *)
    Theorem ps_comp_id_r : comp_rel f (rel Y) ≤ f.
    Proof.
      apply rel_le_of_at.
      apply ps_comp_elim'.
      refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 _ _))).
      refine (le_trans _ (psm_eq_defined tz PB D φ _ _ pr2 _)).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (le_trans meet_l (psm_dom_defined tz PB D φ _ _)).
      - exact meet_r.
      - exact meet_l.
    Qed.

  End Units.

  (** * 3. Morphisms up to inclusion *)

  (** Inclusion of graphs, the relation the morphisms are taken up to. *)
  Definition psm_incl (X Y : PS) : Relation (PsMor X Y)
    := fun φ ψ => psm_rel tz PB φ ≤ psm_rel tz PB ψ.

  (** The morphisms of the category: UniMath's
      [precategory_ob_mor_of_partial_setoids], up to inclusion. *)
  Definition ps_hom (X Y : PS) : Type := Quotient (psm_incl X Y).

  Definition ps_class {X Y : PS} (φ : PsMor X Y) : ps_hom X Y := class_of _ φ.

  (** Morphisms with mutually inclusive graphs are equal; inclusion one
      way is enough. *)
  Definition ps_class_path {X Y : PS} {φ ψ : PsMor X Y}
    (p : psm_rel tz PB φ ≤ psm_rel tz PB ψ) : ps_class φ = ps_class ψ
    := qglue (R := psm_incl X Y) p.

  Definition ps_hom_id (X : PS) : ps_hom X X := ps_class (ps_id tz PB D X).

  (** Composition, well defined by [ps_comp_mono]. *)
  Definition ps_hom_comp {X Y Z : PS} : ps_hom X Y -> ps_hom Y Z -> ps_hom X Z
    := quotient_rec2 (psm_incl X Y) (psm_incl Y Z) _
         (fun φ ψ => ps_class (ps_comp tz PB D φ ψ))
         (fun φ φ' ψ p => ps_class_path (φ := ps_comp tz PB D φ ψ) (ψ := ps_comp tz PB D φ' ψ)
                            (ps_comp_mono p (le_refl _)))
         (fun φ ψ ψ' q => ps_class_path (φ := ps_comp tz PB D φ ψ) (ψ := ps_comp tz PB D φ ψ')
                            (ps_comp_mono (le_refl _) q)).

  Definition ps_hom_comp_class {X Y Z : PS} (φ : PsMor X Y) (ψ : PsMor Y Z)
    : ps_hom_comp (ps_class φ) (ps_class ψ) = ps_class (ps_comp tz PB D φ ψ)
    := idpath.

  (** * 4. The precategory *)

  Local Instance hom_ps : Hom PS := ps_hom.
  Local Instance catid_ps : CatId PS := ps_hom_id.
  Local Instance catcomp_ps : CatComp PS := fun X Y Z => ps_hom_comp.

  (** UniMath's [precategory_of_partial_setoids_laws]. *)
  Local Instance isprecategory_ps : IsPreCategory PS.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. exact _.
    - intros X Y. srapply Quotient_ind_hprop. intro φ.
      exact (ps_class_path (φ := ps_comp tz PB D (ps_id tz PB D X) φ) (ψ := φ) (ps_comp_id_l φ)).
    - intros X Y. srapply Quotient_ind_hprop. intro φ.
      exact (ps_class_path (φ := ps_comp tz PB D φ (ps_id tz PB D Y)) (ψ := φ) (ps_comp_id_r φ)).
    - intros W X Y Z f g h.
      revert h. srapply Quotient_ind_hprop. intro χ.
      revert g. srapply Quotient_ind_hprop. intro ψ.
      revert f. srapply Quotient_ind_hprop. intro φ.
      exact (ps_class_path (φ := ps_comp tz PB D φ (ps_comp tz PB D ψ χ))
               (ψ := ps_comp tz PB D (ps_comp tz PB D φ ψ) χ) (ps_comp_assoc _ _ _)).
  Qed.

  (** The category of partial setoids. *)
  Definition partial_setoid_precategory : PreCategory := Build_PreCategory PS _ _ _ _.

End Category.

(** * 5. Examples *)

(** The recursor computes on classes. *)
Example quotient_rec2_class {A B : Type} (R : Relation A) (S : Relation B) (E : Type) `{IsHSet E}
  (d : A -> B -> E) dl dr (a : A) (b : B)
  : quotient_rec2 R S E d dl dr (class_of R a) (class_of S b) = d a b := idpath.

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X Y Z : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).
  Local Notation E := (eq_partial_setoid tz PB D).
  Local Notation t := (const_true_psmorphism tz PB).

  (** In the constant hyperdoctrine of the booleans, the identity of
      the category is the class of the identity morphism, whose graph
      is [true]. *)
  Example partial_setoid_precategory_id
    : @cat_id (partial_setoid_precategory tz PB D) _ _ (E X) = ps_class tz PB (ps_id tz PB D (E X))
    := idpath.

  (** Composition of classes is the class of the composite. *)
  Example partial_setoid_precategory_comp
    : @cat_comp (partial_setoid_precategory tz PB D) _ _ (E X) (E Y) (E Z)
        (ps_class tz PB (t X Y)) (ps_class tz PB (t Y Z))
      = ps_class tz PB (ps_comp tz PB D (t X Y) (t Y Z))
    := idpath.

  (** The graph [true] composed with itself is [true] again, so the two
      classes agree: the path is a generator of the quotient, given by
      [true ≤ true]. *)
  Example partial_setoid_precategory_comp_true
    : @cat_comp (partial_setoid_precategory tz PB D) _ _ (E X) (E Y) (E Z)
        (ps_class tz PB (t X Y)) (ps_class tz PB (t Y Z))
      = ps_class tz PB (t X Z)
    := ps_class_path tz PB (φ := ps_comp tz PB D (t X Y) (t Y Z)) (ψ := t X Z) idpath.

  (** Inclusion of graphs between two [true] morphisms is [true ≤ true]. *)
  Example psm_incl_true
    : psm_incl tz PB (E X) (E Y) (t X Y) (t X Y) = (true ≤ true) := idpath.

End Examples.
