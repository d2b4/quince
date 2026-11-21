(** The partial setoid of truth values, and the truth morphism, in a
    first-order hyperdoctrine with a generic predicate. For a predicate
    [σ] on an object [S], the partial setoid [Ω] on [S] relates [x]
    and [y] when [σ(x) ⇔ σ(y)] ([omega_rel], [omega_partial_setoid]);
    at every context, [u ~ v] is [σ(u) ⇔ σ(v)] ([omega_at]). The truth
    morphism from the terminal partial setoid relates the point to
    every [y] with [σ(y)] ([ps_true]); its totality needs a term of
    [S] at which [σ] holds, the code of [⊤] when [σ] is a generic
    predicate ([Logic/GenericPredicate]). These are the classifying
    object and the map true of the subobject classifier of partial
    setoids.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier,
    sections 1 to 3 ([omega_per_form], [omega_per_axioms],
    [omega_per], [omega_partial_setoid], [eq_in_omega_partial_setoid],
    [from_eq_in_omega_partial_setoid],
    [from_eq_in_omega_partial_setoid_left],
    [from_eq_in_omega_partial_setoid_right],
    [omega_partial_setoid_true_form], [omega_partial_setoid_true_laws],
    [omega_partial_setoid_true]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidTerminal] is.
    UniMath's [Ω] is the power object of the terminal object of a
    tripos, with [Prf] its generic predicate; here [Ω] is any object
    with a predicate [σ], and only the truth morphism takes a generic
    predicate, whose code of [⊤] is the witness that UniMath writes
    [tripos_form_to_tm ⊤]. The laws hold at every context, with
    the biimplication laws of [Logic/HyperdoctrineIff].

    Contents:
    1. The partial setoid of truth values
    2. The truth morphism
    3. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier
    (sections 1 to 3: `omega_per_form`, `omega_per_axioms`, `omega_per`,
    `omega_partial_setoid`, `eq_in_omega_partial_setoid`,
    `from_eq_in_omega_partial_setoid`, `from_eq_in_omega_partial_setoid_left`,
    `from_eq_in_omega_partial_setoid_right`, `omega_partial_setoid_true_form`,
    `omega_partial_setoid_true_laws`, `omega_partial_setoid_true`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1420 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.Bool.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws Tripos HyperdoctrineIff GenericPredicate PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidTerminal.

Local Open Scope hierarchy_scope.

Section Omega.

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
  Local Notation iff := (hd_iff (imp0 := imp0)).
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation rel := (ps_rel tz PB).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation along := (per_at_along tz PB D).
  Local Notation one := (eq_partial_setoid tz PB D z).

  Local Instance hd_heyting_fibre_pso (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  (** * 1. The partial setoid of truth values *)

  Context {S : C} (σ : P S).

  (** [σ] reindexed along a projection out of a pair is [σ] at the
      component. *)
  Lemma rx_pbpair_pr1 {A B : C} (u : hom A S) (v : hom A B)
    : (rx (pair u v) (rx pr1 σ) ≤ rx u σ) * (rx u σ ≤ rx (pair u v) (rx pr1 σ)).
  Proof. destruct (hd_rx_path_comp D (pbpair_pr1 tz PB u v)^ σ) as [a b]. exact (b, a). Qed.

  Lemma rx_pbpair_pr2 {A B : C} (u : hom A B) (v : hom A S)
    : (rx (pair u v) (rx pr2 σ) ≤ rx v σ) * (rx v σ ≤ rx (pair u v) (rx pr2 σ)).
  Proof. destruct (hd_rx_path_comp D (pbpair_pr2 tz PB u v)^ σ) as [a b]. exact (b, a). Qed.

  (** UniMath's [omega_per_form]: [x ~ y] when [σ(x) ⇔ σ(y)]. *)
  Definition omega_rel : P (prod S S) := iff (rx pr1 σ) (rx pr2 σ).

  (** UniMath's [eq_in_omega_partial_setoid] and
      [from_eq_in_omega_partial_setoid]: at every context, [u ~ v] is
      [σ(u) ⇔ σ(v)]. *)
  Lemma omega_at {A : C} (u v : hom A S)
    : (per_at omega_rel u v ≤ iff (rx u σ) (rx v σ))
      * (iff (rx u σ) (rx v σ) ≤ per_at omega_rel u v).
  Proof.
    split.
    - refine (le_trans (fst (hd_rx_iff D (pair u v) _ _)) _).
      apply hpo_meet_mono; apply hpo_imp_mono.
      + exact (snd (rx_pbpair_pr1 u v)).
      + exact (fst (rx_pbpair_pr2 u v)).
      + exact (snd (rx_pbpair_pr2 u v)).
      + exact (fst (rx_pbpair_pr1 u v)).
    - refine (le_trans _ (snd (hd_rx_iff D (pair u v) _ _))).
      apply hpo_meet_mono; apply hpo_imp_mono.
      + exact (fst (rx_pbpair_pr1 u v)).
      + exact (snd (rx_pbpair_pr2 u v)).
      + exact (fst (rx_pbpair_pr2 u v)).
      + exact (snd (rx_pbpair_pr1 u v)).
  Qed.

  (** UniMath's [from_eq_in_omega_partial_setoid_left] and
      [from_eq_in_omega_partial_setoid_right]. *)
  Lemma omega_elim_l {A : C} (u v : hom A S) : per_at omega_rel u v ⊓ rx u σ ≤ rx v σ.
  Proof.
    exact (le_trans (hpo_meet_mono (fst (omega_at u v)) (le_refl _)) (hd_iff_elim_l D _ _)).
  Qed.

  Lemma omega_elim_r {A : C} (u v : hom A S) : per_at omega_rel u v ⊓ rx v σ ≤ rx u σ.
  Proof.
    exact (le_trans (hpo_meet_mono (fst (omega_at u v)) (le_refl _)) (hd_iff_elim_r D _ _)).
  Qed.

  (** UniMath's [omega_per_axioms]. *)
  Theorem isper_omega : IsPer tz PB (rx0 := rx0) omega_rel.
  Proof.
    split.
    - refine (le_trans (fst (omega_at _ _)) _).
      exact (le_trans (hd_iff_sym D _ _) (snd (omega_at _ _))).
    - refine (le_trans (hpo_meet_mono (fst (omega_at _ _)) (fst (omega_at _ _))) _).
      exact (le_trans (hd_iff_trans D _ _ _) (snd (omega_at _ _))).
  Qed.

  (** UniMath's [omega_partial_setoid]; in fact an equivalence
      relation, every [u ~ u] holding. *)
  Definition omega_partial_setoid : PS
    := Build_PartialSetoid tz PB (rx0 := rx0) S omega_rel isper_omega.

  Local Notation Ω := omega_partial_setoid.

  Lemma omega_refl {A : C} (u : hom A S) (w : P A) : w ≤ per_at (rel Ω) u u.
  Proof. exact (le_trans (hd_iff_refl D _ w) (snd (omega_at u u))). Qed.

  (** * 2. The truth morphism *)

  (** UniMath's [omega_partial_setoid_true_form]: the point is related
      to every [y] with [σ(y)]. *)
  Definition ps_true_rel : P (prod z S) := rx pr2 σ.

  Lemma ps_true_at {A : C} (u : hom A z) (v : hom A S)
    : (per_at ps_true_rel u v ≤ rx v σ) * (rx v σ ≤ per_at ps_true_rel u v).
  Proof. exact (rx_pbpair_pr2 u v). Qed.

  Context (G : GenericPredicate rx0 σ).

  (** UniMath's [omega_partial_setoid_true_laws], at every context;
      the witness of totality is the code of [⊤]. *)
  Theorem ispsm_true : IsPsMorphism tz PB (ex0 := ex0) one Ω ps_true_rel.
  Proof.
    apply (ispsm_of_at tz PB D).
    - intros A u v. exact (eq_terminal tz PB D u u _).
    - intros A u v. exact (omega_refl v _).
    - intros A u1 u2 v1 v2.
      refine (le_trans (hpo_meet_mono meet_r (fst (ps_true_at u1 v1))) _).
      exact (le_trans (omega_elim_l v1 v2) (snd (ps_true_at u2 v2))).
    - intros A u v1 v2.
      refine (le_trans (hpo_meet_mono (fst (ps_true_at u v1)) (fst (ps_true_at u v2))) _).
      exact (le_trans (hd_iff_of_both D _ _) (snd (omega_at v1 v2))).
    - intros A u.
      pose (t := gp_code G (⊤ : P A)).
      refine (le_trans _ (ex_intro tz PB D _ t)).
      refine (le_trans (hpo_top _) (le_trans (gp_le_code G ⊤) _)).
      refine (le_trans (snd (ps_true_at u t)) _).
      exact (snd (along ps_true_rel (pair (cat_id A) t)
                    (pbpair_pr1_comp tz PB _ _ u
                     @ id_left u)
                    (pbpair_pr2 tz PB _ _))).
  Qed.

  (** UniMath's [omega_partial_setoid_true]. *)
  Definition ps_true : PsMor one Ω := Build_PsMorphism tz PB (ex0 := ex0) one Ω ps_true_rel ispsm_true.

End Omega.

(** * 3. Examples *)

(** In the constant hyperdoctrine of the booleans, [σ ⇔ σ] is [true]
    for either value of [σ]. *)
Example const_omega_rel_false {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (S : C)
  : ps_rel tz PB
      (omega_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) (S := S) false)
    = true := idpath.

Example const_omega_rel_true {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (S : C)
  : ps_rel tz PB
      (omega_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) (S := S) true)
    = true := idpath.

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {S : C} (σ : P S) (G : GenericPredicate rx0 σ).

  (** [Ω] lives on [S], and truth is [σ] on the second component. *)
  Example omega_ob : ps_ob tz PB (omega_partial_setoid tz PB D σ) = S := idpath.

  Example ps_true_unfold
    : psm_rel tz PB (ps_true tz PB D σ G) = rx0 _ _ (pbpr2 tz PB) σ := idpath.

End Examples.
