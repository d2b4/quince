(** The composite through evaluation, in a first-order hyperdoctrine
    with power objects. A morphism [ψ : Z -> ps_exp X Y] into the
    partial setoid of functions of [Logic/PartialSetoidExpPer] gives
    [ps_exp_comm ψ = ⟨π₁ ; 1, π₂ ; ψ⟩ ; ev : X × Z -> Y], with the
    evaluation [ps_eval] of [Logic/PartialSetoidExpEval]. It relates
    [(x, z)] to [y] when some [f] has [ψ(z, f)] and [(x, y) ∈ f]: its
    introduction rule is [ps_exp_comm_intro] and its elimination rule
    [ps_exp_comm_elim]. The beta and eta rules of exponentials are
    statements about this composite.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs, section
    1 ([partial_setoid_exp_comm], [exp_comm_partial_setoid_1] to [_3],
    [exp_comm_partial_setoid], [exp_comm_partial_setoid_eq],
    [to_exp_comm_partial_setoid], [from_exp_comm_partial_setoid],
    [from_exp_comm_partial_setoid_weaken]; the file names no author),
    into the Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] with the power objects of [Logic/Tripos], as
    [Logic/PartialSetoidLam] is. UniMath unfolds the composite into one
    existential over three parts, two of them existential again, and
    reads it with two rules, which carry the composite's intermediate
    witnesses and the partial equivalences between them;
    here the composite is read directly, through the readings
    [ps_pr2_comp_at] and [ps_pr1_id_at] (original) of its two factors,
    the two rules are stated at [x] and [z] themselves, which the
    partial equivalences reduce to, and the elimination rule quantifies
    over reindexings, as [ps_lam_eq_intro] does, in place of a weakened
    variant.

    Contents:
    1. The two factors of the pairing
    2. The composite through evaluation
    3. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs
    (section 1: `partial_setoid_exp_comm`, `exp_comm_partial_setoid_1` to
    `_3`, `exp_comm_partial_setoid`, `exp_comm_partial_setoid_eq`,
    `to_exp_comm_partial_setoid`, `from_exp_comm_partial_setoid`,
    `from_exp_comm_partial_setoid_weaken`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1027 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  PartialSetoid PartialSetoidMorphism PartialSetoidCompose PartialSetoidProduct PartialSetoidCategory
  PartialSetoidFunRel PartialSetoidExpPer PartialSetoidExpEval.

Local Open Scope hierarchy_scope.

Section ExpComm.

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
  Local Notation rel := (ps_rel tz PB).
  Local Notation mrel := (psm_rel tz PB).

  Local Instance hd_heyting_fibre_psec (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PS).

  Local Notation Pw := (tp_pow T (prod (ob X) (ob Y))).
  Local Notation E := (ps_exp tz PB D T X Y).
  Local Notation XZ := (prod_partial_setoid tz PB D X Z).
  Local Notation hX := (ps_isper tz PB X).
  Local Notation hZ := (ps_isper tz PB Z).
  Local Notation mem := (ps_exp_in tz PB T X Y).
  Local Notation law := (ps_fun_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y).

  (** * 1. The two factors of the pairing *)

  (** [(π₂ ; χ)((x, z), w)] is [x ~ x ⊓ χ(z, w)]. *)
  Lemma ps_pr2_comp_at {W : PS} (χ : PsMor Z W) {A : C} (u : hom A (prod (ob X) (ob Z)))
    (w : hom A (ob W))
    : (per_at (mrel (ps_comp tz PB D (ps_pr2 tz PB D X Z) χ)) u w
       ≤ per_at (rel X) (cat_comp u pr1) (cat_comp u pr1) ⊓ per_at (mrel χ) (cat_comp u pr2) w)
      * (per_at (rel X) (cat_comp u pr1) (cat_comp u pr1) ⊓ per_at (mrel χ) (cat_comp u pr2) w
         ≤ per_at (mrel (ps_comp tz PB D (ps_pr2 tz PB D X Z) χ)) u w).
  Proof.
    split.
    - apply (ps_comp_elim' tz PB D).
      refine (le_trans _ (hd_rx_meet D pr1 _ _)).
      pose (h := fst (ps_pr2_at tz PB D X Z (cat_comp pr1 u) pr2)).
      apply hpo_meet_intro.
      + refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 _ _))).
        refine (le_trans meet_l (le_trans h (le_trans meet_l _))).
        exact (per_at_path tz PB D _ (assoc _ _ _)^ (assoc _ _ _)^).
      + refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 _ _))).
        refine (le_trans _ (psm_eq_defined tz PB D χ pr2 _ _ _)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        * refine (le_trans meet_l (le_trans h (le_trans meet_r _))).
          refine (le_trans (per_sym tz PB D hZ _ _) _).
          exact (per_at_path tz PB D _ idpath (assoc _ _ _)^).
        * exact (le_trans meet_r (psm_cod_defined tz PB D χ _ _)).
        * exact meet_r.
    - refine (le_trans _ (ps_comp_intro tz PB D _ _ u (cat_comp u pr2) w)).
      apply hpo_meet_intro; [| exact meet_r].
      refine (le_trans _ (snd (ps_pr2_at tz PB D X Z u _))).
      apply hpo_meet_intro; [exact meet_l |].
      exact (le_trans meet_r (psm_dom_defined tz PB D χ _ _)).
  Qed.

  (** [(π₁ ; 1)((x, z), x')] is [π₁((x, z), x')]. *)
  Lemma ps_pr1_id_at {A : C} (u : hom A (prod (ob X) (ob Z))) (x : hom A (ob X))
    : (per_at (mrel (ps_comp tz PB D (ps_pr1 tz PB D X Z) (ps_id tz PB D X))) u x
       ≤ per_at (mrel (ps_pr1 tz PB D X Z)) u x)
      * (per_at (mrel (ps_pr1 tz PB D X Z)) u x
         ≤ per_at (mrel (ps_comp tz PB D (ps_pr1 tz PB D X Z) (ps_id tz PB D X))) u x).
  Proof.
    split.
    - exact (hd_rx_mono D _ (ps_comp_id_r tz PB D (ps_pr1 tz PB D X Z))).
    - refine (le_trans _ (ps_comp_intro tz PB D _ _ u x x)).
      exact (hpo_meet_intro _ _ _ (le_refl _) (psm_cod_defined tz PB D (ps_pr1 tz PB D X Z) _ _)).
  Qed.

  (** * 2. The composite through evaluation *)

  Context (ψ : PsMor Z E).

  Local Notation M1 := (ps_comp tz PB D (ps_pr1 tz PB D X Z) (ps_id tz PB D X)).
  Local Notation M2 := (ps_comp tz PB D (ps_pr2 tz PB D X Z) ψ).

  (** UniMath's [partial_setoid_exp_comm]: [⟨π₁ ; 1, π₂ ; ψ⟩ ; ev]. *)
  Definition ps_exp_comm : PsMor XZ Y
    := ps_comp tz PB D (ps_pair tz PB D M1 M2) (ps_eval tz PB D T X Y).

  (** UniMath's [to_exp_comm_partial_setoid] at [t₁ = t₂ = x] and
      [t₃ = z], whose hypotheses [ψ(z, f)] and the membership imply:
      [ψ(z, f)] and [(x, y) ∈ f] give [(x, z)] related to [y]. *)
  Lemma ps_exp_comm_intro {A : C} (u : hom A (prod (ob X) (ob Z))) (f : hom A Pw) (y : hom A (ob Y))
    : per_at (mrel ψ) (cat_comp u pr2) f ⊓ mem f (cat_comp u pr1) y ≤ per_at (mrel ps_exp_comm) u y.
  Proof.
    pose (v := pair (cat_comp u pr1) f).
    pose (e1 := pbpair_pr1 tz PB (cat_comp u pr1) f).
    pose (e2 := pbpair_pr2 tz PB (cat_comp u pr1) f).
    assert (hl : per_at (mrel ψ) (cat_comp u pr2) f ≤ rx f law).
    { refine (le_trans (psm_cod_defined tz PB D ψ _ _) _).
      exact (le_trans (fst (ps_exp_rel_at tz PB D T X Y _ _)) meet_l). }
    assert (hx : per_at (mrel ψ) (cat_comp u pr2) f ⊓ mem f (cat_comp u pr1) y
                 ≤ per_at (rel X) (cat_comp u pr1) (cat_comp u pr1)).
    { refine (le_trans _ (ps_fun_dom_defined tz PB D T X Y f _ y)).
      exact (hpo_meet_mono hl (le_refl _)). }
    refine (le_trans _ (ps_comp_intro tz PB D _ _ u v y)).
    apply hpo_meet_intro.
    - refine (le_trans _ (snd (ps_pair_at tz PB D M1 M2 u v))).
      apply hpo_meet_intro.
      + refine (le_trans _ (snd (ps_pr1_id_at u _))).
        refine (le_trans _ (per_at_path tz PB D _ idpath e1^)).
        refine (le_trans _ (snd (ps_pr1_at tz PB D X Z u _))).
        apply hpo_meet_intro; [exact hx |].
        exact (le_trans meet_l (psm_dom_defined tz PB D ψ _ _)).
      + refine (le_trans _ (snd (ps_pr2_comp_at ψ u _))).
        refine (le_trans _ (hpo_meet_mono (le_refl _) (per_at_path tz PB D _ idpath e2^))).
        exact (hpo_meet_intro _ _ _ hx meet_l).
    - refine (le_trans _ (snd (ps_eval_at tz PB D T X Y v y))).
      apply hpo_meet_intro.
      + refine (le_trans meet_l (le_trans hl _)).
        exact (hd_rx_path D e2^ law).
      + refine (le_trans meet_r _).
        exact (ps_exp_in_path tz PB D T X Y e2^ e1^ idpath).
  Qed.

  (** UniMath's [from_exp_comm_partial_setoid] and its weakened form,
      with the witnesses [x₁ = x₂ = x₃] and [z₁ = z₂] identified, a
      weaker hypothesis than upstream's: to bound [γ ⊓ (x, z) ~> y], it
      suffices to bound [γ ⊓ ψ(z, f) ⊓ (x, y) ∈ f] at every [f], over
      every reindexing. *)
  Lemma ps_exp_comm_elim {A : C} (u : hom A (prod (ob X) (ob Z))) (y : hom A (ob Y)) (γ θ : P A)
    (h : forall (A' : C) (k : hom A' A) (f : hom A' Pw),
         rx k γ ⊓ (per_at (mrel ψ) (cat_comp k (cat_comp u pr2)) f
                   ⊓ mem f (cat_comp k (cat_comp u pr1)) (cat_comp k y))
         ≤ rx k θ)
    : γ ⊓ per_at (mrel ps_exp_comm) u y ≤ θ.
  Proof.
    apply (ps_comp_elim tz PB D).
    refine (le_trans _ (h _ pr1 (cat_comp pr2 pr2))).
    apply hpo_meet_intro; [exact meet_l |].
    pose (u' := cat_comp (pr1 : hom (prod A (prod (ob X) Pw)) A) u).
    (* the two factors of the pairing, and evaluation *)
    lazymatch goal with |- ?L ≤ _ =>
      assert (hp : L ≤ per_at (mrel M1) u' (cat_comp pr2 pr1) ⊓ per_at (mrel M2) u' (cat_comp pr2 pr2))
        by exact (le_trans meet_r (le_trans meet_l (fst (ps_pair_at tz PB D M1 M2 u' pr2))));
      assert (he : L ≤ rx (cat_comp pr2 pr2) law
                       ⊓ mem (cat_comp pr2 pr2) (cat_comp pr2 pr1) (cat_comp pr1 y))
        by exact (le_trans meet_r (le_trans meet_r (fst (ps_eval_at tz PB D T X Y pr2 (cat_comp pr1 y)))))
    end.
    apply hpo_meet_intro.
    - refine (le_trans hp (le_trans meet_r (le_trans (fst (ps_pr2_comp_at ψ u' _)) (le_trans meet_r _)))).
      exact (per_at_path tz PB D _ (assoc _ _ _)^ idpath).
    - (* [(x', y) ∈ f] moves along [x' ~ x] *)
      refine (le_trans _ (ps_exp_in_path tz PB D T X Y idpath (assoc _ _ _)^ idpath)).
      refine (le_trans _ (ps_fun_eq_defined tz PB D T X Y _ (cat_comp pr2 pr1) _ _ _)).
      apply hpo_meet_intro; [exact (le_trans he meet_l) |].
      apply hpo_meet_intro; [apply hpo_meet_intro | exact (le_trans he meet_r)].
      + refine (le_trans hp (le_trans meet_l (le_trans (fst (ps_pr1_id_at u' _)) _))).
        refine (le_trans (fst (ps_pr1_at tz PB D X Z u' _)) (le_trans meet_l _)).
        exact (per_sym tz PB D hX _ _).
      + exact (le_trans he (ps_fun_cod_defined tz PB D T X Y _ _ _)).
  Qed.

End ExpComm.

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
    (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PartialSetoid tz PB (rx0 := rx0))
    (ψ : PsMorphism tz PB (ex0 := ex0) Z (ps_exp tz PB D T X Y)).

  (** The composite is the composite of the pairing with evaluation. *)
  Example ps_exp_comm_unfold
    : ps_exp_comm tz PB D T X Y Z ψ
      = ps_comp tz PB D
          (ps_pair tz PB D (ps_comp tz PB D (ps_pr1 tz PB D X Z) (ps_id tz PB D X))
             (ps_comp tz PB D (ps_pr2 tz PB D X Z) ψ))
          (ps_eval tz PB D T X Y)
    := idpath.

End Examples.
