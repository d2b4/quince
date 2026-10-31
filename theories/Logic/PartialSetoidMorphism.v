(** Morphisms of partial setoids in a first-order hyperdoctrine. A
    morphism from a partial setoid [X] to [Y] is a relation [φ] over
    [X × Y] ([IsPsMorphism]) that is strict on both sides
    ([φ(x, y) ≤ x ~ x] and [φ(x, y) ≤ y ~ y]), relational
    ([x₁ ~ x₂ ⊓ y₁ ~ y₂ ⊓ φ(x₁, y₁) ≤ φ(x₂, y₂)]), single-valued
    ([φ(x, y₁) ⊓ φ(x, y₂) ≤ y₁ ~ y₂]) and total
    ([x ~ x ≤ ∃y. φ(x, y)]), each at the generic elements. Each law
    then holds at every context ([psm_dom_defined], [psm_cod_defined],
    [psm_eq_defined], [psm_unique_im], [psm_hom_exists]). An inclusion
    of two such relations is an equivalence ([psm_le_ge]), so the
    morphisms of the category of partial setoids may be compared by
    one inclusion.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERMorphisms
    ([partial_setoid_mor_dom_defined_law],
    [partial_setoid_mor_cod_defined_law],
    [partial_setoid_mor_eq_defined_law],
    [partial_setoid_mor_unique_im_law],
    [partial_setoid_mor_hom_exists_law], [partial_setoid_morphism] and
    the accessors of its section 3; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoid] is. UniMath states
    the laws in the internal language; here they are inequalities
    between relations read at pairings of projections ([per_at]),
    moved to another context by reindexing. [psm_le_ge] is original.
    UniMath's header cites Pitts, "Tripos theory in retrospect" (2002),
    Definition 3.1, and van Oosten, "Realizability: an introduction to
    its categorical side", section 2.2; neither was read for this
    file.

    Contents:
    1. The laws at the generic elements
    2. The laws at every context
    3. Inclusions of morphisms
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoid, HyperdoctrineLaws, Hyperdoctrine,
    HeytingPreorder, ExtensionSquare, FinitePowers, Subobject; Categories
    Category, Terminal, BinProduct; Hierarchy Operations, Notations,
    Orders; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws PartialSetoid.

Local Open Scope hierarchy_scope.

Section Morphisms.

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

  Local Instance hd_heyting_fibre_psm (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  Local Definition pair_pr1_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 f) = cat_comp u f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 f) = cat_comp v f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr2 tz PB u v).

  (** A relation read at generic terms [a], [b] over [G], reindexed
      along [t : A -> G], is the relation read at [t · a], [t · b]. *)
  Local Lemma per_at_along {X Y G A : C} (ρ : P (prod X Y)) (t : hom A G)
    {a : hom G X} {b : hom G Y} {u : hom A X} {v : hom A Y}
    (eu : cat_comp t a = u) (ev : cat_comp t b = v)
    : (rx t (per_at ρ a b) ≤ per_at ρ u v) * (per_at ρ u v ≤ rx t (per_at ρ a b)).
  Proof.
    split.
    - exact (le_trans (fst (per_at_rx tz PB D ρ t a b)) (per_at_path tz PB D ρ eu ev)).
    - exact (le_trans (per_at_path tz PB D ρ eu^ ev^) (snd (per_at_rx tz PB D ρ t a b))).
  Qed.

  (** A relation over [X × Y] is itself read at the two projections. *)
  Local Lemma per_at_pr {X Y : C} (ρ : P (prod X Y))
    : (ρ ≤ per_at ρ pr1 pr2) * (per_at ρ pr1 pr2 ≤ ρ).
  Proof.
    pose (e := ap011 pair (id_left _)^ (id_left _)^ @ pbpair_eta tz PB (cat_id (prod X Y))).
    split.
    - exact (le_trans (ipo_le_id (hd_indexed D) ρ) (hd_rx_path D e^ ρ)).
    - exact (le_trans (hd_rx_path D e ρ) (ipo_id_le (hd_indexed D) ρ)).
  Qed.

  (** * 1. The laws at the generic elements *)

  Section Laws.

    Context (X Y : PS).

    (** UniMath's [partial_setoid_mor_dom_defined_law], over [X × Y]. *)
    Definition psm_dom_law (φ : P (prod (ob X) (ob Y))) : Type
      := per_at φ pr1 pr2 ≤ per_at (rel X) pr1 pr1.

    (** UniMath's [partial_setoid_mor_cod_defined_law], over [X × Y]. *)
    Definition psm_cod_law (φ : P (prod (ob X) (ob Y))) : Type
      := per_at φ pr1 pr2 ≤ per_at (rel Y) pr2 pr2.

    (** UniMath's [partial_setoid_mor_eq_defined_law], over
        [(X × X) × (Y × Y)], with [x₁, x₂] the first pair and
        [y₁, y₂] the second. *)
    Definition psm_eq_law (φ : P (prod (ob X) (ob Y))) : Type
      := per_at (rel X) (cat_comp pr1 pr1) (cat_comp pr1 pr2)
           ⊓ per_at (rel Y) (cat_comp pr2 pr1) (cat_comp pr2 pr2)
           ⊓ per_at φ (cat_comp pr1 pr1) (cat_comp pr2 pr1)
         ≤ per_at φ (cat_comp pr1 pr2) (cat_comp pr2 pr2).

    (** UniMath's [partial_setoid_mor_unique_im_law], over
        [(X × Y) × Y]. *)
    Definition psm_unique_law (φ : P (prod (ob X) (ob Y))) : Type
      := per_at φ (cat_comp pr1 pr1) (cat_comp pr1 pr2) ⊓ per_at φ (cat_comp pr1 pr1) pr2
         ≤ per_at (rel Y) (cat_comp pr1 pr2) pr2.

    (** UniMath's [partial_setoid_mor_hom_exists_law], over [X]. *)
    Definition psm_total_law (φ : P (prod (ob X) (ob Y))) : Type
      := per_at (rel X) (cat_id _) (cat_id _) ≤ ex φ.

    (** UniMath's [partial_setoid_morphism_laws]. *)
    Record IsPsMorphism (φ : P (prod (ob X) (ob Y))) := {
      psm_dom : psm_dom_law φ ;
      psm_cod : psm_cod_law φ ;
      psm_eq : psm_eq_law φ ;
      psm_unique : psm_unique_law φ ;
      psm_total : psm_total_law φ }.

    (** UniMath's [partial_setoid_morphism]: a functional relation. *)
    Record PsMorphism := {
      psm_rel : P (prod (ob X) (ob Y)) ;
      psm_ismor : IsPsMorphism psm_rel }.

  End Laws.

  Global Arguments psm_dom {X Y φ} _.
  Global Arguments psm_cod {X Y φ} _.
  Global Arguments psm_eq {X Y φ} _.
  Global Arguments psm_unique {X Y φ} _.
  Global Arguments psm_total {X Y φ} _.
  Global Arguments psm_rel {X Y} _.
  Global Arguments psm_ismor {X Y} _.

  (** * 2. The laws at every context *)

  Section Accessors.

    Context {X Y : PS} (φ : PsMorphism X Y).

    Local Notation f := (psm_rel φ).
    Local Notation hf := (psm_ismor φ).

    (** UniMath's [partial_setoid_mor_dom_defined]. *)
    Theorem psm_dom_defined {A : C} (u : hom A (ob X)) (v : hom A (ob Y))
      : per_at f u v ≤ per_at (rel X) u u.
    Proof.
      pose (t := pair u v).
      refine (le_trans (snd (per_at_along f t (pbpair_pr1 tz PB u v) (pbpair_pr2 tz PB u v))) _).
      refine (le_trans (hd_rx_mono D t (psm_dom hf)) _).
      exact (fst (per_at_along (rel X) t (pbpair_pr1 tz PB u v) (pbpair_pr1 tz PB u v))).
    Qed.

    (** UniMath's [partial_setoid_mor_cod_defined]. *)
    Theorem psm_cod_defined {A : C} (u : hom A (ob X)) (v : hom A (ob Y))
      : per_at f u v ≤ per_at (rel Y) v v.
    Proof.
      pose (t := pair u v).
      refine (le_trans (snd (per_at_along f t (pbpair_pr1 tz PB u v) (pbpair_pr2 tz PB u v))) _).
      refine (le_trans (hd_rx_mono D t (psm_cod hf)) _).
      exact (fst (per_at_along (rel Y) t (pbpair_pr2 tz PB u v) (pbpair_pr2 tz PB u v))).
    Qed.

    (** UniMath's [partial_setoid_mor_eq_defined]. *)
    Theorem psm_eq_defined {A : C} (u1 u2 : hom A (ob X)) (v1 v2 : hom A (ob Y))
      : per_at (rel X) u1 u2 ⊓ per_at (rel Y) v1 v2 ⊓ per_at f u1 v1 ≤ per_at f u2 v2.
    Proof.
      pose (t := pair (pair u1 u2) (pair v1 v2)).
      assert (e1 : cat_comp t (cat_comp pr1 pr1) = u1)
        by exact (pair_pr1_comp _ _ _ @ pbpair_pr1 tz PB _ _).
      assert (e2 : cat_comp t (cat_comp pr1 pr2) = u2)
        by exact (pair_pr1_comp _ _ _ @ pbpair_pr2 tz PB _ _).
      assert (e3 : cat_comp t (cat_comp pr2 pr1) = v1)
        by exact (pair_pr2_comp _ _ _ @ pbpair_pr1 tz PB _ _).
      assert (e4 : cat_comp t (cat_comp pr2 pr2) = v2)
        by exact (pair_pr2_comp _ _ _ @ pbpair_pr2 tz PB _ _).
      refine (le_trans (hpo_meet_mono (hpo_meet_mono (snd (per_at_along (rel X) t e1 e2))
                                         (snd (per_at_along (rel Y) t e3 e4)))
                          (snd (per_at_along f t e1 e3))) _).
      refine (le_trans (hpo_meet_mono (hd_rx_meet D t _ _) (le_refl _)) _).
      refine (le_trans (hd_rx_meet D t _ _) _).
      refine (le_trans (hd_rx_mono D t (psm_eq hf)) _).
      exact (fst (per_at_along f t e2 e4)).
    Qed.

    (** UniMath's [partial_setoid_mor_unique_im]. *)
    Theorem psm_unique_im {A : C} (u : hom A (ob X)) (v1 v2 : hom A (ob Y))
      : per_at f u v1 ⊓ per_at f u v2 ≤ per_at (rel Y) v1 v2.
    Proof.
      pose (t := pair (pair u v1) v2).
      assert (e1 : cat_comp t (cat_comp pr1 pr1) = u)
        by exact (pair_pr1_comp _ _ _ @ pbpair_pr1 tz PB _ _).
      assert (e2 : cat_comp t (cat_comp pr1 pr2) = v1)
        by exact (pair_pr1_comp _ _ _ @ pbpair_pr2 tz PB _ _).
      assert (e3 : cat_comp t pr2 = v2) by exact (pbpair_pr2 tz PB _ _).
      refine (le_trans (hpo_meet_mono (snd (per_at_along f t e1 e2))
                          (snd (per_at_along f t e1 e3))) _).
      refine (le_trans (hd_rx_meet D t _ _) _).
      refine (le_trans (hd_rx_mono D t (psm_unique hf)) _).
      exact (fst (per_at_along (rel Y) t e2 e3)).
    Qed.

    (** UniMath's [partial_setoid_mor_hom_exists]: a defined [u] has an
        image, [∃y. φ(u, y)] over [A × Y]. *)
    Theorem psm_hom_exists {A : C} (u : hom A (ob X))
      : per_at (rel X) u u ≤ ex (per_at f (cat_comp pr1 u) pr2).
    Proof.
      refine (le_trans (snd (per_at_along (rel X) u (id_right u) (id_right u))) _).
      refine (le_trans (hd_rx_mono D u (psm_total hf)) _).
      exact (hd_ex_bc D u f).
    Qed.

  End Accessors.

  (** * 3. Inclusions of morphisms *)

  (** An inclusion of functional relations is an equivalence: if
      [ψ(x, y)], then [x] is defined, so [φ(x, y')] for some [y'];
      then [ψ(x, y')], so [y ~ y'] as [ψ] is single-valued, and
      [φ(x, y)] as [φ] is relational. *)
  Theorem psm_le_ge {X Y : PS} (φ ψ : PsMorphism X Y)
    : psm_rel φ ≤ psm_rel ψ -> psm_rel ψ ≤ psm_rel φ.
  Proof.
    intro h.
    set (f := psm_rel φ). set (g := psm_rel ψ).
    refine (le_trans (fst (per_at_pr g)) _).
    refine (le_trans _ (snd (per_at_pr f))).
    refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (psm_dom_defined ψ pr1 pr2)) _).
    refine (le_trans (hpo_meet_mono (le_refl _) (psm_hom_exists φ pr1)) _).
    refine (le_trans (hd_ex_frobenius D _ _) _).
    apply (snd (hd_ex_adj D _ _)).
    (* Over [(X × Y) × Y], with [x = π₁ π₁], [y = π₁ π₂] and [y' = π₂]. *)
    refine (le_trans (hpo_meet_mono (fst (per_at_along g pr1 idpath idpath)) (le_refl _)) _).
    refine (le_trans _ (snd (per_at_along f pr1 idpath idpath))).
    set (x := cat_comp pr1 pr1 : hom (prod (prod (ob X) (ob Y)) (ob Y)) (ob X)).
    set (y := cat_comp pr1 pr2 : hom (prod (prod (ob X) (ob Y)) (ob Y)) (ob Y)).
    set (y' := pr2 : hom (prod (prod (ob X) (ob Y)) (ob Y)) (ob Y)).
    refine (le_trans _ (psm_eq_defined φ x x y' y)).
    apply hpo_meet_intro; [apply hpo_meet_intro |].
    - exact (le_trans (hpo_meet_r _ _) (psm_dom_defined φ x y')).
    - refine (le_trans _ (per_sym tz PB D (ps_isper tz PB Y) y y')).
      refine (le_trans _ (psm_unique_im ψ x y y')).
      exact (hpo_meet_mono (le_refl _) (hd_rx_mono D (pair x y') h)).
    - exact (hpo_meet_r _ _).
  Qed.

End Morphisms.

(** * 4. Examples *)

(** In the constant hyperdoctrine of the booleans, the relation [true]
    from an equality partial setoid to another is a morphism. *)
Example const_true_psmorphism {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (X Y : C)
  : PsMorphism tz PB (ex0 := @const_quant C Bool)
      (eq_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) X)
      (eq_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) Y).
Proof.
  unshelve econstructor; [exact true | split; exact idpath].
Defined. (* computes: [const_true_psmorphism_rel] reduces *)

Example const_true_psmorphism_rel {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (X Y : C)
  : psm_rel tz PB (ex0 := @const_quant C Bool) (const_true_psmorphism tz PB X Y) = true := idpath.
