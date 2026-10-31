(** Triposes: first-order hyperdoctrines with power objects.

    Over a base with chosen binary products, power objects
    ([PowerObjects]) give, for each object [X], an object [PX] and a
    membership predicate [∈_X] on [PX × X] such that every predicate
    [R] on [Γ × X] is equivalent, in the fibre's preorder, to
    [(χ × 1)^*(∈_X)] for a chosen comprehension [χ = {R} : Γ -> PX]. A
    tripos is a first-order hyperdoctrine ([Logic/Hyperdoctrine]) with
    power objects. Every tripos satisfies the axiom (CA) of Pitts,
    "Tripos theory in retrospect" (2002), Axiom 4.1, as UniMath's
    [Tripos] cites it (that paper was not read here), the weak form
    stated in the logic of the fibres ([tripos_weak]): in context
    [Γ], [∃ p : PX. ∀ x : X. (x ∈ p ⇔ R(γ, x))] holds. On the way,
    [s ↦ s × 1] is a functor ([hd_times_id], [hd_times_comp]).
    Generic predicates are in [Logic/GenericPredicate], and the
    triposes of families and of subsets in [Logic/SetTripos].

    Original, following Hyland, Johnstone and Pitts, "Tripos theory",
    Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232, Remark 1.3 (ii),
    p. 207: from a generic predicate over sets they define membership
    predicates [∈_I] with the property that every [φ] on [I × J] is
    [(id_I × f)^*(∈_I)] up to equivalence for some [f]; that property
    is taken here as the definition, over any base with chosen binary
    products. The variable comes last, as for the quantifiers of
    [Logic/Hyperdoctrine], so comprehension is along [χ × 1]. UniMath's
    [CategoryTheory.Hyperdoctrines.Tripos] (power objects, weak
    triposes, and that every tripos is weak) was read for comparison
    only; its formulas are equal, not equivalent, and its axiom (CA) is
    a closed formula, where here it is stated in context [Γ].

    Contents:
    1. Power objects
    2. [s × 1] as a functor
    3. The weak form of power objects
    4. Examples

    Layer: Logic.
    Dependencies: Hyperdoctrine, HyperdoctrineLaws, HeytingPreorder;
    Categories Category, BinProduct, Exponential; Hierarchy Operations,
    Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category BinProduct Exponential.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws.

Local Open Scope hierarchy_scope.

(** * 1. Power objects *)

Section Definitions.

  Context {C : PreCategory} (BP : forall a b : C, BinProduct a b) {P : C -> Type}
    `{forall c, Le (P c)} (rx : forall a b : C, hom a b -> P b -> P a).

  (** Hyland, Johnstone and Pitts's membership predicates of Remark
      1.3 (ii), with the comprehension [{R}] chosen. *)
  Record PowerObjects := {
    tp_pow : C -> C ;
    tp_mem : forall X : C, P (hd_prod BP (tp_pow X) X) ;
    tp_compr : forall {Γ X : C}, P (hd_prod BP Γ X) -> hom Γ (tp_pow X) ;
    tp_le_compr : forall {Γ X : C} (R : P (hd_prod BP Γ X)),
      R ≤ rx _ _ (hd_times BP X (tp_compr R)) (tp_mem X) ;
    tp_compr_le : forall {Γ X : C} (R : P (hd_prod BP Γ X)),
      rx _ _ (hd_times BP X (tp_compr R)) (tp_mem X) ≤ R }.

End Definitions.

Arguments tp_pow {C BP P _ rx} _ X.
Arguments tp_mem {C BP P _ rx} _ X.
Arguments tp_compr {C BP P _ rx} _ {Γ X} R.
Arguments tp_le_compr {C BP P _ rx} _ {Γ X} R.
Arguments tp_compr_le {C BP P _ rx} _ {Γ X} R.

(** * 2. [s × 1] as a functor *)

Section Times.

  Context {C : PreCategory} (BP : forall a b : C, BinProduct a b).

  Lemma hd_times_bp_map (b : C) {c a : C} (s : hom c a)
    : hd_times BP b s = bp_map BP s (cat_id b).
  Proof. exact (ap (bp_pair (BP a b) _) (id_right _)^). Qed.

  Lemma hd_times_id (a b : C) : hd_times BP b (cat_id a) = cat_id (hd_prod BP a b).
  Proof. exact (hd_times_bp_map b _ @ bp_map_id BP a b). Qed.

  Lemma hd_times_comp (b : C) {c d a : C} (s : hom c d) (t : hom d a)
    : hd_times BP b (cat_comp s t) = cat_comp (hd_times BP b s) (hd_times BP b t).
  Proof.
    refine (hd_times_bp_map b _ @ _ @ bp_map_comp BP s t _ _
            @ ap011 cat_comp (hd_times_bp_map b s)^ (hd_times_bp_map b t)^).
    exact (ap (bp_map BP _) (id_left _)^).
  Qed.

End Times.

(** * 3. The weak form of power objects *)

Section Weak.

  Context {C : PreCategory} {BP : forall a b : C, BinProduct a b}
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod BP a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod BP a b) -> P (hd_prod BP (hd_prod BP a b) b)}
    (D : IsFoHyperdoctrine BP P rx0 imp0 ex0 all0 eq0).

  Local Notation rx := (rx0 _ _).
  Local Notation imp := (imp0 _).
  Local Notation ex := (ex0 _ _).
  Local Notation all := (all0 _ _).

  Local Instance tp_heyting_fibre (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  (** The biimplication [x ⇔ y]. *)
  Definition hd_iff {c : C} (x y : P c) : P c := imp x y ⊓ imp y x.

  Lemma hd_iff_top {c : C} {x y : P c} : x ≤ y -> y ≤ x -> ⊤ ≤ hd_iff x y.
  Proof.
    intros p q. apply hpo_meet_intro; apply hpo_imp_intro.
    - exact (le_trans (hpo_meet_r _ _) p).
    - exact (le_trans (hpo_meet_r _ _) q).
  Qed.

  (** Reindexing along [s × 1] after [t × 1] is reindexing along
      [(t ∘ s) × 1], both ways. *)
  Lemma hd_rx_times_comp (b : C) {c d a : C} (s : hom c d) (t : hom d a)
    (x : P (hd_prod BP a b))
    : (rx (hd_times BP b s) (rx (hd_times BP b t) x) ≤ rx (hd_times BP b (cat_comp s t)) x)
      * (rx (hd_times BP b (cat_comp s t)) x ≤ rx (hd_times BP b s) (rx (hd_times BP b t) x)).
  Proof.
    pose proof (hd_rx_path_comp D (hd_times_comp BP b s t) x) as [p q].
    exact (q, p).
  Qed.

  (** A section [s] of [π : Γ × b -> Γ] is a witness: [s^*(x) ≤ ∃ x]. *)
  Lemma hd_ex_witness {c b : C} (s : hom c (hd_prod BP c b))
    (e : cat_comp s (hd_pr1 BP) = cat_id c) (x : P (hd_prod BP c b))
    : rx s x ≤ ex x.
  Proof.
    refine (le_trans (hd_rx_mono D s (hd_ex_unit D x)) _).
    refine (le_trans (snd (hd_rx_path_comp D e^ (ex x))) _).
    exact (ipo_id_le (hd_indexed D) _).
  Qed.

  (** Pitts's axiom (CA) in context [Γ]:
      [⊤ ≤ ∃ p : PX. ∀ x : X. (x ∈ p ⇔ R(γ, x))]. *)
  Definition IsWeakPowerObject (X PX : C) (mem : P (hd_prod BP PX X)) : Type
    := forall (Γ : C) (R : P (hd_prod BP Γ X)),
       ⊤ ≤ ex (all (hd_iff (rx (hd_times BP X (hd_pr2 BP)) mem)
                          (rx (hd_times BP X (hd_pr1 BP)) R))).

  Theorem tripos_weak (T : PowerObjects BP rx0) (X : C)
    : IsWeakPowerObject X (tp_pow T X) (tp_mem T X).
  Proof.
    intros Γ R.
    pose (χ := tp_compr T R).
    pose (s := bp_pair (BP Γ (tp_pow T X)) (cat_id Γ) χ).
    refine (le_trans _ (hd_ex_witness s (bp_pair_pr1 _ _ _) _)).
    refine (le_trans _ (hd_all_bc D s _)).
    apply (hd_all_adj D). refine (le_trans (hpo_top _) _).
    refine (le_trans _ (hd_rx_meet D _ _ _)).
    refine (le_trans _ (hpo_meet_mono (hd_rx_imp D _ _ _) (hd_rx_imp D _ _ _))).
    pose proof (hd_rx_times_comp X s (hd_pr2 BP) (tp_mem T X)) as [m1 m2].
    pose proof (hd_rx_times_comp X s (hd_pr1 BP) R) as [r1 r2].
    pose (e2 := ap (hd_times BP X) (bp_pair_pr2 (BP Γ (tp_pow T X)) (cat_id Γ) χ)).
    pose (e1 := ap (hd_times BP X) (bp_pair_pr1 (BP Γ (tp_pow T X)) (cat_id Γ) χ)
                @ hd_times_id BP Γ X).
    pose proof (hd_rx_path D e2 (tp_mem T X)) as m3.
    pose proof (hd_rx_path D e2^ (tp_mem T X)) as m4.
    pose proof (hd_rx_path D e1 R) as r3.
    pose proof (hd_rx_path D e1^ R) as r4.
    apply hd_iff_top.
    - refine (le_trans m1 (le_trans m3 (le_trans (tp_compr_le T R) _))).
      refine (le_trans (ipo_le_id (hd_indexed D) R) (le_trans r4 r2)).
    - refine (le_trans r1 (le_trans r3 (le_trans (ipo_id_le (hd_indexed D) R) _))).
      exact (le_trans (tp_le_compr T R) (le_trans m4 m2)).
  Qed.

End Weak.

(** * 4. Examples *)

Section Examples.

  Context {C : PreCategory} {BP : forall a b : C, BinProduct a b}
    {P : C -> Type} `{forall c, Meet (P c), forall c, Top (P c), forall c, Le (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod BP a b) -> P a}.

  Example hd_iff_unfold {c : C} (x y : P c)
    : hd_iff (imp0 := imp0) x y = imp0 c x y ⊓ imp0 c y x := idpath.

  Example isweakpowerobject_unfold (X PX : C) (mem : P (hd_prod BP PX X))
    : IsWeakPowerObject (rx0 := rx0) (imp0 := imp0) (ex0 := ex0) (all0 := all0) X PX mem
      = forall (Γ : C) (R : P (hd_prod BP Γ X)),
        ⊤ ≤ ex0 _ _ (all0 _ _ (hd_iff (imp0 := imp0) (rx0 _ _ (hd_times BP X (hd_pr2 BP)) mem)
                                     (rx0 _ _ (hd_times BP X (hd_pr1 BP)) R)))
    := idpath.

End Examples.
