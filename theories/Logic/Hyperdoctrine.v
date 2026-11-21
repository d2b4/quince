(** First-order hyperdoctrines: a preorder of predicates over each
    object of a category with binary products, reindexed along its
    morphisms, with the connectives of intuitionistic logic in each
    fibre and quantifiers and equality as adjoints to reindexing.

    An indexed preorder ([IsIndexedPreorder]) has reindexing maps
    [f^*] that are monotone and functorial up to the preorder's
    equivalence. A first-order hyperdoctrine ([IsFoHyperdoctrine]) is
    an indexed preorder whose fibres are Heyting preorders
    ([Logic/HeytingPreorder]), whose reindexing preserves the
    connectives, and which has, for the projection [π : Γ × A -> Γ],
    adjoints [∃ ⊣ π^* ⊣ ∀] and, for the contraction
    [δ : Γ × A -> (Γ × A) × A] ([hd_diag]), a left adjoint [Eq ⊣ δ^*],
    each stable under reindexing along [s × 1] ([hd_times], a functor
    in [s]: [hd_times_id], [hd_times_comp]), Beck-Chevalley. Each law is stated in the half that does not hold
    always; [Logic/HyperdoctrineLaws] derives the other halves and
    Frobenius.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999),
    Definition 4.2.1 (iii), p. 233: a first-order fibration is a
    fibred preorder over a category with finite products, with fibred
    finite products, coproducts and exponents, simple products and
    coproducts ([∀], [∃]) and fibred equality [Eq ⊣ δ^*], Frobenius
    for [∃] and [Eq]. Here the fibration is given in indexed form, as
    a family of preorders with reindexing maps, the base has chosen
    binary products only, with no terminal object, and Frobenius is
    derived, not assumed. Beck-Chevalley along [s × 1] is the condition
    of Definition 1.9.1, pp. 94-95, for [∀] and [∃], and of Definition
    3.4.1, pp. 190-191, for [Eq]. UniMath's
    [CategoryTheory.Hyperdoctrines.Hyperdoctrine] and
    [FirstOrderHyperdoctrine] use displayed categories, with adjoints
    along every morphism; they were read for comparison only.

    Contents:
    1. Indexed preorders
    2. Binary products: [s × 1] and the contraction
    3. First-order hyperdoctrines
    4. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category BinProduct Exponential.
From Quince.Logic Require Import HeytingPreorder.

Local Open Scope hierarchy_scope.

(** * 1. Indexed preorders *)

(** Reindexing [rx f] along [f : a -> b] sends predicates over [b] to
    predicates over [a]; it is monotone, and functorial up to the
    preorder's equivalence. *)
Record IsIndexedPreorder {C : PreCategory} (P : C -> Type) `{forall c, Le (P c)}
  (rx : forall {a b : C}, hom a b -> P b -> P a) := {
  ipo_preorder : forall c : C, IsPreOrder (P c) ;
  ipo_mono : forall {a b : C} (f : hom a b) {x y : P b}, x ≤ y -> rx f x ≤ rx f y ;
  ipo_id_le : forall {c : C} (x : P c), rx (cat_id c) x ≤ x ;
  ipo_le_id : forall {c : C} (x : P c), x ≤ rx (cat_id c) x ;
  ipo_comp_le : forall {a b c : C} (f : hom a b) (g : hom b c) (x : P c),
    rx (cat_comp f g) x ≤ rx f (rx g x) ;
  ipo_le_comp : forall {a b c : C} (f : hom a b) (g : hom b c) (x : P c),
    rx f (rx g x) ≤ rx (cat_comp f g) x }.

Arguments ipo_preorder {C P _ rx} _ c.
Arguments ipo_mono {C P _ rx} _ {a b} f {x y} _.
Arguments ipo_id_le {C P _ rx} _ {c} x.
Arguments ipo_le_id {C P _ rx} _ {c} x.
Arguments ipo_comp_le {C P _ rx} _ {a b c} f g x.
Arguments ipo_le_comp {C P _ rx} _ {a b c} f g x.

(** * 2. Binary products: [s × 1] and the contraction *)

Section Products.

  Context {C : PreCategory} (BP : forall a b : C, BinProduct a b).

  Definition hd_prod (a b : C) : C := bp_ob (BP a b).

  Definition hd_pr1 {a b : C} : hom (hd_prod a b) a := bp_pr1 (BP a b).

  Definition hd_pr2 {a b : C} : hom (hd_prod a b) b := bp_pr2 (BP a b).

  (** [s × 1 : c × b -> a × b]. *)
  Definition hd_times (b : C) {c a : C} (s : hom c a) : hom (hd_prod c b) (hd_prod a b)
    := bp_pair (BP a b) (cat_comp hd_pr1 s) hd_pr2.

  (** Jacobs's contraction [δ(a, b) : a × b -> (a × b) × b],
      [(x, y) ↦ (x, y, y)]. *)
  Definition hd_diag (a b : C) : hom (hd_prod a b) (hd_prod (hd_prod a b) b)
    := bp_pair (BP (hd_prod a b) b) (cat_id _) hd_pr2.

  Lemma hd_times_pr1 (b : C) {c a : C} (s : hom c a)
    : cat_comp (hd_times b s) hd_pr1 = cat_comp hd_pr1 s.
  Proof. exact (bp_pair_pr1 _ _ _). Qed.

  Lemma hd_times_pr2 (b : C) {c a : C} (s : hom c a)
    : cat_comp (hd_times b s) hd_pr2 = hd_pr2.
  Proof. exact (bp_pair_pr2 _ _ _). Qed.

  (** The square of [δ] over [s × 1]. *)
  Lemma hd_diag_times (b : C) {c a : C} (s : hom c a)
    : cat_comp (hd_times b s) (hd_diag a b)
      = cat_comp (hd_diag c b) (hd_times b (hd_times b s)).
  Proof.
    apply (bp_unique (BP (hd_prod a b) b)).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr1 _ _ _) @ id_right _ @ _).
      refine (_ @ assoc _ _ _).
      refine (_ @ (ap (cat_comp _) (hd_times_pr1 b _))^).
      refine (_ @ assoc' _ _ _).
      exact ((id_left _)^ @ ap (fun h => cat_comp h _) (bp_pair_pr1 _ _ _)^).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr2 _ _ _) @ hd_times_pr2 b s @ _).
      refine (_ @ assoc _ _ _).
      refine (_ @ (ap (cat_comp _) (hd_times_pr2 b _))^).
      exact (bp_pair_pr2 _ _ _)^.
  Qed.

  (** [s × 1] is [bp_map s 1], so [s ↦ s × 1] is a functor. *)
  Lemma hd_times_bp_map (b : C) {c a : C} (s : hom c a)
    : hd_times b s = bp_map BP s (cat_id b).
  Proof. exact (ap (bp_pair (BP a b) _) (id_right _)^). Qed.

  Lemma hd_times_id (a b : C) : hd_times b (cat_id a) = cat_id (hd_prod a b).
  Proof. exact (hd_times_bp_map b _ @ bp_map_id BP a b). Qed.

  Lemma hd_times_comp (b : C) {c d a : C} (s : hom c d) (t : hom d a)
    : hd_times b (cat_comp s t) = cat_comp (hd_times b s) (hd_times b t).
  Proof.
    refine (hd_times_bp_map b _ @ _ @ bp_map_comp BP s t _ _
            @ ap011 cat_comp (hd_times_bp_map b s)^ (hd_times_bp_map b t)^).
    exact (ap (bp_map BP _) (id_left _)^).
  Qed.

End Products.

(** * 3. First-order hyperdoctrines *)

(** Jacobs's Definition 4.2.1 (iii) in indexed form: Heyting preorders
    as fibres, the connectives preserved by reindexing (the half that
    does not hold always), [∃ ⊣ π^* ⊣ ∀] along [π : a × b -> a] and
    [Eq ⊣ δ^*], with Beck-Chevalley along [s × 1]. *)
Record IsFoHyperdoctrine {C : PreCategory} (BP : forall a b : C, BinProduct a b)
  (P : C -> Type) `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
    forall c, Top (P c), forall c, Bot (P c)}
  (rx : forall {a b : C}, hom a b -> P b -> P a)
  (imp : forall {c : C}, P c -> P c -> P c)
  (ex all : forall {a b : C}, P (hd_prod BP a b) -> P a)
  (eq : forall {a b : C}, P (hd_prod BP a b) -> P (hd_prod BP (hd_prod BP a b) b)) := {
  hd_indexed : IsIndexedPreorder P (@rx) ;
  hd_heyting : forall c : C, IsHeytingPreorder (P c) (@imp c) ;
  hd_rx_top : forall {a b : C} (f : hom a b), ⊤ ≤ rx f ⊤ ;
  hd_rx_meet : forall {a b : C} (f : hom a b) (x y : P b), rx f x ⊓ rx f y ≤ rx f (x ⊓ y) ;
  hd_rx_bot : forall {a b : C} (f : hom a b), rx f ⊥ ≤ ⊥ ;
  hd_rx_join : forall {a b : C} (f : hom a b) (x y : P b), rx f (x ⊔ y) ≤ rx f x ⊔ rx f y ;
  hd_rx_imp : forall {a b : C} (f : hom a b) (x y : P b), imp (rx f x) (rx f y) ≤ rx f (imp x y) ;
  hd_ex_adj : forall {a b : C} (x : P (hd_prod BP a b)) (y : P a),
    ex x ≤ y <-> x ≤ rx (hd_pr1 BP) y ;
  hd_all_adj : forall {a b : C} (x : P (hd_prod BP a b)) (y : P a),
    y ≤ all x <-> rx (hd_pr1 BP) y ≤ x ;
  hd_eq_adj : forall {a b : C} (x : P (hd_prod BP a b)) (y : P (hd_prod BP (hd_prod BP a b) b)),
    eq x ≤ y <-> x ≤ rx (hd_diag BP a b) y ;
  hd_ex_bc : forall {c a b : C} (s : hom c a) (x : P (hd_prod BP a b)),
    rx s (ex x) ≤ ex (rx (hd_times BP b s) x) ;
  hd_all_bc : forall {c a b : C} (s : hom c a) (x : P (hd_prod BP a b)),
    all (rx (hd_times BP b s) x) ≤ rx s (all x) ;
  hd_eq_bc : forall {c a b : C} (s : hom c a) (x : P (hd_prod BP a b)),
    rx (hd_times BP b (hd_times BP b s)) (eq x) ≤ eq (rx (hd_times BP b s) x) }.

Arguments hd_indexed {C BP P _ _ _ _ _ rx imp ex all eq} _.
Arguments hd_heyting {C BP P _ _ _ _ _ rx imp ex all eq} _ c.
Arguments hd_rx_top {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} f.
Arguments hd_rx_meet {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} f x y.
Arguments hd_rx_bot {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} f.
Arguments hd_rx_join {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} f x y.
Arguments hd_rx_imp {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} f x y.
Arguments hd_ex_adj {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} x y.
Arguments hd_all_adj {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} x y.
Arguments hd_eq_adj {C BP P _ _ _ _ _ rx imp ex all eq} _ {a b} x y.
Arguments hd_ex_bc {C BP P _ _ _ _ _ rx imp ex all eq} _ {c a b} s x.
Arguments hd_all_bc {C BP P _ _ _ _ _ rx imp ex all eq} _ {c a b} s x.
Arguments hd_eq_bc {C BP P _ _ _ _ _ rx imp ex all eq} _ {c a b} s x.

(** * 4. Examples *)

Example hd_prod_unfold {C : PreCategory} (BP : forall a b : C, BinProduct a b) (a b : C)
  : hd_prod BP a b = bp_ob (BP a b) := idpath.

Example hd_times_unfold {C : PreCategory} (BP : forall a b : C, BinProduct a b) {a b c : C}
  (s : hom c a)
  : hd_times BP b s = bp_pair (BP a b) (cat_comp (hd_pr1 BP) s) (hd_pr2 BP) := idpath.

Example hd_diag_unfold {C : PreCategory} (BP : forall a b : C, BinProduct a b) (a b : C)
  : hd_diag BP a b = bp_pair (BP (hd_prod BP a b) b) (cat_id _) (hd_pr2 BP) := idpath.
