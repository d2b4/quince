(** Biimplication in the fibres of a first-order hyperdoctrine. The
    biimplication [x ⇔ y = (x ⇒ y) ⊓ (y ⇒ x)] of [Logic/Tripos]
    ([hd_iff]) is reflexive, symmetric and transitive
    ([hd_iff_refl], [hd_iff_sym], [hd_iff_trans]); with [x] it gives
    [y] and with [y] it gives [x] ([hd_iff_elim_l], [hd_iff_elim_r]);
    two truths are equivalent ([hd_iff_of_both]); and reindexing
    commutes with it ([hd_rx_iff]). Implications compose on the way
    ([hd_imp_comp]).

    Original. The laws are those of intuitionistic propositional logic
    that UniMath's [CategoryTheory.Hyperdoctrines] proves in its
    internal language ([iff_refl], [iff_sym], [iff_trans],
    [iff_elim_left], [iff_elim_right], [iff_true_true]) and that its
    [PartialEqRels.PERSubobjectClassifier] uses; here they are
    inequalities in each fibre's Heyting preorder.

    Contents:
    1. The laws in one fibre
    2. Reindexing
    3. Examples

    Layer: Logic.
    Dependencies: Tripos, HyperdoctrineLaws, Hyperdoctrine,
    HeytingPreorder; Categories Category, BinProduct; Hierarchy
    Operations, Notations, Orders, Heyting; HoTT Basics, Types.Bool.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool.
From Quince.Hierarchy Require Import Operations Notations Orders Heyting.
From Quince.Categories Require Import Category BinProduct.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos.

Local Open Scope hierarchy_scope.

Section Iff.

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
  Local Notation iff := (hd_iff (imp0 := imp0)).

  Local Instance hd_heyting_fibre_iff (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  (** * 1. The laws in one fibre *)

  Lemma hd_imp_comp {c : C} (x y w : P c) : imp x y ⊓ imp y w ≤ imp x w.
  Proof.
    apply hpo_imp_intro.
    refine (le_trans (hpo_meet_intro _ _ _ (le_trans meet_l meet_r) _) (hpo_imp_elim y w)).
    exact (le_trans (hpo_meet_mono meet_l (le_refl x)) (hpo_imp_elim x y)).
  Qed.

  (** UniMath's [iff_refl], under any hypothesis. *)
  Lemma hd_iff_refl {c : C} (x w : P c) : w ≤ iff x x.
  Proof. apply hpo_meet_intro; apply hpo_imp_intro; exact meet_r. Qed.

  (** UniMath's [iff_sym]. *)
  Lemma hd_iff_sym {c : C} (x y : P c) : iff x y ≤ iff y x.
  Proof. exact (hpo_meet_swap _ _). Qed.

  (** UniMath's [iff_trans]. *)
  Lemma hd_iff_trans {c : C} (x y w : P c) : iff x y ⊓ iff y w ≤ iff x w.
  Proof.
    apply hpo_meet_intro.
    - exact (le_trans (hpo_meet_mono meet_l meet_l) (hd_imp_comp x y w)).
    - refine (le_trans (hpo_meet_mono meet_r meet_r) _).
      exact (le_trans (hpo_meet_swap _ _) (hd_imp_comp w y x)).
  Qed.

  (** UniMath's [iff_elim_left] and [iff_elim_right]. *)
  Lemma hd_iff_elim_l {c : C} (x y : P c) : iff x y ⊓ x ≤ y.
  Proof. exact (le_trans (hpo_meet_mono meet_l (le_refl x)) (hpo_imp_elim x y)). Qed.

  Lemma hd_iff_elim_r {c : C} (x y : P c) : iff x y ⊓ y ≤ x.
  Proof. exact (le_trans (hpo_meet_mono (hd_iff_sym x y) (le_refl y)) (hd_iff_elim_l y x)). Qed.

  (** UniMath's [iff_true_true]: two truths are equivalent. *)
  Lemma hd_iff_of_both {c : C} (x y : P c) : x ⊓ y ≤ iff x y.
  Proof.
    apply hpo_meet_intro; apply hpo_imp_intro.
    - exact (le_trans meet_l meet_r).
    - exact (le_trans meet_l meet_l).
  Qed.

  (** * 2. Reindexing *)

  (** Reindexing commutes with biimplication. *)
  Lemma hd_rx_iff {a b : C} (f : hom a b) (x y : P b)
    : (rx f (iff x y) ≤ iff (rx f x) (rx f y)) * (iff (rx f x) (rx f y) ≤ rx f (iff x y)).
  Proof.
    split.
    - refine (le_trans (hd_rx_meet_le D f _ _) _).
      exact (hpo_meet_mono (hd_rx_imp_le D f _ _) (hd_rx_imp_le D f _ _)).
    - refine (le_trans _ (hd_rx_meet D f _ _)).
      exact (hpo_meet_mono (hd_rx_imp D f _ _) (hd_rx_imp D f _ _)).
  Qed.

End Iff.

(** * 3. Examples *)

(** In the constant hyperdoctrine of the booleans, [x ⇔ y] is the
    boolean equivalence. *)
Example const_hd_iff_false_true {C : PreCategory} (c : C)
  : hd_iff (C := C) (P := fun _ => Bool) (H0 := fun _ => meet_bool)
      (imp0 := fun _ => Heyting.himp) (c := c) false true
    = false := idpath.

Example const_hd_iff_false_false {C : PreCategory} (c : C)
  : hd_iff (C := C) (P := fun _ => Bool) (H0 := fun _ => meet_bool)
      (imp0 := fun _ => Heyting.himp) (c := c) false false
    = true := idpath.
