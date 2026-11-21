(** Laws of first-order hyperdoctrines ([Logic/Hyperdoctrine]): the
    halves of each law that hold for any indexed Heyting preorder with
    adjoints, and Frobenius reciprocity.

    Reindexing along equal morphisms, and around a commuting square,
    agrees up to the order ([hd_rx_path], [hd_rx_square],
    [hd_rx_path_comp]); it preserves
    meets, joins and implication in the direction the structure does
    not assume ([hd_rx_meet_le], [hd_rx_le_join], [hd_rx_imp_le]). The
    units and counits of [∃ ⊣ π^* ⊣ ∀] and [Eq ⊣ δ^*] make the three
    monotone, and give the other half of Beck-Chevalley along [s × 1]
    ([hd_ex_bc_le], [hd_all_bc_le], [hd_eq_bc_le], the last through
    the square of [δ] over [s × 1], [hd_diag_times]). Any left adjoint
    [L ⊣ f^*] satisfies Frobenius, [y ∧ L x ≤ L (f^* y ∧ x)], by the
    implication ([hd_frobenius]), so [∃] and [Eq] do
    ([hd_ex_frobenius], [hd_eq_frobenius]). A Heyting preorder over
    every object, with identities for reindexing, the quantifiers and
    equality, is a first-order hyperdoctrine ([const_hyperdoctrine]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999),
    Definition 4.2.1, p. 233, where Frobenius is part of the
    definition; that it follows from fibred exponents is Jacobs's
    Lemma 1.9.12, p. 102, for coproducts, and his Exercise 3.4.2 (i),
    p. 199, for equality, and is remarked in the header of UniMath's
    [CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine], read for
    comparison only. Jacobs's statement is an isomorphism; here it is
    the half that does not hold always.

    Contents:
    1. Derived laws: preservation, Beck-Chevalley, Frobenius
    2. The constant hyperdoctrine
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Heyting.
From Quince.Categories Require Import Category BinProduct.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine.

Local Open Scope hierarchy_scope.

(** * 1. Derived laws: preservation, Beck-Chevalley, Frobenius *)

Section Derived.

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
  Local Notation eq := (eq0 _ _).

  Local Instance hd_heyting_fibre (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  Lemma hd_rx_mono {a b : C} (f : hom a b) {x y : P b} : x ≤ y -> rx f x ≤ rx f y.
  Proof. exact (ipo_mono (hd_indexed D) f). Qed.

  (** Reindexing along equal morphisms. *)
  Lemma hd_rx_path {a b : C} {f g : hom a b} (e : f = g) (x : P b) : rx f x ≤ rx g x.
  Proof. destruct e. exact (le_refl _). Qed.

  (** [(g ∘ f)^* ≤ f^* g^*] for a commuting square, both ways round. *)
  Lemma hd_rx_square {a b b' c : C} {f : hom a b} {g : hom b c} {f' : hom a b'}
    {g' : hom b' c} (e : cat_comp f g = cat_comp f' g') (x : P c)
    : rx f (rx g x) ≤ rx f' (rx g' x).
  Proof.
    refine (le_trans (ipo_le_comp (hd_indexed D) f g x) _).
    refine (le_trans (hd_rx_path e x) _).
    exact (ipo_comp_le (hd_indexed D) f' g' x).
  Qed.

  (** Reindexing along [h = g ∘ f] is [f^* g^*], both ways. *)
  Lemma hd_rx_path_comp {a b c : C} {h : hom a c} {f : hom a b} {g : hom b c}
    (e : h = cat_comp f g) (x : P c)
    : (rx h x ≤ rx f (rx g x)) * (rx f (rx g x) ≤ rx h x).
  Proof.
    exact (le_trans (hd_rx_path e x) (ipo_comp_le (hd_indexed D) f g x),
           le_trans (ipo_le_comp (hd_indexed D) f g x) (hd_rx_path e^ x)).
  Qed.

  Lemma hd_rx_meet_le {a b : C} (f : hom a b) (x y : P b) : rx f (x ⊓ y) ≤ rx f x ⊓ rx f y.
  Proof.
    apply hpo_meet_intro; apply hd_rx_mono; [apply hpo_meet_l | apply hpo_meet_r].
  Qed.

  Lemma hd_rx_le_join {a b : C} (f : hom a b) (x y : P b) : rx f x ⊔ rx f y ≤ rx f (x ⊔ y).
  Proof.
    apply hpo_join_elim; apply hd_rx_mono; [apply hpo_join_l | apply hpo_join_r].
  Qed.

  Lemma hd_rx_imp_le {a b : C} (f : hom a b) (x y : P b)
    : rx f (imp x y) ≤ imp (rx f x) (rx f y).
  Proof.
    apply hpo_imp_intro.
    refine (le_trans (hd_rx_meet D f _ _) _).
    exact (hd_rx_mono f (hpo_imp_elim x y)).
  Qed.

  (** Units and counits of the three adjunctions. *)
  Lemma hd_ex_unit {a b : C} (x : P (hd_prod BP a b)) : x ≤ rx (hd_pr1 BP) (ex x).
  Proof. exact (fst (hd_ex_adj D x _) (le_refl _)). Qed.

  Lemma hd_all_counit {a b : C} (x : P (hd_prod BP a b)) : rx (hd_pr1 BP) (all x) ≤ x.
  Proof. exact (fst (hd_all_adj D x _) (le_refl _)). Qed.

  Lemma hd_eq_unit {a b : C} (x : P (hd_prod BP a b)) : x ≤ rx (hd_diag BP a b) (eq x).
  Proof. exact (fst (hd_eq_adj D x _) (le_refl _)). Qed.

  Lemma hd_ex_mono {a b : C} {x y : P (hd_prod BP a b)} : x ≤ y -> ex x ≤ ex y.
  Proof. intro p. apply (snd (hd_ex_adj D x _)). exact (le_trans p (hd_ex_unit y)). Qed.

  Lemma hd_all_mono {a b : C} {x y : P (hd_prod BP a b)} : x ≤ y -> all x ≤ all y.
  Proof. intro p. apply (snd (hd_all_adj D y _)). exact (le_trans (hd_all_counit x) p). Qed.

  Lemma hd_eq_mono {a b : C} {x y : P (hd_prod BP a b)} : x ≤ y -> eq x ≤ eq y.
  Proof. intro p. apply (snd (hd_eq_adj D x _)). exact (le_trans p (hd_eq_unit y)). Qed.

  (** The halves of Beck-Chevalley that hold for any adjoints. *)
  Lemma hd_ex_bc_le {c a b : C} (s : hom c a) (x : P (hd_prod BP a b))
    : ex (rx (hd_times BP b s) x) ≤ rx s (ex x).
  Proof.
    apply (snd (hd_ex_adj D _ _)).
    refine (le_trans (hd_rx_mono _ (hd_ex_unit x)) _).
    exact (hd_rx_square (hd_times_pr1 BP b s) _).
  Qed.

  Lemma hd_all_bc_le {c a b : C} (s : hom c a) (x : P (hd_prod BP a b))
    : rx s (all x) ≤ all (rx (hd_times BP b s) x).
  Proof.
    apply (snd (hd_all_adj D _ _)).
    refine (le_trans (hd_rx_square (hd_times_pr1 BP b s)^ _) _).
    exact (hd_rx_mono _ (hd_all_counit x)).
  Qed.

  Lemma hd_eq_bc_le {c a b : C} (s : hom c a) (x : P (hd_prod BP a b))
    : eq (rx (hd_times BP b s) x) ≤ rx (hd_times BP b (hd_times BP b s)) (eq x).
  Proof.
    apply (snd (hd_eq_adj D _ _)).
    refine (le_trans (hd_rx_mono _ (hd_eq_unit x)) _).
    exact (hd_rx_square (hd_diag_times BP b s) _).
  Qed.

  (** Frobenius reciprocity for any left adjoint [L ⊣ f^*]: with the
      implication, [y ∧ L x ≤ L (f^* y ∧ x)]. *)
  Lemma hd_frobenius {a b : C} (f : hom a b) (L : P a -> P b)
    (adj : forall (x : P a) (y : P b), L x ≤ y <-> x ≤ rx f y) (x : P a) (y : P b)
    : y ⊓ L x ≤ L (rx f y ⊓ x).
  Proof.
    refine (le_trans (hpo_meet_swap _ _) _).
    apply (hpo_imp_adj (imp := imp0 _)).
    apply (snd (adj _ _)).
    refine (le_trans _ (hd_rx_imp D f _ _)).
    apply hpo_imp_intro.
    refine (le_trans (hpo_meet_swap _ _) _).
    exact (fst (adj _ _) (le_refl _)).
  Qed.

  Lemma hd_ex_frobenius {a b : C} (x : P (hd_prod BP a b)) (y : P a)
    : y ⊓ ex x ≤ ex (rx (hd_pr1 BP) y ⊓ x).
  Proof. exact (hd_frobenius _ _ (hd_ex_adj D) x y). Qed.

  Lemma hd_eq_frobenius {a b : C} (x : P (hd_prod BP a b))
    (y : P (hd_prod BP (hd_prod BP a b) b))
    : y ⊓ eq x ≤ eq (rx (hd_diag BP a b) y ⊓ x).
  Proof. exact (hd_frobenius _ _ (hd_eq_adj D) x y). Qed.

End Derived.

(** * 2. The constant hyperdoctrine *)

(** A Heyting preorder over every object, reindexing, the quantifiers
    and equality all identities. *)
Section Constant.

  Context {C : PreCategory} (BP : forall a b : C, BinProduct a b)
    {A : Type} {imp : A -> A -> A} `{IsHeytingPreorder A imp}.

  Definition const_rx {a b : C} (f : hom a b) (x : A) : A := x.

  Definition const_quant {a b : C} (x : A) : A := x.

  Lemma const_hyperdoctrine
    : @IsFoHyperdoctrine C BP (fun _ => A) (fun _ => _) (fun _ => _) (fun _ => _)
        (fun _ => _) (fun _ => _) (@const_rx) (fun _ => imp)
        (@const_quant) (@const_quant) (@const_quant).
  Proof.
    pose (r := hpo_refl (imp := imp)).
    snapply Build_IsFoHyperdoctrine.
    1: snapply Build_IsIndexedPreorder.
    1: (intro; exact _).
    1: (intros a b f x y p; exact p).
    5: (intro; exact _).
    all: intros; first [exact (r _) | split; exact idmap].
  Qed.

End Constant.

(** * 3. Examples *)

Example const_rx_bool {C : PreCategory} {a b : C} (f : hom a b)
  : const_rx f true = true := idpath.

Example const_quant_bool {C : PreCategory} {a b : C}
  : const_quant (C := C) (a := a) (b := b) false = false := idpath.

(** The booleans, as a Heyting algebra, over any category. *)
Example const_hyperdoctrine_bool {C : PreCategory} (BP : forall a b : C, BinProduct a b)
  : @IsFoHyperdoctrine C BP (fun _ => Bool) (fun _ => _) (fun _ => _) (fun _ => _)
      (fun _ => _) (fun _ => _) (@const_rx C Bool) (fun _ => himp)
      (@const_quant C Bool) (@const_quant C Bool) (@const_quant C Bool)
  := const_hyperdoctrine BP.

