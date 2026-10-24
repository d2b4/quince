(** Dedekind cuts under an apartness, without excluded middle: two cuts
    are apart when one is below the other, a tight apartness under
    [Univalence]; with the order of CutsOrder this is a full
    pseudo-order. Section 1 holds the order facts that need no excluded
    middle, moved here from CutsField. The minimum, the maximum and the
    lattice order are in CutsMinMax.

    Original. The statements are the HoTT Book's (first edition,
    section 11.2.1: weak linearity (11.2.3), the apartness before
    Theorem 11.2.4, and the order clauses of Definition 11.2.7), cited
    for their statements only; the proofs are written fresh.

    Contents:
    1. Constructive order facts
    2. Apartness and the pseudo-order
    3. Examples

    Layer: Numbers.
    Dependencies: Rationals, RationalsOrderedField, RationalsTactic,
    Linarith, Cuts, CutsAdd, CutsAddLaws, CutsMult, CutsMultLaws,
    CutsOrder, CutsOrderAlg, CutsRing, Hierarchy Operations,
    Notations, Orders, Apartness, Monoid, Ring, PseudoOrder; HoTT
    Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring
  PseudoOrder.
From Quince.Numbers Require Import Rationals RationalsOrderedField RationalsTactic Linarith
  Cuts CutsAdd CutsAddLaws CutsMult CutsMultLaws CutsOrder CutsOrderAlg CutsRing.
Local Open Scope hierarchy_scope.

(** * 1. Constructive order facts *)

Lemma cut_not_lt_le (x y : Cut) : ~ cut_lt x y -> cut_le y x.
Proof.
  intros n q l. refine (Trunc_rec _ (fst (cut_lower_rounded y q) l)). intros [r [p l']].
  refine (Trunc_rec _ (cut_located x q r p)). intros [lx | ux].
  - exact lx.
  - exact (Empty_rec (n (tr (r; (ux, l'))))).
Qed.

Lemma cut_neg_pos (x : Cut) : cut_lt x cut_zero -> cut_lt cut_zero (cut_neg x).
Proof.
  intro h. refine (Trunc_functor (-1) _ h). intros [q [u l]]. change (q < 0) in l.
  exists (- q). split.
  - change (0 < - q). linarith.
  - change (upper x (- - q)). refine (transport (upper x) _ u). q_ring.
Qed.

Section Univalent.
  Context `{Univalence}.

  Lemma cut_sub_pos (y z : Cut) : cut_lt y z -> cut_lt cut_zero (cut_plus z (cut_neg y)).
  Proof.
    intro h. exact (transport (fun w => cut_lt w _) (cut_plus_neg_r y) (cut_plus_lt_r _ _ _ h)).
  Qed.

  Lemma cut_mult_lt_l (x y z : Cut) : cut_lt cut_zero x -> cut_lt y z -> cut_lt (x * y) (x * z).
  Proof.
    intros px h.
    pose proof (cut_plus_lt_r _ _ (x * y) (cut_mult_pos x _ px (cut_sub_pos y z h))) as k.
    refine (transport (fun w => cut_lt w _) (cut_plus_zero_l _)
              (transport (fun w => cut_lt _ w) _ k)).
    change (x * (z + - y) + x * y = x * z).
    refine (ap (fun w => w + x * y) (ring_distr_l x z (- y)) @ _).
    refine ((sg_assoc (op := plus) _ _ _)^ @ _).
    refine (ap (plus (x * z)) (ring_distr_l x (- y) y)^ @ _).
    refine (ap (fun w => x * z + x * w) (group_inv_l (op := plus) (unit := zero) y) @ _).
    refine (ap (plus (x * z)) (ring_mult_0_r x) @ _).
    exact (monoid_unit_r (op := plus) (unit := zero) _).
  Qed.

End Univalent.

(** * 2. Apartness and the pseudo-order *)

Lemma cut_lt_asym (x y : Cut) : cut_lt x y -> cut_lt y x -> Empty.
Proof.
  intros h k. exact (cut_lt_irrefl x (cut_lt_trans _ _ _ h k)).
Qed.

(** The two strict orders exclude each other, so their sum is already a
    proposition and needs no truncation. *)
Definition cut_apart (x y : Cut) : Type := (cut_lt x y) + (cut_lt y x).

#[export] Instance apart_cut : Apart Cut := cut_apart.

Global Instance ishprop_cut_apart (x y : Cut) : IsHProp (cut_apart x y).
Proof.
  exact (ishprop_sum _ _ (cut_lt_asym x y)).
Qed.

Global Instance isapart_cut : IsApart Cut.
Proof.
  snapply Build_IsApart.
  - exact ishprop_cut_apart.
  - intros x [h | h]; exact (cut_lt_irrefl x h).
  - intros x y [h | h]; [exact (inr h) | exact (inl h)].
  - intros x y [h | h] z.
    + refine (Trunc_functor (-1) _ (cut_lt_cotrans x y z h)).
      intros [k | k]; [exact (inl (inl k)) | exact (inr (inl k))].
    + refine (Trunc_functor (-1) _ (cut_lt_cotrans y x z h)).
      intros [k | k]; [exact (inr (inr k)) | exact (inl (inr k))].
Qed.

Section Tight.
  Context `{Univalence}.

  Global Instance istightapart_cut : IsTightApart Cut.
  Proof.
    snapply Build_IsTightApart.
    - exact isapart_cut.
    - intros x y n. apply cut_le_antisym.
      + exact (cut_not_lt_le y x (fun h => n (inr h))).
      + exact (cut_not_lt_le x y (fun h => n (inl h))).
  Qed.

  Global Instance ispseudoorder_cut : IsPseudoOrder Cut.
  Proof.
    snapply Build_IsPseudoOrder.
    - exact istightapart_cut.
    - intros x y. exact _.
    - intros x y [h k]. exact (cut_lt_asym x y h k).
    - intros x y h z. exact (cut_lt_cotrans x y z h).
    - intros x y. exact (idmap, idmap).
  Qed.

  Global Instance ishprop_cut_le (x y : Cut) : IsHProp (cut_le x y).
  Proof.
    unfold cut_le. exact _.
  Qed.

  Global Instance isfullpseudoorder_cut : IsFullPseudoOrder Cut.
  Proof.
    snapply Build_IsFullPseudoOrder.
    - exact ispseudoorder_cut.
    - exact ishprop_cut_le.
    - intros x y. split.
      + intros h k. exact (cut_lt_irrefl x (cut_le_lt_trans x y x h k)).
      + exact (cut_not_lt_le y x).
  Qed.

End Tight.

(** * 3. Examples *)

(** Zero and one are apart. *)
Example cut_zero_one_apart : cut_apart cut_zero cut_one := inl cut_zero_lt_one.
