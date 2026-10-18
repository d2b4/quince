(** Dedekind cuts as a commutative ring on the hierarchy: the operation
    and order instances on [Cut], the additive group and multiplicative
    monoid from the laws of CutsAddLaws and CutsMultLaws, and the
    commutative ring, all under Univalence. The rational cuts preserve
    addition, so the image of a natural number is the cut of its image
    in the rationals.

    Original; nothing is copied.

    Contents:
    1. Operation and order instances
    2. The commutative ring
    3. Rational cuts and the naturals

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsOrder,
    RationalsOrderedField, RationalsMinMax, Cuts, CutsAdd, CutsAddLaws,
    CutsMult, CutsMultLaws, CutsSep, CutsOrder, Hierarchy Operations,
    Notations, Monoid, Ring, OrderedRing; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsOrder RationalsOrderedField
  RationalsMinMax Cuts CutsAdd CutsAddLaws CutsMult CutsMultLaws CutsSep CutsOrder.
Local Open Scope hierarchy_scope.

(** * 1. Operation and order instances *)

#[export] Instance plus_cut : Plus Cut := cut_plus.
#[export] Instance mult_cut : Mult Cut := cut_mult.
#[export] Instance zero_cut : Zero Cut := cut_zero.
#[export] Instance one_cut : One Cut := cut_one.
#[export] Instance neg_cut : Neg Cut := cut_neg.
#[export] Instance lt_cut : Lt Cut := cut_lt.
#[export] Instance le_cut : Le Cut := cut_le.

Example plus_cut_unfold (x y : Cut) : x + y = cut_plus x y := idpath.

(** * 2. The commutative ring *)

Section Ring.

  Context `{Univalence}.

  Global Instance isabgroup_plus_cut : IsAbGroup (A := Cut) plus zero neg.
  Proof.
    repeat constructor.
    - exact _.
    - exact cut_plus_assoc.
    - exact cut_plus_zero_l.
    - exact cut_plus_zero_r.
    - exact cut_plus_neg_l.
    - exact cut_plus_neg_r.
    - exact cut_plus_comm.
  Defined.

  Global Instance iscommutativemonoid_mult_cut : IsCommutativeMonoid (A := Cut) mult one.
  Proof.
    repeat constructor.
    - exact _.
    - intros x y z. exact (cut_mult_assoc x y z)^.
    - exact cut_mult_one_l.
    - exact cut_mult_one_r.
    - exact cut_mult_comm.
  Defined.

  Global Instance iscommutativering_cut : IsCommutativeRing Cut.
  Proof.
    constructor; [constructor |].
    - exact _.
    - exact (commonoid_monoid (op := mult) (unit := one)).
    - exact cut_mult_plus_distr_l.
    - exact cut_mult_plus_distr_r.
    - exact cut_mult_comm.
  Defined.

End Ring.

(** * 3. Rational cuts and the naturals *)

Lemma Q_cut_plus `{Univalence} (a b : Q) : Q_cut (a + b) = cut_plus (Q_cut a) (Q_cut b).
Proof.
  apply cut_eq_sep.
  - intros q l u. refine (Trunc_rec _ u). intros [r [s [[ur us] e]]].
    change (q < a + b) in l. change (a < r) in ur. change (b < s) in us.
    exact (Q_lt_irrefl q (Q_lt_trans _ _ _ l (Q_lt_rewrite_r e^ (Q_plus_lt_compat _ _ _ _ ur us)))).
  - intros q l u. refine (Trunc_rec _ l). intros [r [s [[lr ls] e]]].
    change (a + b < q) in u. change (r < a) in lr. change (s < b) in ls.
    exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (Q_lt_rewrite_l e^ (Q_plus_lt_compat _ _ _ _ lr ls)) u)).
Qed.

Lemma of_nat_cut `{Univalence} (n : nat) : of_nat (A := Cut) n = Q_cut (of_nat n).
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (cut_plus cut_one (of_nat n) = Q_cut (1 + of_nat n)).
  rewrite IH. exact (Q_cut_plus one (of_nat n))^.
Qed.
