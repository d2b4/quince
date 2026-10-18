(** The order on Dedekind cuts: [cut_lt x y] holds when merely some
    rational is an upper bound of [x] and a lower bound of [y];
    [cut_le x y] when every lower bound of [x] is one of [y]. The strict
    order is irreflexive, transitive and cotransitive; the non-strict
    one is a partial order, under Univalence for antisymmetry, and
    contains the strict one. The rational cuts embed the order of the
    rationals.

    Original. The definitions are the HoTT Book's (section 11.2), cited
    for their statements only; the proofs are written fresh.

    Contents:
    1. The strict order
    2. The non-strict order
    3. Rational cuts

    Layer: Numbers.
    Dependencies: Rationals, RationalsOrder, RationalsOrderedField,
    RationalsTactic, RationalsMinMax, Cuts, CutsSep, Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Rationals RationalsOrder RationalsOrderedField RationalsTactic
  RationalsMinMax Cuts CutsSep.
Local Open Scope hierarchy_scope.

(** * 1. The strict order *)

Definition cut_lt (x y : Cut) : Type := merely {q : Q & prod (upper x q) (lower y q)}.

Lemma cut_lt_irrefl (x : Cut) : cut_lt x x -> Empty.
Proof. intro h. refine (Trunc_rec _ h). intros [q [u l]]. exact (cut_disjoint x q l u). Qed.

Lemma cut_lt_trans (x y z : Cut) : cut_lt x y -> cut_lt y z -> cut_lt x z.
Proof.
  intros h h'. refine (Trunc_rec _ h). intros [q [u l]].
  refine (Trunc_functor (-1) _ h'). intros [r [u' l']].
  exact (r; (upper_up x q r (lower_lt_upper y q r l u') u, l')).
Qed.

Lemma cut_lt_cotrans (x y z : Cut) : cut_lt x y -> merely (cut_lt x z + cut_lt z y).
Proof.
  intro h. refine (Trunc_rec _ h). intros [q [u l]].
  refine (Trunc_rec _ (fst (cut_lower_rounded y q) l)). intros [r [p l']].
  refine (Trunc_functor (-1) _ (cut_located z q r p)). intros [lz | uz].
  - left. exact (tr (q; (u, lz))).
  - right. exact (tr (r; (uz, l'))).
Qed.

(** * 2. The non-strict order *)

Definition cut_le (x y : Cut) : Type := forall q, lower x q -> lower y q.

Lemma cut_le_refl (x : Cut) : cut_le x x.
Proof. intros q l. exact l. Qed.

Lemma cut_le_trans (x y z : Cut) : cut_le x y -> cut_le y z -> cut_le x z.
Proof. intros h h' q l. exact (h' q (h q l)). Qed.

Lemma cut_le_antisym `{Univalence} (x y : Cut) : cut_le x y -> cut_le y x -> x = y.
Proof.
  intros h h'. apply cut_eq_sep.
  - intros q l u. exact (cut_disjoint y q (h q l) u).
  - intros q l u. exact (cut_disjoint x q (h' q l) u).
Qed.

Lemma cut_lt_le (x y : Cut) : cut_lt x y -> cut_le x y.
Proof.
  intros h q l. refine (Trunc_rec _ h). intros [r [u l']].
  exact (lower_down y q r (lower_lt_upper x q r l u) l').
Qed.

(** Upper bounds go the other way. *)
Lemma cut_le_upper (x y : Cut) (r : Q) : cut_le x y -> upper y r -> upper x r.
Proof.
  intros h u. refine (Trunc_rec _ (fst (cut_upper_rounded y r) u)). intros [q [p u']].
  refine (Trunc_rec _ (cut_located x q r p)). intros [l | u''].
  - exact (Empty_rec (cut_disjoint y q (h q l) u')).
  - exact u''.
Qed.

Lemma cut_le_lt_trans (x y z : Cut) : cut_le x y -> cut_lt y z -> cut_lt x z.
Proof.
  intros h h'. refine (Trunc_functor (-1) _ h'). intros [q [u l]].
  exact (q; (cut_le_upper x y q h u, l)).
Qed.

Lemma cut_lt_le_trans (x y z : Cut) : cut_lt x y -> cut_le y z -> cut_lt x z.
Proof.
  intros h h'. refine (Trunc_functor (-1) _ h). intros [q [u l]].
  exact (q; (u, h' q l)).
Qed.

(** * 3. Rational cuts *)

Lemma Q_cut_lt (p q : Q) : p < q -> cut_lt (Q_cut p) (Q_cut q).
Proof. intro h. exact (tr (Q_mid p q; (Q_mid_lt_l p q h, Q_mid_lt_r p q h))). Qed.

Lemma Q_cut_lt_inv (p q : Q) : cut_lt (Q_cut p) (Q_cut q) -> p < q.
Proof.
  intro h. refine (Trunc_rec _ h). intros [r [u l]]. exact (Q_lt_trans p r q u l).
Qed.

Lemma Q_cut_le (p q : Q) : p ≤ q -> cut_le (Q_cut p) (Q_cut q).
Proof. intros h s l. exact (Q_lt_le_trans s p q l h). Qed.

Example Q_cut_zero_lt_one : cut_lt (Q_cut 0) (Q_cut 1) := Q_cut_lt 0 1 idpath.
