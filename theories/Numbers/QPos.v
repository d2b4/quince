(** The positive rationals [Qpos], the index set of closeness in a
    premetric space: a positive rational is determined by its value,
    so [Qpos] is a set; sums, products, halves and thirds of positive
    rationals are positive, as are quotients, the difference of [q < r] and the
    minimum and maximum of two; and any two positive rationals have a common
    positive part.

    Re-proved from Coq-HoTT Classes.theory.rationals ([Qpos],
    [Qpos_plus], [pos_eq], [Qpos_isset], [Qpos_one], [Qpos_mult],
    [qpos_plus_comm], [Qpos_plus_assoc], [pos_split2], [pos_split3],
    [Qpos_meet], [Qpos_le_lt_min], the join of [Q+] as [qpos_max],
    [Qpos_lt_min], [Qpos_diff], [Qpos_diff_pr], and [pos_unconjugate]
    as [qpos_mult_div]) onto the Quince tower, over Numbers/Rationals
    rather than any model of the rationals' interface. Differences: [Qpos] is
    the subtype [{e : Q & 0 < e}] (moved here from
    Numbers/ConstructiveReals, which had it first), not a record; the
    halves and thirds are [qpos_half] and [qpos_third], not division
    in [Q+]; [qpos_lt_min] takes half the minimum as the common part;
    the inequalities are by [linarith]. Original: [1 / (n + 1)] as
    [qpos_recip_succ], below any positive rational for some [n].

    Contents:
    1. The positive rationals, and paths between them
    2. Sums, products and their laws
    3. Halves, thirds and quotients [qpos_div]
    4. Differences, minima, maxima and common parts
    5. Reciprocals of successors

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.rationals (`Q+`: `Qpos`,
    `Qpos_plus`, `pos_eq`, `Qpos_isset`, `Qpos_one`, `Qpos_mult`,
    `qpos_plus_comm`, `Qpos_plus_assoc`, `pos_split2`, `pos_split3`,
    `Qpos_meet`, the join as `qpos_max`, `Qpos_lt_min` (subsuming
    `Qpos_le_lt_min`), `Qpos_diff`, `Qpos_diff_pr`; `pos_unconjugate`, since
    2026-10-22; with the original `qpos_recip_succ`, 2026-10-22); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 617 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing
  OrderedField CRingTactic CFieldTactic.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax RationalsArchimedean Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The positive rationals, and paths between them *)

Definition Qpos : Type := { e : Q & 0 < e }.

(** A positive rational is determined by its value. *)
Definition path_qpos {d e : Qpos} (p : d.1 = e.1) : d = e
  := path_sigma_hprop d e p.

Global Instance ishset_qpos : IsHSet Qpos := _.

(** * 2. Sums, products and their laws *)

Definition qpos_plus (d e : Qpos) : Qpos
  := (d.1 + e.1; plus_pos_nonneg d.1 e.1 d.2 (strict_ordered_ring_lt_le 0 e.1 e.2)).

Example qpos_plus_Q
  : Q_eqb (qpos_plus (frac 1 2 tt; idpath) (frac 1 3 tt; idpath)).1 (frac 1 2 tt + frac 1 3 tt) = true
  := idpath.

Definition qpos_one : Qpos := (1; strict_ordered_ring_zero_lt_one).

Definition qpos_mult (d e : Qpos) : Qpos
  := (d.1 * e.1; strict_ordered_ring_mult_pos _ _ d.2 e.2).

Example qpos_mult_Q
  : Q_eqb (qpos_mult (frac 1 2 tt; idpath) (frac 2 3 tt; idpath)).1 (frac 1 3 tt) = true
  := idpath.

Lemma qpos_plus_comm (d e : Qpos) : qpos_plus d e = qpos_plus e d.
Proof. apply path_qpos. cbn. cring_paths. Qed.

Lemma qpos_plus_assoc (c d e : Qpos)
  : qpos_plus c (qpos_plus d e) = qpos_plus (qpos_plus c d) e.
Proof. apply path_qpos. cbn. cring_paths. Qed.

(** * 3. Halves, thirds and quotients *)

Definition Q_three : Q := 1 + 1 + 1.

Lemma Q_three_pos : 0 < Q_three.
Proof. unfold Q_three. linarith. Qed.

Definition qpos_half (e : Qpos) : Qpos
  := (e.1 / Q_two; strict_ordered_ring_mult_pos _ _ e.2 Q_half_pos).

Definition qpos_third (e : Qpos) : Qpos
  := (e.1 / Q_three; strict_ordered_ring_mult_pos _ _ e.2
       (Q_inv_pos Q_three Q_three_pos)).

Example qpos_half_Q
  : Q_eqb (qpos_half (frac 1 2 tt; idpath)).1 (frac 1 4 tt) = true := idpath.
Example qpos_third_Q
  : Q_eqb (qpos_third (frac 1 2 tt; idpath)).1 (frac 1 6 tt) = true := idpath.

Lemma qpos_split2 (e : Qpos) : e = qpos_plus (qpos_half e) (qpos_half e).
Proof. apply path_qpos. cbn. unfold Q_two. cfield_paths. exact Q_two_neq. Qed.

Lemma qpos_split3 (e : Qpos)
  : e = qpos_plus (qpos_plus (qpos_third e) (qpos_third e)) (qpos_third e).
Proof.
  apply path_qpos. cbn. transitivity (e.1 * (Q_three / Q_three)).
  { rewrite (Q_mult_inv Q_three (Q_pos_ne_zero _ Q_three_pos)). cring_paths. }
  set (t := / Q_three). unfold Q_three. cring_paths.
Qed.

(** The quotient [e / L], upstream's [e / L] in [Q+], with [L * (e / L) = e]. *)
Definition qpos_div (e L : Qpos) : Qpos
  := (e.1 / L.1; strict_ordered_ring_mult_pos _ _ e.2 (Q_inv_pos L.1 L.2)).

Example qpos_div_Q
  : Q_eqb (qpos_div (frac 1 2 tt; idpath) (frac 2 3 tt; idpath)).1 (frac 3 4 tt) = true
  := idpath.

Lemma qpos_mult_div (L e : Qpos) : qpos_mult L (qpos_div e L) = e.
Proof.
  apply path_qpos. cbn. cfield_paths.
  exact (Q_pos_ne_zero _ L.2).
Qed.

(** * 4. Differences, minima, maxima and common parts *)

Definition qpos_diff (q r : Q) (p : q < r) : Qpos := (r - q; sub_pos_of_lt q r p).

Lemma qpos_diff_pr (q r : Q) (p : q < r) : r = q + (qpos_diff q r p).1.
Proof. cbn. cring_paths. Qed.

Example qpos_diff_Q
  : Q_eqb (qpos_diff (frac 1 3 tt) (frac 1 2 tt) idpath).1 (frac 1 6 tt) = true := idpath.

Definition qpos_min (d e : Qpos) : Qpos := (Q_min d.1 e.1; Q_lt_min 0 _ _ d.2 e.2).

(** [Q_min] decides by an opaque comparison, so its value is an
    inequality rather than a computation. *)
Example qpos_min_le (d e : Qpos) : (qpos_min d e).1 ≤ d.1 := Q_min_le_l _ _.

Definition qpos_max (d e : Qpos) : Qpos
  := (Q_max d.1 e.1; Q_lt_le_trans _ _ _ d.2 (Q_le_max_l _ _)).

Example qpos_max_ge (d e : Qpos) : e.1 ≤ (qpos_max d e).1 := Q_le_max_r _ _.

(** Any two positive rationals are a common positive part plus a
    positive rest. *)
Lemma qpos_lt_min (a b : Qpos)
  : { c : Qpos & { ca : Qpos & { cb : Qpos & prod (a = qpos_plus c ca) (b = qpos_plus c cb) } } }.
Proof.
  set (c := qpos_half (qpos_min a b)).
  assert (pc : c.1 < (qpos_min a b).1).
  { pose proof (qpos_min a b).2 as h. change (0 < Q_min a.1 b.1) in h.
    change (Q_min a.1 b.1 / Q_two < Q_min a.1 b.1).
    revert h. generalize (Q_min a.1 b.1). intros x hx. unfold Q_two. linarith. }
  assert (pa : c.1 < a.1) by exact (Q_lt_le_trans _ _ _ pc (Q_min_le_l _ _)).
  assert (pb : c.1 < b.1) by exact (Q_lt_le_trans _ _ _ pc (Q_min_le_r _ _)).
  exists c, (qpos_diff _ _ pa), (qpos_diff _ _ pb). split.
  - apply path_qpos. exact (qpos_diff_pr _ _ pa).
  - apply path_qpos. exact (qpos_diff_pr _ _ pb).
Qed.

(** * 5. Reciprocals of successors *)

(** [1 / (n + 1)]. *)
Definition qpos_recip_succ (n : nat) : Qpos
  := qpos_div qpos_one (of_nat (S n); of_nat_pos n).

Example qpos_recip_succ_two : Q_eqb (qpos_recip_succ 2).1 (frac 1 3 tt) = true := idpath.

(** If [1 < m e], then [1 / (m + 1) < e]. *)
Lemma qpos_recip_succ_lt (e : Q) (pe : 0 < e) : merely { n : nat & (qpos_recip_succ n).1 < e }.
Proof.
  refine (Trunc_rec _ (Q_archimedean_scaled 1 e pe)). intros [m hm].
  apply tr. exists m.
  pose proof (ap pr1 (qpos_mult_div (of_nat (S m); of_nat_pos m) qpos_one)) as h.
  change ((of_nat (S m)) * (qpos_recip_succ m).1 = 1) in h.
  generalize dependent (qpos_recip_succ m).1. intros d h.
  change (of_nat (S m)) with (1 + of_nat (A := Q) m) in h.
  destruct (Q_trichotomy d e) as [[lt | eq] | gt].
  - exact lt.
  - destruct eq. linarith.
  - pose proof (Q_mult_lt_l (1 + of_nat m) _ _ (of_nat_pos m) gt). linarith.
Qed.
