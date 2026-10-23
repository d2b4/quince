(** Removing a member from one set of a family keeps Hall's condition,
    for one of any two members. The family is
    [t : Fin m -> Fin k -> Bool]; removing [y0] from [t i] lowers the
    total size of the sets by one. If [t] satisfies Hall's condition
    and [t i] has members [y1] and [y2], which differ, then removing
    [y1] or removing [y2] keeps it: were [A1] too large for the family
    without [y1], and [A2] for the family without [y2], both contain
    [i], and the neighbourhoods of [A1 ∪ A2] and of
    [(A1 ∩ A2) \ {i}] are covered, the first by either of the two
    smaller neighbourhoods and the second by both, so the condition for
    them gives [|A1| + |A2| - 1 <= (|A1| - 1) + (|A2| - 1)]. Hall's
    theorem is in [Hall].

    Original; Mathlib's [Combinatorics.Hall.Finite], at the commit
    recorded in docs/sources/ledger/Mathlib.md, proves Hall's theorem by
    splitting on a tight set of indices instead.

    Contents:
    1. Removing a member from one set
    2. One of two members can be removed

    Layer: Combinatorics.
    Dependencies: HallCondition, FinSubsets, GraphWalks, GraphDelete,
    SimpleGraph, ListSum, FiniteSum, Hierarchy Operations, Notations,
    Monoid; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph
  GraphDelete GraphWalks FinSubsets HallCondition.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_hall_remove : Plus nat := nat_add.
#[local] Instance zero_nat_hall_remove : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_hall_remove
  : IsCommutativeMonoid (A := nat) plus zero.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact nat_add_assoc.
    + exact nat_add_zero_l.
    + exact nat_add_zero_r.
  - exact nat_add_comm.
Qed.

Local Open Scope nat_scope.

Lemma andb_true_both (a b : Bool) (h : andb a b = true) : (a = true) * (b = true).
Proof. destruct a; [exact (idpath, h) | elim (false_ne_true h)]. Qed.

(** * 1. Removing a member from one set *)

(** The family with [y0] removed from the set of [i]. *)
Definition remove_member {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y0 : Fin k) : Fin m -> Fin k -> Bool
  := fun j y => andb (t j y) (negb (andb (fin_eqb j i) (fin_eqb y y0))).

Definition total_size {m k : nat} (t : Fin m -> Fin k -> Bool) : nat
  := sum_fin m (fun j => subset_size (t j)).

Example total_size_remove_ex
  : (total_size hall_ex, total_size (remove_member hall_ex fin_zero fin_zero))
    = (3, 2)
  := idpath.

Lemma remove_member_sub {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y0 : Fin k) (j : Fin m) (y : Fin k) (h : remove_member t i y0 j y = true)
  : t j y = true.
Proof. exact (fst (andb_true_both _ _ h)). Qed.

Lemma remove_member_other {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y0 : Fin k) (j : Fin m) (y : Fin k) (d : j <> i)
  : remove_member t i y0 j y = t j y.
Proof.
  unfold remove_member, fin_eqb.
  destruct (dec (j = i)) as [p | _]; [elim (d p) |]. cbn.
  destruct (t j y); reflexivity.
Qed.

Lemma total_size_remove {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y0 : Fin k) (h : t i y0 = true)
  : total_size t = S (total_size (remove_member t i y0)).
Proof.
  unfold total_size.
  refine (sum_fin_ext m _ (fun j => subset_size (remove_member t i y0 j)
                                    + bool_nat (fin_eqb j i)) _
          @ sum_fin_plus m _ _ @ ap _ (sum_fin_point i) @ nat_add_comm _ 1).
  intro j. unfold subset_size.
  refine (sum_fin_ext k _ (fun y => bool_nat (remove_member t i y0 j y)
                                    + bool_nat (andb (fin_eqb j i) (fin_eqb y y0))) _
          @ sum_fin_plus k _ _ @ ap _ _).
  - intro y. unfold remove_member, fin_eqb.
    destruct (dec (j = i)) as [p | p], (dec (y = y0)) as [q | q]; cbn.
    + destruct p, q. rewrite h. reflexivity.
    + destruct (t j y); reflexivity.
    + destruct (t j y); reflexivity.
    + destruct (t j y); reflexivity.
  - destruct (fin_eqb j i); [exact (sum_fin_point y0) | exact (sum_fin_zero k)].
Qed.

Definition sdr_remove {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y0 : Fin k) (s : SDR (remove_member t i y0)) : SDR t
  := (s.1; (fun j => remove_member_sub t i y0 j _ (fst s.2 j), snd s.2)).

(** * 2. One of two members can be removed *)

(** A set of indices without [i] has the same neighbourhood once a
    member of [t i] is removed. *)
Lemma nbhd_remove_le {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y0 : Fin k) (A : Fin m -> Bool) (hA : A i = false)
  : subset_size (nbhd t A) <= subset_size (nbhd (remove_member t i y0) A).
Proof.
  apply subset_size_le. intros y h.
  destruct (fin_any_witness m _ h) as [j hj]. apply (fin_any_intro m _ j).
  destruct (dec (j = i)) as [p | d].
  - destruct p^. rewrite hA in hj. elim (false_ne_true hj).
  - rewrite (remove_member_other t i y0 j y d). exact hj.
Qed.

Lemma bool_nat_le_two (a b c d : Bool) (h1 : b = true -> (c = true) * (d = true))
  (h2 : a = true -> (c = true) + (d = true))
  : bool_nat a + bool_nat b <= bool_nat c + bool_nat d.
Proof.
  destruct a, b, c, d; cbn; try exact _;
    try (destruct (h1 idpath) as [x y]; cbn in x, y;
         first [elim (false_ne_true x) | elim (false_ne_true y)]);
    destruct (h2 idpath) as [x | x]; elim (false_ne_true x).
Qed.

(** If [t] satisfies Hall's condition and [t i] has distinct members
    [y1] and [y2], removing one of them keeps the condition. *)
Definition hall_remove_one {m k : nat} (t : Fin m -> Fin k -> Bool) (i : Fin m)
  (y1 y2 : Fin k) (d : y1 <> y2) (h : HallCondition t)
  : HallCondition (remove_member t i y1) + HallCondition (remove_member t i y2).
Proof.
  destruct (decide_hall (remove_member t i y1)) as [h1 | [A1 f1]]; [exact (inl h1) |].
  destruct (decide_hall (remove_member t i y2)) as [h2 | [A2 f2]]; [exact (inr h2) |].
  apply Empty_rec.
  assert (a1 : A1 i = true).
  { pose proof (nbhd_remove_le t i y1 A1) as r. destruct (A1 i); [reflexivity |].
    elim (lt_irrefl _ (leq_trans f1 (leq_trans (h A1) (r idpath)))). }
  assert (a2 : A2 i = true).
  { pose proof (nbhd_remove_le t i y2 A2) as r. destruct (A2 i); [reflexivity |].
    elim (lt_irrefl _ (leq_trans f2 (leq_trans (h A2) (r idpath)))). }
  pose (U := fun x => orb (A1 x) (A2 x)).
  pose (I := fun x => andb (andb (A1 x) (A2 x)) (negb (fin_eqb x i))).
  (* [|U| + |I| + 1 = |A1| + |A2|], counting [i] once in [U] and not in [I]. *)
  assert (cU : subset_size U + subset_size I + 1 = subset_size A1 + subset_size A2).
  { unfold subset_size.
    refine (ap011 nat_add (sum_fin_plus m _ _)^ (sum_fin_point i)^
            @ (sum_fin_plus m _ _)^ @ sum_fin_ext m _ _ _ @ sum_fin_plus m _ _).
    intro x. unfold U, I, fin_eqb.
    destruct (dec (x = i)) as [p | p].
    - destruct p^. rewrite a1, a2. reflexivity.
    - destruct (A1 x), (A2 x); reflexivity. }
  (* A neighbour of [I] is one of both smaller families, a neighbour of
     [U] one of either. *)
  assert (nb : subset_size (nbhd t U) + subset_size (nbhd t I)
               <= subset_size (nbhd (remove_member t i y1) A1)
                  + subset_size (nbhd (remove_member t i y2) A2)).
  { unfold subset_size.
    refine (transport (fun n => n <= _) (sum_fin_plus k _ _)
              (transport (fun n => _ <= n) (sum_fin_plus k _ _) (sum_fin_le_nat k _ _ _))).
    intro y. apply bool_nat_le_two.
    - intro q. destruct (fin_any_witness m _ q) as [x hx].
      destruct (andb_true_both _ _ hx) as [hI ht]. unfold I in hI.
      destruct (andb_true_both _ _ hI) as [h12 hn]. destruct (andb_true_both _ _ h12) as [h1' h2'].
      assert (dx : x <> i).
      { intro p. destruct p. rewrite fin_eqb_refl in hn. exact (false_ne_true hn). }
      split; apply (fin_any_intro m _ x).
      + rewrite (remove_member_other t i y1 x y dx), h1', ht. reflexivity.
      + rewrite (remove_member_other t i y2 x y dx), h2', ht. reflexivity.
    - intro q. destruct (fin_any_witness m _ q) as [x hx].
      destruct (andb_true_both _ _ hx) as [hU ht].
      destruct (dec (x = i)) as [p | dx].
      + destruct p. destruct (dec (y = y1)) as [q1 | n1].
        * right. apply (fin_any_intro m _ x). rewrite a2. unfold remove_member.
          rewrite ht, fin_eqb_refl. unfold fin_eqb.
          destruct (dec (y = y2)) as [q2 | _]; [elim (d (q1^ @ q2)) | reflexivity].
        * left. apply (fin_any_intro m _ x). rewrite a1. unfold remove_member.
          rewrite ht, fin_eqb_refl. unfold fin_eqb.
          destruct (dec (y = y1)) as [q1 | _]; [elim (n1 q1) | reflexivity].
      + unfold U in hU. destruct (dec (A1 x = true)) as [e1 | e1].
        * left. apply (fin_any_intro m _ x).
          rewrite e1, (remove_member_other t i y1 x y dx), ht. reflexivity.
        * revert e1 hU; destruct (A1 x); intros e1 hU; [elim (e1 idpath) |].
          right. apply (fin_any_intro m _ x). cbn in hU.
          rewrite hU, (remove_member_other t i y2 x y dx), ht. reflexivity. }
  set (a := subset_size (nbhd (remove_member t i y1) A1)) in *.
  set (b := subset_size (nbhd (remove_member t i y2) A2)) in *.
  pose proof (leq_trans (leq_trans (nat_add_r_monotone _ (h U))
                                   (nat_add_l_monotone _ (h I))) nb) as s1.
  pose proof (leq_trans (nat_add_r_monotone _ f1) (nat_add_l_monotone _ f2)) as s2.
  rewrite <- cU in s2.
  pose proof (leq_trans s2 (nat_add_r_monotone 1 s1)) as s3.
  rewrite nat_add_succ_r, (nat_add_comm _ 1) in s3.
  exact (lt_irrefl _ s3).
Defined. (* data: which member is removed *)
