(** Hall's marriage theorem for a finite family of finite sets: the
    family [t : Fin m -> Fin k -> Bool] has a system of distinct
    representatives exactly when every set [A] of indices has a
    neighbourhood at least as large as [A]. Stated by cardinalities,
    the condition compares the kernel's [fcard] of the indices in [A]
    with that of the members of its neighbourhood.

    The proof is by induction on the total size of the sets. When
    every set has at most one member, Hall's condition for one index
    makes it exactly one, and for two indices makes the members
    distinct. Otherwise some set has two members, and one of them can
    be removed keeping Hall's condition ([HallRemove]).

    Original; the statement is Mathlib's
    [Finset.all_card_le_biUnion_card_iff_existsInjective'] in
    [Combinatorics.Hall.Finite], at the commit recorded in
    docs/sources/ledger/Mathlib.md, whose proof splits on a tight set
    of indices instead.

    Contents:
    1. Families of sets with at most one member
    2. Hall's theorem

    Layer: Combinatorics.
    Dependencies: HallRemove, HallCondition, FinSubsets, FinSubsetsCard,
    GraphWalks,
    GraphDelete, SimpleGraph, FinSearch, ListSum, FiniteSum, Hierarchy
    Operations, Notations, Monoid; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSearch
  SimpleGraph GraphDelete GraphWalks FinSubsets FinSubsetsCard HallCondition
  HallRemove.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_hall : Plus nat := nat_add.
#[local] Instance zero_nat_hall : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_hall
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

(** * 1. Families of sets with at most one member *)

Lemma nbhd_singleton_sub {m k : nat} (t : Fin m -> Fin k -> Bool) (j : Fin m)
  (y : Fin k) (h : nbhd t (fun x => fin_eqb x j) y = true) : t j y = true.
Proof.
  destruct (fin_any_witness m _ h) as [x hx]. destruct (andb_true_both _ _ hx) as [e ht].
  unfold fin_eqb in e.
  destruct (dec (x = j)) as [p | _]; [destruct p; exact ht | elim (false_ne_true e)].
Qed.

(** When every set has at most one member, each has exactly one, and
    they differ. *)
Definition sdr_small {m k : nat} (t : Fin m -> Fin k -> Bool) (h : HallCondition t)
  (z : forall j, ~ (2 <= subset_size (t j))) : SDR t.
Proof.
  assert (one : forall j, subset_size (t j) <= 1)
    by (intro j; exact (fst geq_iff_not_lt (z j))).
  assert (nz : forall j, subset_size (t j) <> 0).
  { intros j e.
    pose proof (leq_trans (h (fun x => fin_eqb x j))
                  (subset_size_le _ _ (nbhd_singleton_sub t j))) as l.
    rewrite e in l.
    exact (not_lt_zero_r _ (transport (fun n => n <= 0) (sum_fin_point j) l)). }
  pose (f j := (member_of_size (t j) (nz j)).1).
  exists f. split; [intro j; exact (member_of_size (t j) (nz j)).2 |].
  intros i j p. destruct (dec (i = j)) as [q | dij]; [exact q |]. apply Empty_rec.
  pose (A := fun x => orb (fin_eqb x i) (fin_eqb x j)).
  assert (two : 2 <= subset_size A).
  { refine (two_le_subset_size A (a := i) (b := j) _ _ dij); unfold A;
      rewrite fin_eqb_refl; [reflexivity | destruct (fin_eqb j i); reflexivity]. }
  assert (le1 : subset_size (nbhd t A) <= 1).
  { refine (transport (fun n => _ <= n) (sum_fin_point (f i))
              (subset_size_le _ (fun y => fin_eqb y (f i)) _)).
    intros y q. destruct (fin_any_witness m _ q) as [x hx].
    destruct (andb_true_both _ _ hx) as [hA ht].
    assert (r : y = f i).
    { unfold A, fin_eqb in hA. destruct (dec (x = i)) as [e | _].
      - destruct e.
        exact (subset_size_le_one (t x) (one x) ht (member_of_size (t x) (nz x)).2).
      - destruct (dec (x = j)) as [e | _]; [| elim (false_ne_true hA)].
        destruct e.
        exact (subset_size_le_one (t x) (one x) ht (member_of_size (t x) (nz x)).2 @ p^). }
    rewrite r. exact (fin_eqb_refl _). }
  exact (lt_irrefl _ (leq_trans two (leq_trans (h A) le1))).
Defined. (* data: the representatives *)

(** * 2. Hall's theorem *)

Definition hall_total (K : nat)
  : forall {m k : nat} (t : Fin m -> Fin k -> Bool), total_size t <= K
    -> HallCondition t -> SDR t.
Proof.
  induction K as [| K IH]; intros m k t hK h;
    (destruct (search_fin (fun j => 2 <= subset_size (t j)) (fun j => _))
      as [[j hj] | z]; [| exact (sdr_small t h z)]);
    destruct (two_members (t j) hj) as [y1 [y2 [[e1 e2] d]]].
  - elim (not_lt_zero_r _ (transport (fun n => n <= 0) (total_size_remove t j y1 e1) hK)).
  - destruct (hall_remove_one t j y1 y2 d h) as [h1 | h2].
    + apply (sdr_remove t j y1). refine (IH _ _ _ _ h1).
      exact (leq_pred' (transport (fun n => n <= S K) (total_size_remove t j y1 e1) hK)).
    + apply (sdr_remove t j y2). refine (IH _ _ _ _ h2).
      exact (leq_pred' (transport (fun n => n <= S K) (total_size_remove t j y2 e2) hK)).
Defined. (* data: the representatives *)

(** Hall's marriage theorem. *)
Definition hall {m k : nat} (t : Fin m -> Fin k -> Bool) (h : HallCondition t)
  : SDR t
  := hall_total _ t (leq_refl _) h.

Definition hall_iff {m k : nat} (t : Fin m -> Fin k -> Bool)
  : HallCondition t <-> SDR t
  := (hall t, hall_of_sdr t).

(** The sets [{0, 1}] and [{0}]: [0] is removed from the first, which
    then takes [1]. *)
Example hall_ex_sdr
  : match decide_hall hall_ex with
    | inl h => (fin_to_nat ((hall hall_ex h).1 fin_zero),
                fin_to_nat ((hall hall_ex h).1 fin_last))
    | inr _ => (0, 0)
    end = (1, 0).
Proof. vm_compute. reflexivity. Qed.

(** Hall's condition stated by the kernel's cardinalities: the indices
    in [A] are no more than the members of their neighbourhood. *)
Definition HallConditionCard {m k : nat} (t : Fin m -> Fin k -> Bool) : Type
  := forall A : Fin m -> Bool,
       fcard {i : Fin m & A i = true} <= fcard {y : Fin k & nbhd t A y = true}.

Definition hallcondition_card_iff {m k : nat} (t : Fin m -> Fin k -> Bool)
  : HallConditionCard t <-> HallCondition t.
Proof.
  split; intros h A.
  - exact (transport011 leq (subset_size_fcard A)^ (subset_size_fcard (nbhd t A))^ (h A)).
  - exact (transport011 leq (subset_size_fcard A) (subset_size_fcard (nbhd t A)) (h A)).
Defined. (* data: the two directions, used by hall_card *)

Definition hall_card {m k : nat} (t : Fin m -> Fin k -> Bool)
  : HallConditionCard t <-> SDR t
  := (fun h => hall t (fst (hallcondition_card_iff t) h),
      fun s => snd (hallcondition_card_iff t) (hall_of_sdr t s)).

(** The index [1] of [hall_ex], whose set is [{0}]: one index, one
    member of its neighbourhood, counted as finite types. *)
Example hall_card_ex
  : (fcard {i : Fin 2 & fin_eqb i fin_last = true},
     fcard {y : Fin 2 & nbhd hall_ex (fun i => fin_eqb i fin_last) y = true})
    = (1, 1)
  := idpath.
