(** The ceiling and the floor of a real number as natural numbers.

    [ceil_nat x] is the least [n] with [x ≤ n], and [floor_nat x] the
    least [n] with [x < n + 1]. Both are found by
    [Combinatorics/BoundedSearch]'s [minimal_n]: the order of [R] is
    decidable ([Rle_lt_dec]) and the Archimedean axiom gives a witness
    merely, which is enough since the least one is unique. For
    [x ≥ 0] the floor is the usual one; for [x ≤ 0] the ceiling is [0].

    Original.

    Contents:
    1. The ceiling
    2. The floor
    3. Within one of the identity

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import BoundedSearch.

Local Open Scope hierarchy_scope.

(** * 1. The ceiling *)

Lemma ceil_exists `{ua : Univalence} (x : R) : hexists (fun n : nat => x ≤ INR n).
Proof.
  refine (Trunc_functor (-1) _ (archimedes x)). intros [n h]. exact (n; Rlt_le_incl _ _ h).
Qed.

Definition ceil_dec `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) : Decidable (x ≤ INR n)
  := match Rle_lt_dec x (INR n) with
     | inl l => inl l
     | inr l => inr (Rlt_not_le _ _ l)
     end.

Definition ceil_nat `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : nat
  := (minimal_n (fun n => x ≤ INR n) (ceil_dec x) (ceil_exists x)).1.

Lemma ceil_nat_ge `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x ≤ INR (ceil_nat x).
Proof. exact (minimal_n (fun n => x ≤ INR n) (ceil_dec x) (ceil_exists x)).2. Qed.

Lemma ceil_nat_least `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) (h : x ≤ INR n) : (ceil_nat x <= n)%nat.
Proof.
  pose proof (minimal_n_is_minimal (fun n => x ≤ INR n) (ceil_dec x) (ceil_exists x)) as m.
  strip_truncations. exact (m n h).
Qed.

(** Past [-1], the ceiling is less than [x + 1]. *)
Lemma ceil_nat_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : - 1 < x) : INR (ceil_nat x) < x + 1.
Proof.
  destruct (Rle_lt_dec (x + 1) (INR (ceil_nat x))) as [l | l]; [| exact l].
  pose proof (ceil_nat_least x) as hl. revert l hl. generalize (ceil_nat x).
  intros [| n] l hl; cbn [INR] in l.
  - destruct (Rlt_not_le _ _ (ltac:(linarith) : 0 < x + 1) l).
  - assert (h : x ≤ INR n) by linarith. destruct (lt_irrefl n (hl n h)).
Qed.

(** On a natural number, the ceiling is that number. *)
Lemma ceil_nat_INR `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : ceil_nat (INR n) = n.
Proof.
  refine (leq_antisym (ceil_nat_least _ _ (Rle_refl _)) _).
  exact (INR_le_inv _ _ (ceil_nat_ge (INR n))).
Qed.

Example ceil_nat_three `{lem : ExcludedMiddle} `{ua : Univalence}
  : ceil_nat (INR 3%nat) = 3%nat := ceil_nat_INR 3.

(** * 2. The floor *)

Lemma floor_exists `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : hexists (fun n : nat => x < INR (S n)).
Proof.
  refine (Trunc_functor (-1) _ (archimedes x)). intros [n h].
  refine (n; Rlt_trans _ _ _ h _). cbn [INR]. linarith.
Qed.

Definition floor_dec `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) : Decidable (x < INR (S n))
  := match Rle_lt_dec (INR (S n)) x with
     | inl l => inr (fun l' => Rlt_not_le _ _ l' l)
     | inr l => inl l
     end.

Definition floor_nat `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : nat
  := (minimal_n (fun n => x < INR (S n)) (floor_dec x) (floor_exists x)).1.

Lemma floor_nat_lt `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x < INR (floor_nat x) + 1.
Proof.
  pose proof (minimal_n (fun n => x < INR (S n)) (floor_dec x) (floor_exists x)).2 as h.
  change (x < 1 + INR (floor_nat x)) in h. linarith.
Qed.

Lemma floor_nat_least `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) (h : x < INR n + 1) : (floor_nat x <= n)%nat.
Proof.
  pose proof (minimal_n_is_minimal (fun n => x < INR (S n)) (floor_dec x) (floor_exists x)) as m.
  strip_truncations. refine (m n _). cbn [INR]. linarith.
Qed.

(** For [x ≥ 0], the floor is at most [x]. *)
Lemma floor_nat_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : 0 ≤ x) : INR (floor_nat x) ≤ x.
Proof.
  destruct (Rle_lt_dec (INR (floor_nat x)) x) as [l | l]; [exact l |].
  pose proof (floor_nat_least x) as hl. revert l hl. generalize (floor_nat x).
  intros [| n] l hl; cbn [INR] in l.
  - destruct (Rlt_not_le _ _ l hx).
  - assert (h : x < INR n + 1) by linarith. destruct (lt_irrefl n (hl n h)).
Qed.

(** On a natural number, the floor is that number. *)
Lemma floor_nat_INR `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : floor_nat (INR n) = n.
Proof.
  refine (leq_antisym (floor_nat_least (INR n) n ltac:(linarith)) _).
  pose proof (floor_nat_lt (INR n)) as h.
  destruct (leq_dichotomy n (floor_nat (INR n))) as [l | l]; [exact l |].
  pose proof (INR_le _ _ l) as q. cbn [INR] in q. destruct (Rlt_not_le _ _ h ltac:(linarith)).
Qed.

Example floor_nat_three `{lem : ExcludedMiddle} `{ua : Univalence}
  : floor_nat (INR 3%nat) = 3%nat := floor_nat_INR 3.

(** * 3. Within one of the identity *)

Lemma ceil_nat_near `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 ≤ x)
  : prod (x - 1 < INR (ceil_nat x)) (INR (ceil_nat x) < x + 1).
Proof.
  pose proof (ceil_nat_ge x). pose proof (ceil_nat_lt x ltac:(linarith)). split; linarith.
Qed.

Lemma floor_nat_near `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 ≤ x)
  : prod (x - 1 < INR (floor_nat x)) (INR (floor_nat x) < x + 1).
Proof. pose proof (floor_nat_lt x). pose proof (floor_nat_le x hx). split; linarith. Qed.
