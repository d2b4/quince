(** Sample statistics over ranges of reals: the mean and the sum of
    squared errors of the first n values of a sequence, the centred sum,
    the shift and mean decompositions of the sum of squared errors, each
    the list statistic of [StatsLibList] at the list of the first n
    values, and the laws of double range sums.

    Source: StatProofBook, definitions shared by the two-way ANOVA
    proofs in this directory (P372, P379); no single page.
    Layer: StatsBook.
    Dependencies: Hierarchy/RangeSum; Combinatorics/ListSum;
    StatsBook/StatsLibList; Reals/Axioms, Ring, Order,
    Inequalities, Archimedean.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing RangeSum.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean.
From Quince.StatsBook Require Import StatsLibList.
Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** * 1. The mean and the sum of squared errors of a range *)

(** The first [n] values of [f], as a list; the statistics of a range
    are those of this list. *)
Definition range_list (f : nat -> R) (n : nat) : list R := list_map f (seq n).

Definition range_mean (f : nat -> R) (n : nat) : R := mean (range_list f n).

Definition range_sse (c : R) (f : nat -> R) (n : nat) : R := sse c (range_list f n).

Example range_list_2 (f : nat -> R) : range_list f 2 = (f O :: f 1%nat :: nil)%list
  := idpath.
Example range_mean_O (f : nat -> R) : range_mean f O = 0 / 0 := idpath.
Example range_sse_O (c : R) (f : nat -> R) : range_sse c f O = 0 := idpath.

Definition length_range_list (f : nat -> R) (n : nat) : length (range_list f n) = n
  := length_list_map f (seq n) @ length_seq n.

Lemma sum_range_list (f : nat -> R) (n : nat) : sum_range f n = list_sum (range_list f n).
Proof. exact (fold_range_list f n). Qed.

(** A sum over the range of a function of the values is a sum over the
    range list. *)
Lemma sum_range_list_map (g : R -> R) (f : nat -> R) (n : nat)
  : sum_range (fun k => g (f k)) n = list_sum (list_map g (range_list f n)).
Proof. exact (sum_range_list _ n @ ap list_sum (list_map_compose f g (seq n))). Qed.

Lemma range_mean_sum (f : nat -> R) (n : nat) : range_mean f n = sum_range f n / INR n.
Proof.
  exact (ap011 (fun s k => s / INR k) (sum_range_list f n)^ (length_range_list f n)).
Qed.

Lemma range_sse_sum (c : R) (f : nat -> R) (n : nat)
  : range_sse c f n = sum_range (fun k => (f k - c) * (f k - c)) n.
Proof. exact (sum_range_list_map (fun x => (x - c) * (x - c)) f n)^. Qed.

Lemma INR_pos (n : nat) : (0 < n)%nat -> 0 < INR n.
Proof. exact (INR_lt O n). Qed.

(** * 2. Centred sums *)

Lemma sum_range_sub_const (f : nat -> R) (m : R) (n : nat)
  : sum_range (fun k => f k - m) n = sum_range f n - INR n * m.
Proof.
  refine (sum_range_list_map (fun x => x - m) f n @ list_sum_map_sub_const _ m @ _).
  exact (ap011 (fun s k => s - INR k * m) (sum_range_list f n)^ (length_range_list f n)).
Qed.

Lemma range_centered_zero (f : nat -> R) (n : nat)
  : (0 < n)%nat -> sum_range (fun k => f k - range_mean f n) n = 0.
Proof.
  intro H. refine (sum_range_list_map (fun x => x - range_mean f n) f n @ _).
  exact (list_sum_centered_zero _ ((length_range_list f n)^ # H)).
Qed.

(** * 3. Sums of squared errors *)

Lemma range_sse_shift (f : nat -> R) (n : nat) (c m : R)
  : range_sse c f n = range_sse m f n + INR n * (c - m) * (c - m)
                      - 2 * (c - m) * sum_range (fun k => f k - m) n.
Proof.
  refine (sse_shift (range_list f n) c m @ _).
  exact (ap011 (fun k s => range_sse m f n + INR k * (c - m) * (c - m) - 2 * (c - m) * s)
           (length_range_list f n) (sum_range_list_map (fun x => x - m) f n)^).
Qed.

Lemma range_sse_decomp_mean (f : nat -> R) (n : nat) (c : R)
  : (0 < n)%nat
    -> range_sse c f n
       = range_sse (range_mean f n) f n + INR n * (c - range_mean f n) * (c - range_mean f n).
Proof.
  intro H. refine (sse_decomp_mean (range_list f n) c ((length_range_list f n)^ # H) @ _).
  exact (ap (fun k => _ + INR k * _ * _) (length_range_list f n)).
Qed.

(** * 4. Double range sums *)

Lemma sum_range2_ext (f g : nat -> nat -> R) (a b : nat)
  (h : forall i j, (i < a)%nat -> (j < b)%nat -> f i j = g i j)
  : sum_range (fun i => sum_range (fun j => f i j) b) a
    = sum_range (fun i => sum_range (fun j => g i j) b) a.
Proof.
  exact (fold_range_ext _ _ _ _ a
           (fun i p => fold_range_ext _ _ _ _ b (fun j q => h i j p q))).
Qed.

Lemma sum_range2_plus (f g : nat -> nat -> R) (a b : nat)
  : sum_range (fun i => sum_range (fun j => f i j + g i j) b) a
    = sum_range (fun i => sum_range (fun j => f i j) b) a
      + sum_range (fun i => sum_range (fun j => g i j) b) a.
Proof.
  refine (_ @ fold_range_op _ _ a). apply fold_range_ext. intros i _.
  exact (fold_range_op _ _ b).
Qed.

Lemma sum_range2_mult_l (c : R) (f : nat -> nat -> R) (a b : nat)
  : sum_range (fun i => sum_range (fun j => c * f i j) b) a
    = c * sum_range (fun i => sum_range (fun j => f i j) b) a.
Proof.
  refine (_ @ (sum_range_mult_l c _ a)^). apply fold_range_ext. intros i _.
  exact (sum_range_mult_l c _ b)^.
Qed.

(** The inner sum of a function of the outer index alone. *)
Lemma sum_range2_const_inner (p : nat -> R) (a b : nat)
  : sum_range (fun i => sum_range (fun _ => p i) b) a = INR b * sum_range p a.
Proof.
  refine (_ @ (sum_range_mult_l (INR b) p a)^). apply fold_range_ext. intros i _.
  exact (sum_range_const (p i) b @ ap (fun w => w * p i) (INR_of_nat b)^).
Qed.

(** A product of functions of the two indices factors. *)
Lemma sum_range2_factor (p q : nat -> R) (a b : nat)
  : sum_range (fun i => sum_range (fun j => p i * q j) b) a
    = sum_range p a * sum_range q b.
Proof.
  refine (_ @ (sum_range_mult_r (sum_range q b) p a)^). apply fold_range_ext. intros i _.
  exact (sum_range_mult_l (p i) q b)^.
Qed.
