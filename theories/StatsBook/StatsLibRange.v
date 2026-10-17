(** Sample statistics over ranges of reals: the mean and the sum of
    squared errors of the first n values of a sequence, the centred sum,
    the shift and mean decompositions of the sum of squared errors, and
    the laws of double range sums.

    Source: StatProofBook, definitions shared by the two-way ANOVA
    proofs in this directory (P372, P379); no single page.
    Layer: StatsBook.
    Dependencies: Hierarchy/RangeSum; Reals/Axioms, Ring, Order,
    Inequalities, Archimedean.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean.
Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** * 1. The mean and the sum of squared errors of a range *)

Definition range_mean (f : nat -> R) (n : nat) : R := sum_range f n / INR n.

Definition range_sse (c : R) (f : nat -> R) (n : nat) : R
  := sum_range (fun k => (f k - c) * (f k - c)) n.

Example range_mean_O (f : nat -> R) : range_mean f O = 0 / 0 := idpath.
Example range_sse_O (c : R) (f : nat -> R) : range_sse c f O = 0 := idpath.

Definition sum_range_S (f : nat -> R) (n : nat) : sum_range f (S n) = sum_range f n + f n
  := idpath.
Definition range_sse_S (c : R) (f : nat -> R) (n : nat)
  : range_sse c f (S n) = range_sse c f n + (f n - c) * (f n - c)
  := idpath.

Lemma INR_pos (n : nat) : (0 < n)%nat -> 0 < INR n.
Proof. exact (INR_lt O n). Qed.

(** * 2. Centred sums *)

Lemma sum_range_sub_const (f : nat -> R) (m : R) (n : nat)
  : sum_range (fun k => f k - m) n = sum_range f n - INR n * m.
Proof.
  refine (sum_range_minus f (fun _ => m) n @ ap (fun w => sum_range f n - w) _).
  exact (sum_range_const m n @ ap (fun w => w * m) (INR_of_nat n)^).
Qed.

Lemma range_centered_zero (f : nat -> R) (n : nat)
  : (0 < n)%nat -> sum_range (fun k => f k - range_mean f n) n = 0.
Proof.
  intro H. pose proof (INR_pos n H) as Hn.
  rewrite sum_range_sub_const. unfold range_mean. field_lra.
Qed.

(** * 3. Sums of squared errors *)

Lemma range_sse_shift (f : nat -> R) (n : nat) (c m : R)
  : range_sse c f n = range_sse m f n + INR n * (c - m) * (c - m)
                      - 2 * (c - m) * sum_range (fun k => f k - m) n.
Proof.
  induction n as [| n IH];
    [change (0 = 0 + 0 * (c - m) * (c - m) - 2 * (c - m) * 0); ring_paths |].
  rewrite !range_sse_S, sum_range_S, IH. change (INR (S n)) with (1 + INR n). ring_paths.
Qed.

Lemma range_sse_decomp_mean (f : nat -> R) (n : nat) (c : R)
  : (0 < n)%nat
    -> range_sse c f n
       = range_sse (range_mean f n) f n + INR n * (c - range_mean f n) * (c - range_mean f n).
Proof.
  intro H.
  rewrite (range_sse_shift f n c (range_mean f n)), range_centered_zero; [ring_paths | exact H].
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

Lemma sum_range2_swap (f : nat -> nat -> R) (a b : nat)
  : sum_range (fun i => sum_range (fun j => f i j) b) a
    = sum_range (fun j => sum_range (fun i => f i j) a) b.
Proof. exact (fold_range_swap f a b). Qed.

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
