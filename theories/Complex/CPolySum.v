(** A complex polynomial as a [sum_range] of its terms ([eval_sum]), its value at
    zero ([eval_at_zero]), and the triangle inequality on such a sum, also with one
    term left out ([Cmod_sum_skip]).

    Original.

    Contents:
    1. A polynomial as a sum of terms
    2. The triangle inequality on sums

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Ring RangeSum Power
  CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import RingHom Polynomial PolyList PolyEval
  PolyDegree.
From Quince.Analysis Require Import Complex ComplexModulus.
Local Open Scope hierarchy_scope.

(** * 1. A polynomial as a sum of terms *)

Lemma C_sum_range_mult_l `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (g : nat -> C) (n : nat)
  : sum_range (fun i => c * g i) n = c * sum_range g n.
Proof.
  induction n as [| n IH].
  - change ((0 : C) = c * 0). cring_paths.
  - change (sum_range (fun i => c * g i) n + c * g n = c * (sum_range g n + g n)).
    rewrite IH. cring_paths.
Qed.

Lemma C_sum_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> C) (n : nat)
  : sum_range f (S n) = f 0%nat + sum_range (fun i => f (S i)) n.
Proof.
  induction n as [| n IH].
  - change (0 + f 0%nat = f 0%nat + 0). cring_paths.
  - change (sum_range f (S n) + f (S n)
            = f 0%nat + (sum_range (fun i => f (S i)) n + f (S n))).
    rewrite IH. cring_paths.
Qed.

Lemma leval_sum_nil `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) (n : nat)
  : sum_range (fun i => coeff (nil (A := C)) i * npow z i) n = 0.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - change (sum_range (fun i => coeff (nil (A := C)) i * npow z i) n
            + coeff (nil (A := C)) n * npow z n = 0).
    rewrite IH. destruct n; cbn; cring_paths.
Qed.

Lemma leval_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) (n : nat) : forall (p : list C) (hp : forall k, coeff p (n + k)%nat = 0),
  leval idmap z p = sum_range (fun i => coeff p i * npow z i) n.
Proof.
  induction n as [| n IH]; intros p hp.
  - exact (leval_vanish _ _ p hp).
  - destruct p as [| a q].
    { exact (leval_sum_nil z (S n))^. }
    pose proof (IH q (fun k => hp k)) as E.
    change (a + z * leval idmap z q
            = sum_range (fun i => coeff (a :: q) i * npow z i) (S n)).
    rewrite C_sum_shift, E, <- C_sum_range_mult_l.
    assert (e0 : coeff (a :: q) 0 * npow z 0 = a).
    { change (a * 1 = a). cring_paths. }
    rewrite e0.
    apply ap.
    refine (fold_range_ext _ _ _ _ _ (fun i _ => _)).
    change (z * (coeff q i * npow z i) = coeff q i * (z * npow z i)).
    cring_paths.
Qed.

Lemma eval_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (P : poly (R := C)) (n : nat) (hP : deg_lt P n) (z : C)
  : eval P z = sum_range (fun i => pcoeff P i * npow z i) n.
Proof.
  revert P hP. srapply Quotient_ind_hprop. intros p hp.
  exact (leval_sum z n p hp).
Qed.

Lemma eval_at_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (P : poly (R := C)) : eval P 0 = pcoeff P 0.
Proof.
  revert P. srapply Quotient_ind_hprop. intros [| a q].
  - reflexivity.
  - change (a + 0 * leval idmap 0 q = a). cring_paths.
Qed.

(** * 2. The triangle inequality on sums *)

Lemma Cmod_sum_range `{lem : ExcludedMiddle} `{ua : Univalence} (g : nat -> C) (n : nat)
  : Cmod (sum_range g n) ≤ sum_range (fun i => Cmod (g i)) n.
Proof.
  induction n as [| n IH].
  - change (Cmod 0 ≤ 0). rewrite Cmod_0. exact (Rle_refl _).
  - change (Cmod (sum_range g n + g n) ≤ sum_range (fun i => Cmod (g i)) n + Cmod (g n)).
    pose proof (Cmod_triangle (sum_range g n) (g n)). linarith.
Qed.

(** The same, leaving one term out of both sides. *)
Lemma Cmod_sum_skip `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : nat -> C) (k n : nat) (l : (k < n)%nat)
  : Cmod (sum_range g n - g k) ≤ sum_range (fun i => Cmod (g i)) n - Cmod (g k).
Proof.
  induction n as [| n IH].
  - destruct (not_lt_zero_r _ l).
  - rewrite !sum_range_succ.
    destruct (leq_succ_dichotomy l) as [e | l'].
    + pose proof (Cmod_sum_range g n) as K.
      assert (kn : k = n) by exact (ap Nat.Core.nat_pred e).
      rewrite kn.
      assert (Z : sum_range g n + g n - g n = sum_range g n) by cring_paths.
      rewrite Z. linarith.
    + pose proof (IH l') as K.
      assert (Z : sum_range g n + g n - g k = (sum_range g n - g k) + g n) by cring_paths.
      rewrite Z.
      pose proof (Cmod_triangle (sum_range g n - g k) (g n)). linarith.
Qed.
