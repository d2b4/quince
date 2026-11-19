(** Series of complex numbers. The partial sums [Csum f N] are
    [f 0 + ... + f N], [sum_range] at [C], and their real and imaginary
    parts are the partial sums of the parts. A series converges exactly
    when the series of its parts converge, its sum is unique, and a
    series whose moduli have a sum converges. Powers [npow z n] have
    modulus [pow (Cmod z) n]. No choice or excluded middle is used.

    Original. The shapes follow Series ([infinite_sum]) and
    AbsoluteSeries ([sum_cv_abs]); M. Beck, G. Marchesi, D. Pixton and
    L. Sabalka, A First Course in Complex Analysis, edition 1.6 (2025),
    Definition 7.2.1 (p. 103) and Theorem 7.2.16 (p. 106), for the
    statements.

    Contents:
    1. Partial sums and their parts
    2. Sums, through the parts
    3. Absolute convergence
    4. Powers

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Power DecField.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Series AbsoluteSeries
  Complex ComplexModulus ComplexCauchy.
Local Open Scope hierarchy_scope.

(** * 1. Partial sums and their parts *)

(** [f 0 + ... + f N], as [sum_f_R0] over [R]. *)
Definition Csum (f : nat -> C) (N : nat) : C := sum_range f (S N).

Lemma Re_sum_range (f : nat -> C) (n : nat)
  : Re (sum_range f n) = sum_range (fun i => Re (f i)) n.
Proof. exact (fold_range_hom _ _ _ _ Re idpath (fun _ _ => idpath) f n). Qed.

Lemma Im_sum_range (f : nat -> C) (n : nat)
  : Im (sum_range f n) = sum_range (fun i => Im (f i)) n.
Proof. exact (fold_range_hom _ _ _ _ Im idpath (fun _ _ => idpath) f n). Qed.

Example Csum_0 (f : nat -> C) : Csum f 0 = 0 + f 0%nat.
Proof. reflexivity. Qed.

(** * 2. Sums, through the parts *)

Definition C_infinite_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> C) (l : C) : Type := C_cv (Csum f) l.

Lemma C_infinite_sum_Re `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> C) (l : C) (h : C_infinite_sum f l)
  : infinite_sum (fun i => Re (f i)) (Re l).
Proof. exact (Un_cv_ext _ _ _ (fun n => Re_sum_range f (S n)) (C_cv_Re _ _ h)). Qed.

Lemma C_infinite_sum_Im `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> C) (l : C) (h : C_infinite_sum f l)
  : infinite_sum (fun i => Im (f i)) (Im l).
Proof. exact (Un_cv_ext _ _ _ (fun n => Im_sum_range f (S n)) (C_cv_Im _ _ h)). Qed.

Lemma C_infinite_sum_of_parts `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> C) (l : C)
  (hre : infinite_sum (fun i => Re (f i)) (Re l)) (him : infinite_sum (fun i => Im (f i)) (Im l))
  : C_infinite_sum f l.
Proof.
  apply C_cv_of_parts.
  - exact (Un_cv_ext _ _ _ (fun n => (Re_sum_range f (S n))^) hre).
  - exact (Un_cv_ext _ _ _ (fun n => (Im_sum_range f (S n))^) him).
Qed.

Lemma C_infinite_sum_unique `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> C) (l1 l2 : C)
  (h1 : C_infinite_sum f l1) (h2 : C_infinite_sum f l2) : l1 = l2.
Proof. exact (C_cv_unique _ _ _ h1 h2). Qed.

Example C_infinite_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : C_infinite_sum (fun _ => 0) 0.
Proof. apply C_infinite_sum_of_parts; exact infinite_sum_zero. Qed.

(** * 3. Absolute convergence *)

Theorem C_sum_cv_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> C) (s : R) (h : infinite_sum (fun i => Cmod (f i)) s)
  : {l : C & C_infinite_sum f l}.
Proof.
  destruct (sum_cv_compare (fun i => Re (f i)) _ (fun i => Rabs_Re_le (f i)) s h) as [a ha].
  destruct (sum_cv_compare (fun i => Im (f i)) _ (fun i => Rabs_Im_le (f i)) s h) as [b hb].
  exists (Build_C a b). exact (C_infinite_sum_of_parts f (Build_C a b) ha hb).
Qed.

(** The terms of a convergent series are bounded in modulus. *)
Lemma C_infinite_sum_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> C) (l : C) (h : C_infinite_sum f l)
  : merely {M : R & forall n, Cmod (f n) ≤ M}.
Proof.
  pose proof (Un_cv_bounded _ _ (infinite_sum_cv_0 _ _ (C_infinite_sum_Re f l h))) as a.
  pose proof (Un_cv_bounded _ _ (infinite_sum_cv_0 _ _ (C_infinite_sum_Im f l h))) as b.
  strip_truncations. destruct a as [M1 [_ h1]], b as [M2 [_ h2]].
  apply tr. exists (M1 + M2). intro n.
  pose proof (Cmod_le_parts (f n)) as k. pose proof (h1 n). pose proof (h2 n). linarith.
Qed.

(** * 4. Powers *)

Lemma Cmod_npow `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) (n : nat) : Cmod (npow z n) = pow (Cmod z) n.
Proof. exact (npow_map Cmod Cmod_mult Cmod_1 z n). Qed.

Lemma Cnpow_neq_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) (n : z <> 0) (k : nat) : npow z k <> 0.
Proof. exact (npow_nonzero z n k). Qed.
