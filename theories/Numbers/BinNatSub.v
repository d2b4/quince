(** Truncated subtraction on the binary naturals: [binnat_sub m n],
    computed digit by digit, is [m - n] when [n ≤ m] and zero
    otherwise; it agrees with [nat]'s [nat_sub] across the equivalence.

    Re-proved from Coq-HoTT Classes.implementations.binary_naturals
    (section minus) onto the Quince tower. Differences: subtraction is
    the function [binnat_sub] with its two laws [binnat_sub_plus] and
    [binnat_sub_le], where upstream gives the [CutMinus] class and
    [CutMinusSpec]; upstream's predecessor lemmas ([pred_succ], [pred_double1],
    [pred_double2]), [binnat_minus_succ], [pred_succ_minus] and
    [double_cases] are not ported: [pred_double2] serves only
    [binnat_minus_succ], and upstream uses none of the others.

    Contents:
    1. The function [binnat_sub]
    2. Agreement with [nat]'s, and the two laws

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.binary_naturals
    (minus); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 749 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Numbers Require Import BinNat BinNatSemiRing BinNatOrder.
Local Open Scope hierarchy_scope.

(** * 1. The function *)

Definition binnat_pred (m : binnat) : binnat :=
  match m with
  | bzero => bzero
  | double1 m' => binnat_double m'
  | double2 m' => double1 m'
  end.

(** Digit by digit: [(2m + 1) - (2n + 1) = 2(m - n)],
    [(2m + 1) - (2n + 2) = 2(m - n) - 1], and so on, truncated at zero. *)
Fixpoint binnat_sub (m n : binnat) : binnat :=
  match m, n with
  | bzero, _ => bzero
  | m', bzero => m'
  | double1 m', double1 n' => binnat_double (binnat_sub m' n')
  | double1 m', double2 n' => binnat_pred (binnat_double (binnat_sub m' n'))
  | double2 m', double1 n' => binnat_pred (binnat_double (binnat_sub (binnat_succ m') n'))
  | double2 m', double2 n' => binnat_double (binnat_sub m' n')
  end.

Example binnat_sub_example
  : binnat_sub (binnat_of_nat 42) (binnat_of_nat 17) = binnat_of_nat 25 := idpath.
Example binnat_sub_truncated
  : binnat_sub (binnat_of_nat 17) (binnat_of_nat 42) = 0 := idpath.

(** * 2. Agreement with [nat]'s, and the two laws *)

Lemma binnat_succ_double (m : binnat) : binnat_succ (binnat_double m) = double1 m.
Proof.
  induction m as [| m IH | m IH].
  - reflexivity.
  - cbn. rewrite IH. reflexivity.
  - cbn. rewrite IH. reflexivity.
Qed.

Lemma binnat_double_succ (m : binnat) : binnat_double (binnat_succ m) = double2 m.
Proof.
  induction m as [| m IH | m IH].
  - reflexivity.
  - cbn. rewrite binnat_succ_double. reflexivity.
  - cbn. rewrite IH. reflexivity.
Qed.

Lemma binnat_sub_zero_l (m : binnat) : binnat_sub bzero m = bzero.
Proof. destruct m; reflexivity. Qed.

Lemma binnat_sub_zero_r (m : binnat) : binnat_sub m bzero = m.
Proof. destruct m; reflexivity. Qed.

Lemma binnat_sub_succ (m n : binnat)
  : binnat_sub (binnat_succ m) (binnat_succ n) = binnat_sub m n.
Proof.
  revert n. induction m as [| m IH | m IH]; intros [| n | n]; try reflexivity.
  - cbn. rewrite binnat_sub_zero_l. reflexivity.
  - cbn. rewrite binnat_sub_zero_l. reflexivity.
  - change (binnat_pred (binnat_double (binnat_sub (binnat_succ m) bzero)) = double1 m).
    rewrite binnat_sub_zero_r, binnat_double_succ. reflexivity.
  - cbn. rewrite IH. reflexivity.
  - change (binnat_double (binnat_sub (binnat_succ m) bzero) = double2 m).
    rewrite binnat_sub_zero_r, binnat_double_succ. reflexivity.
  - cbn. rewrite IH. reflexivity.
Qed.

Lemma binnat_of_nat_sub (x y : nat)
  : binnat_sub (binnat_of_nat x) (binnat_of_nat y) = binnat_of_nat (nat_sub x y).
Proof.
  revert y. induction x as [| x IH]; intros [| y].
  - reflexivity.
  - exact (binnat_sub_zero_l _).
  - exact (binnat_sub_zero_r _).
  - cbn. rewrite binnat_sub_succ. exact (IH y).
Qed.

Lemma nat_of_binnat_sub (m n : binnat)
  : nat_of_binnat (binnat_sub m n) = nat_sub (nat_of_binnat m) (nat_of_binnat n).
Proof.
  apply (equiv_inj binnat_of_nat).
  rewrite <- binnat_of_nat_sub, !binnat_of_nat_of_binnat. reflexivity.
Qed.

Lemma binnat_sub_plus {m n : binnat} (p : n ≤ m) : binnat_sub m n + n = m.
Proof.
  apply (equiv_inj nat_of_binnat).
  rewrite nat_of_binnat_plus, nat_of_binnat_sub.
  exact (nat_add_sub_l_cancel p).
Qed.

Lemma binnat_sub_le {m n : binnat} (p : m ≤ n) : binnat_sub m n = 0.
Proof.
  apply (equiv_inj nat_of_binnat).
  rewrite nat_of_binnat_sub.
  exact (equiv_nat_sub_leq p).
Qed.
