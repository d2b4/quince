(** Binary natural numbers: [binnat], whose constructors are zero,
    [n ↦ 2n + 1] and [n ↦ 2n + 2], so that every number has exactly one
    representation; its equivalence with [nat]; addition and
    multiplication computed digit by digit; and decidable paths by
    comparing digits. The semiring laws are Numbers/BinNatSemiRing.

    Re-proved from Coq-HoTT Classes.implementations.binary_naturals
    (sections basics, binary_equiv, semiring_struct and decidable; the
    type is due to Martín Escardó and Cory Knapp) onto the Quince tower.
    Differences: the names are Quince's ([binnat_of_nat] for [binary],
    [nat_of_binnat] for [unary], [binnat_succ] for [Succ],
    [binnat_double] for [double], [nat_double] for [Double]);
    [nat_of_binnat] is the function itself, not the inverse of the
    equivalence; decidable paths are proved before the semiring laws,
    so that set-ness comes from them.

    Contents:
    1. The type, successor and doubling
    2. The equivalence with [nat]
    3. Addition and multiplication
    4. Decidable paths

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.binary_naturals
    (basics, binary_equiv, semiring_struct, decidable); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 749 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import NatDouble.
From Quince.Numbers Require Import Nat.
Local Open Scope hierarchy_scope.

(** * 1. The type, successor and doubling *)

Inductive binnat : Type0 :=
  | bzero : binnat
  | double1 : binnat -> binnat
  | double2 : binnat -> binnat.

Fixpoint binnat_succ (n : binnat) : binnat :=
  match n with
  | bzero => double1 bzero
  | double1 n' => double2 n'
  | double2 n' => double1 (binnat_succ n')
  end.

Fixpoint binnat_double (n : binnat) : binnat :=
  match n with
  | bzero => bzero
  | double1 n' => double2 (binnat_double n')
  | double2 n' => double2 (binnat_succ (binnat_double n'))
  end.

Fixpoint binnat_of_nat (n : nat) : binnat :=
  match n with
  | O => bzero
  | S n' => binnat_succ (binnat_of_nat n')
  end.

Fixpoint nat_of_binnat (n : binnat) : nat :=
  match n with
  | bzero => O
  | double1 n' => S (nat_double (nat_of_binnat n'))
  | double2 n' => S (S (nat_double (nat_of_binnat n')))
  end.

Example binnat_of_nat_ten
  : binnat_of_nat 10 = double2 (double2 (double1 bzero)) := idpath.
Example binnat_double_two
  : binnat_double (double2 bzero) = double2 (double1 bzero) := idpath.

(** * 2. The equivalence with [nat] *)

Lemma nat_of_binnat_succ (n : binnat)
  : nat_of_binnat (binnat_succ n) = S (nat_of_binnat n).
Proof.
  induction n as [| n IH | n IH].
  - reflexivity.
  - reflexivity.
  - cbn. rewrite IH. reflexivity.
Qed.

Lemma nat_of_binnat_of_nat (n : nat) : nat_of_binnat (binnat_of_nat n) = n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - cbn. rewrite nat_of_binnat_succ. exact (ap S IH).
Qed.

Lemma binnat_of_nat_double1 (n : nat)
  : binnat_of_nat (S (nat_double n)) = double1 (binnat_of_nat n).
Proof.
  induction n as [| n IH].
  - reflexivity.
  - change (binnat_succ (binnat_succ (binnat_of_nat (S (nat_double n))))
      = double1 (binnat_succ (binnat_of_nat n))).
    rewrite IH. reflexivity.
Qed.

Lemma binnat_of_nat_double2 (n : nat)
  : binnat_of_nat (S (S (nat_double n))) = double2 (binnat_of_nat n).
Proof.
  exact (ap binnat_succ (binnat_of_nat_double1 n)).
Qed.

Lemma binnat_of_nat_of_binnat (n : binnat) : binnat_of_nat (nat_of_binnat n) = n.
Proof.
  induction n as [| n IH | n IH].
  - reflexivity.
  - exact (binnat_of_nat_double1 _ @ ap double1 IH).
  - exact (binnat_of_nat_double2 _ @ ap double2 IH).
Qed.

Global Instance isequiv_binnat_of_nat : IsEquiv binnat_of_nat
  := isequiv_adjointify binnat_of_nat nat_of_binnat
       binnat_of_nat_of_binnat nat_of_binnat_of_nat.

Global Instance isequiv_nat_of_binnat : IsEquiv nat_of_binnat
  := isequiv_adjointify nat_of_binnat binnat_of_nat
       nat_of_binnat_of_nat binnat_of_nat_of_binnat.

Definition equiv_binnat_nat : nat <~> binnat
  := Build_Equiv _ _ binnat_of_nat _.

Example nat_of_binnat_ten : nat_of_binnat (binnat_of_nat 10) = 10 := idpath.

(** * 3. Addition and multiplication *)

Global Instance zero_binnat : Zero binnat := bzero.
Global Instance one_binnat : One binnat := double1 bzero.

(** Two digits at a time: [(2m + 1) + (2n + 1) = 2(m + n) + 2],
    [(2m + 1) + (2n + 2) = 2(m + n + 1) + 1], and so on. *)
Fixpoint binnat_plus (m n : binnat) : binnat :=
  match m, n with
  | bzero, n' => n'
  | double1 m', bzero => double1 m'
  | double1 m', double1 n' => double2 (binnat_plus m' n')
  | double1 m', double2 n' => double1 (binnat_succ (binnat_plus m' n'))
  | double2 m', bzero => double2 m'
  | double2 m', double1 n' => double1 (binnat_succ (binnat_plus m' n'))
  | double2 m', double2 n' => double2 (binnat_succ (binnat_plus m' n'))
  end.

Global Instance plus_binnat : Plus binnat := binnat_plus.

(** [(2m + 1) n = mn + mn + n] and [(2m + 2) n = mn + mn + n + n]. *)
Fixpoint binnat_mult (m n : binnat) : binnat :=
  match m with
  | bzero => bzero
  | double1 m' => binnat_mult m' n + binnat_mult m' n + n
  | double2 m' => binnat_mult m' n + binnat_mult m' n + n + n
  end.

Global Instance mult_binnat : Mult binnat := binnat_mult.

Example binnat_plus_example
  : binnat_of_nat 25 + binnat_of_nat 17 = binnat_of_nat 42 := idpath.
Example binnat_mult_example
  : binnat_of_nat 12 * binnat_of_nat 11 = binnat_of_nat 132 := idpath.

(** * 4. Decidable paths *)

Definition binnat_undouble (m : binnat) : binnat :=
  match m with
  | bzero => bzero
  | double1 k => k
  | double2 k => k
  end.

(** The digit a number starts with, as a type that is inhabited only
    at the constructor named. *)
Definition binnat_is_double1 (m : binnat) : Type0 :=
  match m with double1 _ => Unit | _ => Empty end.

Definition binnat_is_double2 (m : binnat) : Type0 :=
  match m with double2 _ => Unit | _ => Empty end.

Global Instance decidablepaths_binnat : DecidablePaths binnat.
Proof.
  intro m. induction m as [| m IH | m IH]; intros [| n | n].
  - exact (inl idpath).
  - right; intro p; exact (transport binnat_is_double1 p^ tt).
  - right; intro p; exact (transport binnat_is_double2 p^ tt).
  - right; intro p; exact (transport binnat_is_double1 p tt).
  - destruct (IH n) as [e | ne].
    + exact (inl (ap double1 e)).
    + right; intro p; exact (ne (ap binnat_undouble p)).
  - right; intro p; exact (transport binnat_is_double2 p^ tt).
  - right; intro p; exact (transport binnat_is_double2 p tt).
  - right; intro p; exact (transport binnat_is_double2 p tt).
  - destruct (IH n) as [e | ne].
    + exact (inl (ap double2 e)).
    + right; intro p; exact (ne (ap binnat_undouble p)).
Defined. (* computes: the decision by digits *)

Example binnat_dec_example
  : match dec_paths (binnat_of_nat 6) (binnat_of_nat 6) with
    | inl _ => true | inr _ => false end = true := idpath.
