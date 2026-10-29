(** Doubling on the naturals: [nat_double n] is [n + n]
    ([nat_double_plus]), and [nat_pow 2 (n + 1)] is the double of
    [nat_pow 2 n] ([nat_pow_two_succ]). Doubling is injective
    ([nat_double_inj]), monotone ([nat_double_leq]) and reflects the
    order ([nat_double_lt_inv], [nat_double_lt_odd_inv]); every natural
    is even or odd ([nat_parity]). Numbers/BinNat's binary naturals
    unfold to [nat] through it, and Topology/Dyadic doubles the
    numerators of dyadic rationals with it.

    Original. [nat_double] is the doubling Coq-HoTT's
    Classes.implementations.binary_naturals calls [Double]; the laws
    were Topology/Dyadic's, Algebra/BinNatInitial's and
    Combinatorics/GraphDelete's.

    Contents:
    1. Doubling
    2. Doubling and the order

    Layer: Combinatorics.
    Dependencies: HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.

Local Open Scope nat_scope.

(** * 1. Doubling *)

Fixpoint nat_double (n : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => S (S (nat_double n'))
  end.

Example nat_double_three : nat_double 3 = 6 := idpath.

Lemma nat_double_plus (n : nat) : nat_double n = n + n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (ap (fun k => S (S k)) IH @ ap S (nat_add_succ_r n n)^).
Qed.

Lemma nat_pow_two_succ (n : nat) : nat_pow 2 (S n) = nat_double (nat_pow 2 n).
Proof.
  refine (_ @ (nat_double_plus _)^).
  exact (ap (nat_add (nat_pow 2 n)) (nat_add_zero_r _)).
Qed.

Lemma nat_double_inj (a b : nat) : nat_double a = nat_double b -> a = b.
Proof.
  revert b; induction a as [| a IH]; intros [| b] h.
  - reflexivity.
  - elim (neq_nat_zero_succ _ h).
  - elim (neq_nat_zero_succ _ h^).
  - exact (ap S (IH b (path_nat_succ _ _ (path_nat_succ _ _ h)))).
Qed.

Lemma nat_parity (j : nat) : {k : nat & j = nat_double k} + {k : nat & j = S (nat_double k)}.
Proof.
  induction j as [| j [[k p] | [k p]]].
  - exact (inl (0; idpath)).
  - exact (inr (k; ap S p)).
  - exact (inl (S k; ap S p)).
Qed.

(** * 2. Doubling and the order *)

Lemma nat_double_leq (a b : nat) (l : a <= b) : nat_double a <= nat_double b.
Proof.
  induction l as [| b l IH]; [exact (leq_refl _) | exact (leq_succ_r (leq_succ_r IH))].
Qed.

Lemma nat_double_lt_inv (a b : nat) (l : nat_double a < nat_double b) : a < b.
Proof.
  destruct (leq_dichotomy (S a) b) as [l' | g]; [exact l' |].
  elim (lt_irrefl _ (lt_leq_lt_trans (nat_double_leq _ _ (leq_pred' g)) l)).
Qed.

Lemma nat_double_lt_odd_inv (a b : nat) (l : nat_double a < S (nat_double b)) : a <= b.
Proof.
  destruct (leq_dichotomy a b) as [l' | g]; [exact l' |].
  pose proof (nat_double_leq _ _ g) as d. cbn in d.
  elim (lt_irrefl _ (leq_trans (leq_succ_l d) (leq_pred' l))).
Qed.
