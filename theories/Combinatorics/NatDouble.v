(** Doubling on the naturals: [nat_double n] is [n + n]
    ([nat_double_plus]), and [nat_pow 2 (n + 1)] is the double of
    [nat_pow 2 n] ([nat_pow_two_succ]). A sum of doubles, or of
    doubles plus one, is the double of the sum, plus one if exactly
    one summand is odd ([nat_double_add_ee], [nat_double_add_eo],
    [nat_double_add_oe], [nat_double_add_oo]). Doubling is injective
    ([nat_double_inj]), monotone ([nat_double_leq]), bounds its
    argument ([nat_le_double], strictly above 0 by [nat_half_lt]) and
    reflects the order ([nat_double_lt_inv], [nat_double_lt_odd_inv],
    [nat_double_lt_odd], [nat_half_le]). [nat_split]
    sends [2k] to [inl k] and [2k + 1] to [inr k] ([nat_split_double]),
    and [nat_unsplit] undoes it ([nat_split_inv]), so every natural is
    even or odd ([nat_parity]). Numbers/BinNat's binary naturals unfold
    to [nat] through it; Topology/Dyadic doubles the numerators of
    dyadic rationals with it and interleaves two sequences by
    [nat_split]; Combinatorics/Countable counts [nat + nat] by
    [nat_split].

    Original. [nat_double] is the doubling Coq-HoTT's
    Classes.implementations.binary_naturals calls [Double]; the laws
    were Topology/Dyadic's, Algebra/BinNatInitial's and
    Combinatorics/GraphDelete's, [nat_split] was
    Combinatorics/Countable's, and the sums and bounds were
    Combinatorics/BinaryMeet's, BinomialParity's and BaseDigits'.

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

Lemma nat_double_succ (n : nat) : nat_double (S n) = S (S (nat_double n)).
Proof.
  reflexivity.
Qed.

Lemma nat_double_add_ee (a b : nat) : nat_double a + nat_double b = nat_double (a + b).
Proof.
  induction a as [| a IH]; [reflexivity | exact (ap (fun k => S (S k)) IH)].
Qed.

Lemma nat_double_add_eo (a b : nat) : nat_double a + S (nat_double b) = S (nat_double (a + b)).
Proof.
  induction a as [| a IH]; [reflexivity | exact (ap (fun k => S (S k)) IH)].
Qed.

Lemma nat_double_add_oe (a b : nat) : S (nat_double a) + nat_double b = S (nat_double (a + b)).
Proof. exact (ap S (nat_double_add_ee a b)). Qed.

Lemma nat_double_add_oo (a b : nat)
  : S (nat_double a) + S (nat_double b) = nat_double (S (a + b)).
Proof. exact (ap S (nat_double_add_eo a b)). Qed.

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

Lemma nat_double_zero_iff (m : nat) : nat_double m = 0 <-> m = 0.
Proof.
  split; intro e; [exact (nat_double_inj m 0 e) | exact (ap nat_double e)].
Qed.

(** Even numbers to the left, odd numbers to the right. *)
Fixpoint nat_split (n : nat) : nat + nat
  := match n with
     | O => inl O
     | S O => inr O
     | S (S n) => functor_sum S S (nat_split n)
     end.

Example nat_split_example : (nat_split 4, nat_split 7) = (inl 2, inr 3)
  := idpath.

Lemma nat_split_double (k : nat)
  : nat_split (nat_double k) = inl k /\ nat_split (S (nat_double k)) = inr k.
Proof.
  induction k as [| k [IHl IHr]]; [exact (idpath, idpath) |].
  exact (ap (functor_sum S S) IHl, ap (functor_sum S S) IHr).
Qed.

(** [nat_split] is undone by doubling on the left and doubling plus one on the right. *)
Definition nat_unsplit : nat + nat -> nat := sum_rec nat nat_double (fun k => S (nat_double k)).

Example nat_unsplit_example : (nat_unsplit (inl 2), nat_unsplit (inr 3)) = (4, 7)
  := idpath.

Lemma nat_split_inv (j : nat) : nat_unsplit (nat_split j) = j.
Proof.
  enough (h : forall j, (nat_unsplit (nat_split j) = j) * (nat_unsplit (nat_split (S j)) = S j))
    by exact (fst (h j)).
  clear j. intro j. induction j as [| j [IH IHS]]; [exact (idpath, idpath) |].
  refine (IHS, _). cbn. destruct (nat_split j); exact (ap (fun n => S (S n)) IH).
Qed.

Lemma nat_parity (j : nat) : {k : nat & j = nat_double k} + {k : nat & j = S (nat_double k)}.
Proof.
  generalize (nat_split_inv j). destruct (nat_split j) as [k | k]; intro p.
  - exact (inl (k; p^)).
  - exact (inr (k; p^)).
Qed.

(** * 2. Doubling and the order *)

Lemma nat_le_double (c : nat) : c <= nat_double c.
Proof. rewrite nat_double_plus. exact (leq_add_r _ _). Qed.

Lemma nat_half_le {a n : nat} : nat_double a <= S n -> a <= n.
Proof.
  destruct a as [| c]; intro h; [exact _ |].
  cbn in h. apply leq_pred' in h.
  exact (leq_trans (leq_succ (nat_le_double c)) h).
Qed.

Lemma nat_half_lt {c : nat} (h : 0 < c) : c < nat_double c.
Proof.
  destruct c as [| c]; [destruct (not_lt_zero_r _ h) |].
  cbn. apply leq_succ. exact (leq_succ (nat_le_double c)).
Qed.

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

Lemma nat_double_lt_odd {a b : nat} (l : S (nat_double a) < nat_double b) : a < b.
Proof. exact (nat_double_lt_inv _ _ (leq_succ_l l)). Qed.
