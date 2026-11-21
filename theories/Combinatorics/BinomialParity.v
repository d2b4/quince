(** Lucas's theorem modulo 2. A binomial coefficient [C(b, a)] is odd
    exactly when every binary digit of [a] is at most the digit of [b]
    in the same place ([nat_choose_odd_iff]). The digit-wise order
    [nat_bitle a b] (written [a ≼ b] in the source) compares the
    digits that [nat_split] peels off one at a time, for every number
    of digits ([nat_bitle_upto]); it holds for [a = 0]
    ([nat_bitle_zero_l]) and is decided by the last digits and the
    halves ([nat_bitle_even_even], [nat_bitle_even_odd],
    [nat_bitle_odd_odd], [nat_bitle_odd_even]). Modulo 2, [C(2n + j,
    2m + i)] is [C(n, m)] times [C(j, i)] for digits [i], [j]
    ([nat_choose_two_even_even], [nat_choose_two_even_odd],
    [nat_choose_two_odd_even], [nat_choose_two_odd_odd]): Pascal's
    rule applied twice gives [C(n + 2, m + 2) ≡ C(n, m) + C(n, m + 2)]
    ([nat_choose_cong_two_step]), and induction on [n] does the rest.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5: section 5.2, p. 35:15, Definition B.3 and Corollary
    B.4, p. 35:38, for the order [a ≼ b] and the equivalence
    [a ≼ b ↔ C(b, a) odd]; and its Lemma B.1, p. 35:36, for one digit
    of Lucas's theorem, whose every digit is Theorem B.2, p. 35:38,
    both stated there for every prime [p] and proved through factorials
    modulo [p]. Here only the four cases of Lemma B.1 at [p = 2], by
    Pascal's rule, and from them Corollary B.4 directly, not through
    that theorem.

    Contents:
    1. Lucas's theorem modulo 2
    2. The digit-wise order
    3. Odd binomial coefficients

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import BinomialCoefficient NatCongruence
  NatDouble NatNormalize.

Local Open Scope nat_scope.

(** * 1. Lucas's theorem modulo 2 *)

(** [C(4, 2) = 6] is even and [C(5, 1) = 5] odd. *)
Example nat_choose_parity_example
  : (nat_choose 4 2, nat_choose 5 1) = (6, 5) := idpath.

(** Pascal's rule twice: [C(n + 2, m + 2) = C(n, m) + 2 C(n, m + 1) +
    C(n, m + 2)], so modulo 2 the middle term drops. *)
Lemma nat_choose_cong_two_step (n m : nat)
  : nat_cong 2 (nat_choose (S (S n)) (S (S m)))
      (nat_choose n m + nat_choose n (S (S m))).
Proof.
  refine (0; (nat_choose n (S m); _)).
  rewrite 3 nat_choose_succ.
  nat_norm.
Qed.

(** The even rows: [C(2n, 2m) ≡ C(n, m)] and [C(2n, 2m + 1) ≡ 0]. *)
Lemma nat_choose_two_even (n : nat)
  : (forall m, nat_cong 2 (nat_choose (nat_double n) (nat_double m)) (nat_choose n m))
    * (forall m, nat_cong 2 (nat_choose (nat_double n) (S (nat_double m))) 0).
Proof.
  induction n as [| n [IHe IHo]].
  - split; intro m.
    + destruct m; exact (nat_cong_refl _ _).
    + exact (nat_cong_refl _ _).
  - split; intros [| m].
    + exact (nat_cong_refl _ _).
    + rewrite 2 nat_double_succ.
      refine (nat_cong_trans (nat_choose_cong_two_step _ _) _).
      rewrite <- nat_double_succ, nat_choose_succ.
      exact (nat_cong_add (IHe m) (IHe (S m))).
    + (* [C(2n + 2, 1) = 2n + 2]. *)
      refine (0; (S n; _)).
      rewrite nat_choose_one_r, nat_double_plus.
      nat_norm.
    + rewrite 2 nat_double_succ.
      refine (nat_cong_trans (nat_choose_cong_two_step _ _) _).
      rewrite <- nat_double_succ.
      exact (nat_cong_add (IHo m) (IHo (S m))).
Qed.

(** Lucas's theorem modulo 2, in the four cases of the last digits. *)
Definition nat_choose_two_even_even (n m : nat)
  : nat_cong 2 (nat_choose (nat_double n) (nat_double m)) (nat_choose n m)
  := fst (nat_choose_two_even n) m.

Definition nat_choose_two_even_odd (n m : nat)
  : nat_cong 2 (nat_choose (nat_double n) (S (nat_double m))) 0
  := snd (nat_choose_two_even n) m.

Lemma nat_choose_two_odd_odd (n m : nat)
  : nat_cong 2 (nat_choose (S (nat_double n)) (S (nat_double m))) (nat_choose n m).
Proof.
  rewrite nat_choose_succ, <- (nat_add_zero_r (nat_choose n m)).
  exact (nat_cong_add (nat_choose_two_even_even n m) (nat_choose_two_even_odd n m)).
Qed.

Lemma nat_choose_two_odd_even (n m : nat)
  : nat_cong 2 (nat_choose (S (nat_double n)) (nat_double m)) (nat_choose n m).
Proof.
  destruct m as [| m].
  - rewrite 2 nat_choose_zero_r.
    exact (nat_cong_refl _ _).
  - rewrite nat_double_succ, nat_choose_succ, <- nat_double_succ.
    exact (nat_cong_add (nat_choose_two_even_odd n m) (nat_choose_two_even_even n (S m))).
Qed.

(** * 2. The digit-wise order *)

(** [nat_bitle_upto k a b]: each of the last [k] binary digits of [a]
    is at most the digit of [b] in the same place. *)
Fixpoint nat_bitle_upto (k a b : nat) : Type0
  := match k with
     | O => Unit
     | S k => match nat_split a, nat_split b with
              | inr _, inl _ => Empty
              | inl a', inl b' | inl a', inr b' | inr a', inr b' => nat_bitle_upto k a' b'
              end
     end.

(** [a ≼ b]: every binary digit of [a] is at most that of [b]. *)
Definition nat_bitle (a b : nat) : Type0 := forall k, nat_bitle_upto k a b.

(** [5 = 101₂ ≼ 7 = 111₂], and [5 ⋠ 6 = 110₂] at the last digit. *)
Example nat_bitle_upto_example
  : (nat_bitle_upto 3 5 7 * (nat_bitle_upto 1 5 6 -> Empty))%type
  := (tt, idmap).

Lemma nat_bitle_zero_l (b : nat) : nat_bitle 0 b.
Proof.
  intro k; revert b; induction k as [| k IH]; intro b; [exact tt |].
  cbn; destruct (nat_split b); exact (IH _).
Qed.

(** [nat_bitle] is decided by the last digits and the halves. *)
Lemma nat_bitle_step {a b : nat} {sa sb : nat + nat} (ha : nat_split a = sa) (hb : nat_split b = sb)
  : nat_bitle a b
    <-> match sa, sb with
        | inr _, inl _ => Empty
        | inl a', inl b' | inl a', inr b' | inr a', inr b' => nat_bitle a' b'
        end.
Proof.
  destruct ha, hb; split.
  - intro h.
    pose (h1 := h 1); pose (hs := fun k => h (S k)); cbn in h1, hs; clearbody h1 hs.
    destruct (nat_split a), (nat_split b); first [exact h1 | exact hs].
  - intros h [| k]; [exact tt |].
    cbn; destruct (nat_split a), (nat_split b);
      first [exact (h k) | exact h].
Qed.

Definition nat_bitle_even_even (a b : nat)
  : nat_bitle (nat_double a) (nat_double b) <-> nat_bitle a b
  := nat_bitle_step (fst (nat_split_double a)) (fst (nat_split_double b)).

Definition nat_bitle_even_odd (a b : nat)
  : nat_bitle (nat_double a) (S (nat_double b)) <-> nat_bitle a b
  := nat_bitle_step (fst (nat_split_double a)) (snd (nat_split_double b)).

Definition nat_bitle_odd_odd (a b : nat)
  : nat_bitle (S (nat_double a)) (S (nat_double b)) <-> nat_bitle a b
  := nat_bitle_step (snd (nat_split_double a)) (snd (nat_split_double b)).

Definition nat_bitle_odd_even (a b : nat)
  : nat_bitle (S (nat_double a)) (nat_double b) -> Empty
  := fst (nat_bitle_step (snd (nat_split_double a)) (fst (nat_split_double b))).

(** * 3. Odd binomial coefficients *)

Lemma nat_cong_two_zero_one {x : nat} (h : nat_cong 2 x 0) : nat_cong 2 x 1 -> Empty.
Proof.
  intro h'.
  pose (e := nat_cong_lt_eq (nat_cong_trans (nat_cong_sym h) h') _ _ : 0 = 1).
  exact (neq_nat_zero_succ 0 e).
Qed.

Definition nat_cong_two_odd_iff {x y : nat} (h : nat_cong 2 x y)
  : nat_cong 2 x 1 <-> nat_cong 2 y 1
  := (nat_cong_trans (nat_cong_sym h), nat_cong_trans h).

(** Larchey-Wendling and Forster, section 5.2: [a ≼ b ↔ C(b, a)] odd. *)
Theorem nat_choose_odd_iff (a b : nat) : nat_cong 2 (nat_choose b a) 1 <-> nat_bitle a b.
Proof.
  revert b; induction a as [a IH] using nat_ind_strong; intro b.
  destruct a as [| a0].
  { rewrite nat_choose_zero_r.
    exact (fun _ => nat_bitle_zero_l b, fun _ => nat_cong_refl 2 1). }
  (* The half of [a] is below [a], so the induction hypothesis applies. *)
  assert (hlt : forall m, S a0 = nat_double m -> m < S a0).
  { intros [| m] e; [destruct (neq_nat_zero_succ _ e^) |].
    rewrite e, nat_double_succ; apply leq_succ.
    rewrite nat_double_plus; exact _. }
  assert (hlt' : forall m, S a0 = S (nat_double m) -> m < S a0).
  { intros m e; rewrite e; apply leq_succ.
    rewrite nat_double_plus; exact _. }
  destruct (nat_parity (S a0)) as [[m e] | [m e]];
    pose proof (IH m (hlt _ e)) as IHm || pose proof (IH m (hlt' _ e)) as IHm;
    rewrite e; clear IH hlt hlt' e;
    destruct (nat_parity b) as [[n ->] | [n ->]].
  - exact (iff_compose (nat_cong_two_odd_iff (nat_choose_two_even_even n m))
      (iff_compose (IHm _) (iff_inverse (nat_bitle_even_even m n)))).
  - exact (iff_compose (nat_cong_two_odd_iff (nat_choose_two_odd_even n m))
      (iff_compose (IHm _) (iff_inverse (nat_bitle_even_odd m n)))).
  - split; intro h.
    + destruct (nat_cong_two_zero_one (nat_choose_two_even_odd n m) h).
    + destruct (nat_bitle_odd_even m n h).
  - exact (iff_compose (nat_cong_two_odd_iff (nat_choose_two_odd_odd n m))
      (iff_compose (IHm _) (iff_inverse (nat_bitle_odd_odd m n)))).
Qed.

(** [C(7, 5) = 21] is odd since [5 ≼ 7]; [C(6, 5) = 6] is even since
    [5 ⋠ 6]. *)
Example nat_choose_odd_example : nat_cong 2 (nat_choose 7 5) 1 * nat_bitle 5 7
  := (nat_cong_add_mul 2 1 10, fst (nat_choose_odd_iff 5 7) (nat_cong_add_mul 2 1 10)).
