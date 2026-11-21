(** Lucas's theorem for every prime [p]. Modulo [p], the binomial
    coefficient [C(mp + m₀, np + n₀)] with digits [m₀, n₀ < p] is
    [C(m, n)·C(m₀, n₀)] ([nat_choose_lucas_digit], Lemma B.1), and
    [C(M, N)] is the product of the binomial coefficients of the base-[p]
    digits of [M] and [N] ([nat_choose_lucas], Theorem B.2, with numbers
    written by [BaseDigits]' [base_val] and the product by
    [lucas_prod]). For any [M], [N] the digits are the remainders and
    quotients by [p] ([nat_choose_lucas_divmod]).

    The proof uses no factorials. A prime divides [C(p, j)] for [0 < j <
    p] ([nat_choose_prime_divides]), from the absorption identity [(j +
    1)·C(n + 1, j + 1) = (n + 1)·C(n, j)] ([nat_choose_absorb]); so
    adding [p] to the top of [C(N, K)] adds [C(N, K − p)] and nothing
    else modulo [p] ([nat_choose_shift]), by Pascal's rule and induction
    on [N], and Lemma B.1 follows by induction on [m].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Appendix B: Lemma B.1, p. 35:36, and Theorem B.2,
    p. 35:38, both stated there for every prime [p] and proved through
    factorials and inverses modulo [p]. Lemma B.1 is stated as there; the
    theorem differs in two ways: it takes every digit below [p], where
    the source's hypothesis lists [u₀, …, uₙ, v₁, …, vₙ] and omits
    [v₀], without which it fails ([C(3, 2) = 3] is odd, while [3 = 1 +
    2·1] and [2 = 2 + 2·0] give [C(1, 0)·C(1, 2) = 0]); and its numbers
    are written from the lowest digit, as [base_val] writes them. The
    case [p = 2] is [Combinatorics/BinomialParity].

    Contents:
    1. A prime divides the inner binomial coefficients
    2. Adding [p] to the top
    3. Lemma B.1
    4. Theorem B.2

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Combinatorics Require Import BinomialCoefficient NatCongruence
  NatNormalize NatDivides NatGcd NatCoprime NatPrime NatDivMod BaseDigits.

Local Open Scope nat_scope.

(** * 1. A prime divides the inner binomial coefficients *)

(** The absorption identity [(j + 1)·C(n + 1, j + 1) = (n + 1)·C(n, j)],
    by Pascal's rule and induction on [n]. *)
Lemma nat_choose_absorb (n j : nat)
  : S j * nat_choose (S n) (S j) = S n * nat_choose n j.
Proof.
  revert j; induction n as [|n IH]; intros [|j].
  - reflexivity.
  - rewrite nat_choose_succ, !nat_choose_zero_l. nat_norm.
  - rewrite (nat_choose_succ (S n) 0), nat_choose_zero_r, nat_choose_one_r.
    nat_norm.
  - rewrite (nat_choose_succ (S n) (S j)).
    pose proof (IH j) as h1. pose proof (IH (S j)) as h2.
    transitivity (S j * nat_choose (S n) (S j) + nat_choose (S n) (S j)
                  + S (S j) * nat_choose (S n) (S (S j))); [nat_norm |].
    rewrite h1, h2, (nat_choose_succ n j). nat_norm.
Qed.

(** [p ∣ C(p, j)] for [0 < j < p]: [p] divides [j·C(p, j) = p·C(p − 1,
    j − 1)] and not [j]. *)
Lemma nat_choose_prime_divides (p : nat) `{IsPrime p} (j : nat)
  : 0 < j -> j < p -> (p | nat_choose p j).
Proof.
  intros hj hjp.
  destruct j as [|j]; [contradiction (not_lt_zero_r _ hj) |].
  destruct p as [|q]; [contradiction (not_lt_zero_r _ hjp) |].
  refine (nat_coprime_divides_mul (S q) (S j) _ _ _).
  - rewrite nat_gcd_comm. apply (nat_coprime_prime_r (S q; H)).
    intro d. pose proof (leq_divides _ _ _ d) as hle.
    exact (lt_irrefl _ (lt_lt_leq_trans hjp hle)).
  - exists (nat_choose q j). rewrite nat_choose_absorb. nat_norm.
Qed.

(** [C(5, 2) = 10] is a multiple of 5. *)
Example nat_choose_prime_divides_five : (5 | nat_choose 5 2) := (2; idpath).

(** * 2. Adding [p] to the top *)

(** A congruence that holds as an equation of natural numbers. *)
Local Ltac nat_cong_path :=
  lazymatch goal with
  | |- nat_cong ?k ?a ?b =>
      refine (transport (nat_cong k a) (_ : a = b) (nat_cong_refl k a))
  end.

(** Modulo [p], [C(N + p, K) ≡ C(N, K)] for [K < p] and [C(N + p, K + p)
    ≡ C(N, K + p) + C(N, K)]: the rows [N + p] and [N] differ by [C(N, K
    − p)]. Both at once, by induction on [N]; at [N = 0] it is
    [nat_choose_prime_divides]. *)
Lemma nat_choose_shift (p : nat) `{IsPrime p} (N : nat)
  : (forall K, K < p -> nat_cong p (nat_choose (N + p) K) (nat_choose N K))
    * (forall K, nat_cong p (nat_choose (N + p) (K + p))
                   (nat_choose N (K + p) + nat_choose N K)).
Proof.
  pose proof (gt_one_isprime (n:=p)) as hp.
  destruct p as [|q]; [contradiction (not_lt_zero_r _ hp) |].
  induction N as [|N [IHA IHB]]; split.
  - intros [|K] hK.
    + rewrite !nat_choose_zero_r. apply nat_cong_refl.
    + rewrite nat_choose_zero_l. apply (snd (nat_cong_zero_iff _ _)).
      exact (nat_choose_prime_divides _ _ _ hK).
  - intros [|K].
    + simpl. rewrite nat_choose_diag. apply nat_cong_refl.
    + rewrite nat_choose_lt; [| exact _].
      simpl. rewrite !nat_choose_zero_l. apply nat_cong_refl.
  - intros [|K] hK.
    + rewrite !nat_choose_zero_r. apply nat_cong_refl.
    + rewrite (nat_choose_succ (N + S q) K), (nat_choose_succ N K).
      apply nat_cong_add; apply IHA; [| exact hK].
      exact (lt_trans _ hK).
  - intro K. change (S N + S q) with (S (N + S q)).
    rewrite (nat_add_succ_r K q), (nat_choose_succ (N + S q) (K + q)),
      (nat_choose_succ N (K + q)).
    destruct K as [|K].
    + refine (nat_cong_trans (nat_cong_add (IHA q _) (IHB 0)) _).
      nat_cong_path. change (0 + q) with q. change (0 + S q) with (S q).
      rewrite !nat_choose_zero_r. nat_norm.
    + pose proof (IHB K) as hK. pose proof (IHB (S K)) as hSK.
      rewrite (nat_add_succ_r K q) in hK.
      change (S K + S q) with (S (K + S q)) in hSK.
      rewrite (nat_add_succ_r K q) in hSK.
      change (S K + q) with (S (K + q)).
      refine (nat_cong_trans (nat_cong_add hK hSK) _).
      rewrite (nat_choose_succ N K).
      nat_cong_path. nat_norm.
Qed.

(** * 3. Lemma B.1 *)

(** Lemma B.1: [C(mp + m₀, np + n₀) ≡ C(m, n)·C(m₀, n₀)] modulo a prime
    [p], for digits [m₀, n₀ < p]; by induction on [m], with
    [nat_choose_shift] and Pascal's rule [C(m + 1, n + 1) = C(m, n) +
    C(m, n + 1)]. *)
Theorem nat_choose_lucas_digit (p : nat) `{IsPrime p} (m n m0 n0 : nat)
  : m0 < p -> n0 < p
    -> nat_cong p (nat_choose (m * p + m0) (n * p + n0))
         (nat_choose m n * nat_choose m0 n0).
Proof.
  intros hm hn. revert n; induction m as [|m IH]; intros [|n].
  - change (nat_cong p (nat_choose m0 n0) (1 * nat_choose m0 n0)).
    nat_cong_path. nat_norm.
  - change (0 * p + m0) with m0.
    rewrite (nat_choose_lt m0), nat_choose_zero_l.
    + nat_cong_path. nat_norm.
    + refine (lt_lt_leq_trans hm _). change (p <= (p + n * p) + n0).
      rewrite <- nat_add_assoc. apply leq_add_r.
  - assert (e : S m * p + m0 = (m * p + m0) + p) by nat_norm.
    rewrite e. refine (nat_cong_trans (fst (nat_choose_shift p _) _ hn) _).
    refine (nat_cong_trans (IH 0) _).
    rewrite !nat_choose_zero_r. apply nat_cong_refl.
  - assert (e : S m * p + m0 = (m * p + m0) + p) by nat_norm.
    assert (e' : S n * p + n0 = (n * p + n0) + p) by nat_norm.
    rewrite e, e'.
    refine (nat_cong_trans (snd (nat_choose_shift p _) _) _).
    rewrite <- e'.
    refine (nat_cong_trans (nat_cong_add (IH (S n)) (IH n)) _).
    nat_cong_path. rewrite (nat_choose_succ m n). nat_norm.
Qed.

(** Modulo 3, [C(8, 4) = 70 ≡ C(2, 1)·C(2, 1) = 4], with [8 = 2·3 + 2]
    and [4 = 1·3 + 1]: [70 + 3·0 = 4 + 3·22]. *)
Example nat_choose_eight_four_mod_three : nat_cong 3 (nat_choose 8 4) 4
  := (0; (22; idpath)).

(** For any [M] and [N], the digits are the remainders by [p] and the rest
    the quotients. *)
Corollary nat_choose_lucas_divmod (p : nat) `{IsPrime p} (M N : nat)
  : nat_cong p (nat_choose M N)
      (nat_choose (nat_div M p) (nat_div N p)
       * nat_choose (nat_mod M p) (nat_mod N p)).
Proof.
  assert (hp : 0 < p) by exact (lt_trans _ (gt_one_isprime (n:=p))).
  pose proof (nat_choose_lucas_digit p (nat_div M p) (nat_div N p)
    (nat_mod M p) (nat_mod N p) (nat_mod_lt_r M p hp) (nat_mod_lt_r N p hp))
    as h.
  rewrite (nat_mul_comm (nat_div M p)), (nat_mul_comm (nat_div N p)),
    <- (nat_div_mod_spec M p), <- (nat_div_mod_spec N p) in h.
  exact h.
Qed.

(** * 4. Theorem B.2 *)

(** [lucas_prod d e N]: [C(d₀, e₀)·C(d₁, e₁)⋯C(d_{N−1}, e_{N−1})], the
    product over the digits that [base_val] reads. *)
Fixpoint lucas_prod (d e : nat -> nat) (N : nat) : nat
  := match N with
     | O => 1
     | S N => nat_choose (d 0) (e 0)
              * lucas_prod (fun i => d (S i)) (fun i => e (S i)) N
     end.

(** The base-3 digits of [8] are [2, 2] and of [4] are [1, 1]; their
    product is [C(2, 1)·C(2, 1) = 4]. *)
Example lucas_prod_example
  : (base_val 3 (fun _ => 2) 2, base_val 3 (fun _ => 1) 2,
     lucas_prod (fun _ => 2) (fun _ => 1) 2) = (8, 4, 4) := idpath.

(** Theorem B.2: for digits [dᵢ, eᵢ < p], [C(Σ dᵢpⁱ, Σ eᵢpⁱ) ≡ Π C(dᵢ,
    eᵢ)] modulo [p]; by induction on the number of digits, with Lemma
    B.1. *)
Theorem nat_choose_lucas (p : nat) `{IsPrime p} (N : nat) (d e : nat -> nat)
  : (forall i, i < N -> d i < p) -> (forall i, i < N -> e i < p)
    -> nat_cong p (nat_choose (base_val p d N) (base_val p e N))
         (lucas_prod d e N).
Proof.
  revert d e; induction N as [|N IH]; intros d e hd he.
  - apply nat_cong_refl.
  - cbn [base_val lucas_prod].
    assert (ed : d 0 + p * base_val p (fun i => d (S i)) N
                 = base_val p (fun i => d (S i)) N * p + d 0) by nat_norm.
    assert (ee : e 0 + p * base_val p (fun i => e (S i)) N
                 = base_val p (fun i => e (S i)) N * p + e 0) by nat_norm.
    rewrite ed, ee.
    refine (nat_cong_trans
              (nat_choose_lucas_digit p _ _ _ _ (hd 0 _) (he 0 _)) _).
    refine (nat_cong_trans (nat_cong_mul_r _
              (IH _ _ (fun i hi => hd (S i) _) (fun i hi => he (S i) _))) _).
    nat_cong_path. nat_norm.
Qed.
