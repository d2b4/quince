(** Euler's criterion for the Legendre symbol. For an odd prime [p] the
    units modulo [p] number [p − 1 = 2·(p/2)], so [Algebra/EulerCriterion]
    gives [(a/p) ≡ a^(p/2)] modulo [p]; since [−1], [0] and [1] have
    distinct classes, the symbol is multiplicative, and [(−1/p)] is
    [(−1)^(p/2)]: [−1] is a square modulo [p] exactly when [p/2] is
    even (the first supplementary law).

    Original. The statements are Mathlib's [legendreSym.eq_pow],
    [legendreSym.mul], [legendreSym.at_neg_one] and
    [ZMod.exists_sq_eq_neg_one_iff] (NumberTheory.LegendreSymbol.Basic,
    read at [56a00585]), with [p/2] even for [p % 4 ≠ 3]; nothing is
    copied.

    Contents:
    1. Odd primes
    2. Euler's criterion
    3. Multiplicativity and the symbol at [−1]
    4. The first supplementary law

    Layer: NumberTheory.
    Dependencies: Legendre, IntDivides, IntMod, IntModField,
    IntModFinite, Totient, Euler; Algebra IdealGenerated, RingUnits,
    EulerCriterion; Numbers Int, IntAbs; Hierarchy Operations,
    Notations, Monoid, Ring, Field, DecField, Power; Combinatorics
    FiniteTypes; HoTT Basics, Types, Truncations, Spaces.Nat,
    Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField Power.
From Quince.Numbers Require Import Int IntAbs.
From Quince.Algebra Require Import IdealGenerated RingUnits EulerCriterion.
From Quince.NumberTheory Require Import IntDivides IntMod IntModField IntModFinite Totient
  Euler Legendre.

Local Open Scope hierarchy_scope.

(** * 1. Odd primes *)

Section OddPrime.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  Lemma prime_pred_two_half : nat_pred p = (2 * (p / 2))%nat.
  Proof.
    pose proof (nat_div_mod_spec p 2) as e. pose proof (nat_mod_lt_r p 2 _) as l.
    revert e l. generalize (p mod 2)%nat. intros r e l.
    destruct r as [| [| r]].
    - apply Empty_rec.
      destruct (isprime (n := p) 2
                  ((p / 2)%nat; nat_mul_comm _ _ @ (nat_add_zero_r _)^ @ e^)) as [q | q].
      + exact (neq_nat_zero_succ 0 (ap nat_pred q)^).
      + exact (hp q^).
    - exact (ap nat_pred (e @ nat_add_comm _ 1)).
    - apply Empty_rec. exact (not_lt_zero_r _ (leq_pred' (leq_pred' l))).
  Qed.

  Lemma prime_half_pos : (0 < p / 2)%nat.
  Proof.
    pose proof prime_pred_two_half as e. pose proof (gt_one_isprime (n := p)) as l.
    revert e. generalize (p / 2)%nat. intros h e. destruct h. 2: exact _.
    apply Empty_rec. revert l e. generalize (nat_of_prime p). intros n l e.
    destruct n as [| [| n]]; [exact (not_lt_zero_r _ l) | exact (lt_irrefl _ l) |].
    exact (neq_nat_zero_succ n e^).
  Qed.

  (** An integer of absolute value [1] or [2] is no multiple of [p]. *)
  Lemma small_nonmultiple (d : Int) (nd : d <> 0) (l : (int_abs d <= 2)%nat)
    : ~ multiples_of P d.
  Proof.
    intro m. pose proof (multiples_of_int_abs_le P d m nd) as le.
    rewrite int_abs_of_nat in le. apply hp.
    exact (leq_antisym (leq_trans le l) (gt_one_isprime (n := p))).
  Qed.

  Lemma zmod_one_ne_neg_one : (1 : zmod P) <> - one.
  Proof.
    intro e. refine (small_nonmultiple 2 _ _ (fst (zmod_path_iff P 1 (- 1)) e));
      first [intro z; discriminate z | exact _].
  Qed.

  Lemma zmod_neg_one_nonzero : (- one : zmod P) <> 0.
  Proof.
    intro e. refine (small_nonmultiple (- 1) _ _ (fst (zmod_zero_iff P (- 1)) e));
      first [intro z; discriminate z | exact _].
  Qed.

  (** Modulo [p], the classes of [−1], [0] and [1] are distinct. *)
  Lemma sign_class_inj (u v : Int) (hu : IsSign u) (hv : IsSign v)
    (e : zmod_class P u = zmod_class P v) : u = v.
  Proof.
    destruct hu as [a | [a | a]], hv as [b | [b | b]]; rewrite a, b in *;
      try reflexivity; apply Empty_rec;
      refine (small_nonmultiple _ _ _ (fst (zmod_path_iff P _ _) e));
      first [intro z; discriminate z | exact _].
  Qed.

  (** * 2. Euler's criterion *)

  Local Instance finite_zmod_p : Finite (zmod P) := finite_zmod p (lt_zero_prime p).

  Lemma fcard_zmod_units_two_half
    : fcard (ring_units (A := zmod P)) = (2 * (p / 2))%nat.
  Proof.
    refine (_ @ fcard_zmod_units p (lt_zero_prime p) @ totient_prime p @ prime_pred_two_half).
    exact (ap (@fcard _) (path_ishprop _ _)).
  Qed.

  (** Euler's criterion: [(a/p) ≡ a^((p−1)/2)] modulo [p]. *)
  Theorem legendre_euler (a : Int)
    : zmod_class P (legendre p a) = npow (zmod_class P a) (p / 2).
  Proof.
    pose proof fcard_zmod_units_two_half as hm.
    destruct (legendre_zmod_spec p (zmod_class P a)) as [[[z l] | [[nz s] l]] | [[nz ns] l]];
      unfold legendre; rewrite l.
    - rewrite z. pose proof prime_half_pos as h0. revert h0. generalize (p / 2)%nat.
      intros h h0. destruct h. 1: elim (lt_irrefl _ h0).
      exact (ring_mult_0_l _)^.
    - exact (fst (euler_criterion (K := zmod P) (p / 2) hm _ nz) s)^.
    - exact (fst (euler_criterion_nonsquare (K := zmod P) (p / 2) hm zmod_one_ne_neg_one _ nz)
               ns)^.
  Qed.

  (** * 3. Multiplicativity and the symbol at [−1] *)

  Theorem legendre_mult (a b : Int) : legendre p (a * b) = legendre p a * legendre p b.
  Proof.
    apply sign_class_inj. 1: apply issign_legendre.
    1: exact (issign_mult _ _ (issign_legendre p a) (issign_legendre p b)).
    refine (legendre_euler (a * b) @ @npow_mult_distrib (zmod P) _ _ iscommutativemonoid_mult_iscommutativering
              (zmod_class P a) (zmod_class P b) _ @ _).
    exact (ap011 mult (legendre_euler a)^ (legendre_euler b)^).
  Qed.

  Theorem legendre_neg_one : legendre p (- 1) = npow (- 1) (p / 2).
  Proof.
    apply sign_class_inj; [apply issign_legendre | apply issign_npow_neg_one |].
    exact (legendre_euler (- 1) @ (zmod_class_npow P (- 1) (p / 2))^).
  Qed.

End OddPrime.

(** * 4. The first supplementary law *)

(** [(−1)ⁿ = 1] exactly when [n] is even. *)
Lemma npow_neg_one_iff_even (n : nat) : npow (- 1 : Int) n = 1 <-> (2 | n)%nat.
Proof.
  pose proof (nat_mod_iff_divides n 2) as d. pose proof (nat_mod_lt_r n 2 _) as l.
  assert (v : npow (- 1 : Int) n = npow (- 1) (n mod 2)%nat).
  { refine (ap (npow (- 1)) (nat_div_mod_spec n 2) @ npow_add _ _ _ @ _).
    refine (ap (fun w => npow (- 1) w * _) (nat_mul_comm 2 _) @ _).
    refine (ap (fun w : Int => w * _) (npow_mul (- 1 : Int) (n / 2) 2 @ npow_one_l (A := Int) (n / 2)) @ _).
    exact (monoid_unit_l (op := mult) _). }
  rewrite v. revert d l. generalize (n mod 2)%nat. intros r d l. destruct r as [| [| r]].
  - split; intros _; [exact (fst d idpath) | reflexivity].
  - split; intro h; [discriminate h |]. elim (neq_nat_zero_succ 0 (snd d h)^).
  - elim (not_lt_zero_r _ (leq_pred' (leq_pred' l))).
Qed.

Section NegOneSquare.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  (** The first supplementary law: [−1] is a square modulo an odd prime
      [p] exactly when [(p − 1)/2] is even, that is, when [p ≡ 1 (mod 4)]. *)
  Theorem neg_one_square_iff
    : merely {y : zmod P & y * y = zmod_class P (- 1)} <-> (2 | p / 2)%nat.
  Proof.
    pose proof (zmod_neg_one_nonzero p hp) as nz.
    refine (iff_compose (iff_inverse (legendre_one_iff p (- 1) _)) _).
    1: exact (fun m => nz (snd (zmod_zero_iff P (- 1)) m)).
    refine (iff_compose _ (npow_neg_one_iff_even _)).
    exact (transport (fun w => legendre p (- 1) = 1 <-> w = 1) (legendre_neg_one p hp)
             (iff_reflexive _)).
  Qed.

End NegOneSquare.

(** [13 ≡ 1] and [11 ≡ 3] modulo [4]: [−1 ≡ 5²] modulo [13], and no square modulo [11]. *)
Example legendre_neg_one_mod_13 : legendre ((13%nat; isprime_13) : Prime) (- 1) = 1 := idpath.
Example legendre_neg_one_mod_11
  : legendre ((11%nat; isprime_11) : Prime) (- 1) = (- 1)%int := idpath.
