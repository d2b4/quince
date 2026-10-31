(** The binomial coefficient is Diophantine: [Dfun f → Dfun g → Dfun
    (λν. C(f ν, g ν))] ([dfun_choose]), and so is the digit-wise order
    [a ≼ b] ([drel_bitle]). By the binomial theorem, [C(b, a)] is the
    [a]-th digit of [(1 + q)ᵇ] in base [q = 2ᵇ⁺¹]: [(1 + q)ᵇ = L + C(b,
    a)·qᵃ + H·qᵃ⁺¹] with [L < qᵃ] ([binom_digit]), where [L] is the sum
    of the lower terms ([binom_low]) and every [C(b, i) ≤ 2ᵇ < q]
    ([nat_choose_le_pow]). Digits are unique ([digit_unique]), so
    [choose_rel_iff] states [c = C(b, a)] with [=], [<] and powers
    only, with no sums and no division. [a ≼ b] is [C(b, a)] odd
    ([nat_choose_odd_iff]), a congruence.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, for the digit of [(1 + q)ᵇ],
    and Lemma 2.9, p. 35:10, for the shape of [is_digit]. The binomial
    theorem is proved here only as the expansion [binom_expand], by
    Pascal's rule ([binom_low_succ]).

    Contents:
    1. The lower digits of (1 + q)ᵇ
    2. Bounds and unique digits
    3. The binomial coefficient is Diophantine
    4. The digit-wise order is Diophantine

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, DioPell, DioPow; Combinatorics
    NatPow, BinomialCoefficient, BinomialParity, NatDouble, NatNormalize,
    NatCongruence; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow BinomialCoefficient BinomialParity NatDouble
  NatNormalize NatCongruence.
From Quince.Logic Require Import DioLogic DioFun DioPell DioPow.

Local Open Scope nat_scope.

(** * 1. The lower digits of (1 + q)ᵇ *)

(** [binom_low b q a = Σ_{i < a} C(b, i)·qⁱ]. *)
Fixpoint binom_low (b q a : nat) : nat
  := match a with
     | O => 0
     | S a => binom_low b q a + nat_choose b a * nat_pow q a
     end.

(** [1 + 3·10 + 3·100 = 331], the last three digits of [11³ = 1331]. *)
Example binom_low_example : binom_low 3 10 3 = 331 := idpath.

Lemma binom_low_zero (q a : nat) : binom_low 0 q (S a) = 1.
Proof.
  induction a as [|a IH]; [reflexivity |].
  change (binom_low 0 q (S a) + nat_choose 0 (S a) * nat_pow q (S a) = 1).
  rewrite IH, nat_choose_zero_l. nat_norm.
Qed.

(** Pascal's rule, summed: [Σ_{i ≤ a} C(b + 1, i)qⁱ = Σ_{i ≤ a}
    C(b, i)qⁱ + q·Σ_{i < a} C(b, i)qⁱ]. *)
Lemma binom_low_succ (b q a : nat)
  : binom_low (S b) q (S a) = binom_low b q (S a) + q * binom_low b q a.
Proof.
  induction a as [|a IH].
  { change (0 + nat_choose (S b) 0 * 1 = 0 + nat_choose b 0 * 1 + q * 0).
    rewrite !nat_choose_zero_r. nat_norm. }
  change (binom_low (S b) q (S a) + nat_choose (S b) (S a) * nat_pow q (S a)
    = binom_low b q (S a) + nat_choose b (S a) * nat_pow q (S a)
      + q * (binom_low b q a + nat_choose b a * nat_pow q a)).
  rewrite IH, nat_choose_succ. change (nat_pow q (S a)) with (q * nat_pow q a). nat_norm.
Qed.

(** The binomial theorem, cut at [qᵃ]: [(1 + q)ᵇ = Σ_{i < a} C(b,
    i)qⁱ + h·qᵃ]. *)
Lemma binom_expand (b q a : nat)
  : {h : nat & nat_pow (1 + q) b = binom_low b q a + h * nat_pow q a}.
Proof.
  revert a. induction b as [|b IH]; intro a.
  - destruct a as [|a]; [exists 1; reflexivity |].
    exists 0. rewrite binom_low_zero. reflexivity.
  - destruct a as [|a].
    { exists (nat_pow (1 + q) (S b)).
      change (nat_pow (1 + q) (S b) = 0 + nat_pow (1 + q) (S b) * 1).
      rewrite nat_mul_one_r. reflexivity. }
    destruct (IH (S a)) as [h1 e1]. destruct (IH a) as [h2 e2].
    exists (h1 + h2). rewrite binom_low_succ.
    change (nat_pow (1 + q) (S b)) with ((1 + q) * nat_pow (1 + q) b).
    change (nat_pow q (S a)) with (q * nat_pow q a) in *.
    transitivity (nat_pow (1 + q) b + q * nat_pow (1 + q) b); [nat_norm |].
    refine (ap011 (fun x y => x + q * y) e1 e2 @ _). nat_norm.
Qed.

(** * 2. Bounds and unique digits *)

Lemma nat_choose_le_pow (b i : nat) : nat_choose b i <= nat_pow 2 b.
Proof.
  revert i. induction b as [|b IH]; intro i.
  - destruct i as [|i]; [exact (leq_refl 1) | exact (leq_zero_l _)].
  - destruct i as [|i].
    { rewrite nat_choose_zero_r. exact (nat_pow_pos 2 (S b) _). }
    rewrite nat_choose_succ.
    assert (E : nat_pow 2 b + nat_pow 2 b = nat_pow 2 (S b)).
    { change (nat_pow 2 (S b)) with (2 * nat_pow 2 b). nat_norm. }
    exact (transport (fun x => _ <= x) E (nat_add_monotone (IH i) (IH (S i)))).
Qed.

Lemma nat_choose_lt_pow (b i : nat) : nat_choose b i < nat_pow 2 (S b).
Proof.
  refine (lt_leq_lt_trans (nat_choose_le_pow b i) _).
  assert (E : nat_pow 2 b + nat_pow 2 b = nat_pow 2 (S b)).
  { change (nat_pow 2 (S b)) with (2 * nat_pow 2 b). nat_norm. }
  refine (transport (fun x => _ < x) E _).
  refine (transport (fun x => x < _) (nat_add_zero_r _) _).
  exact (nat_add_l_strictly_monotone _ (nat_pow_pos 2 b _)).
Qed.

Lemma nat_mul_r_cancel {n m k : nat} (hk : 0 < k) (e : n * k = m * k) : n = m.
Proof.
  destruct (nat_trichotomy n m) as [[h | h] | h]; [| exact h |].
  - destruct (lt_irrefl _ (transport (fun x => x < m * k) e (nat_mul_r_strictly_monotone k hk h))).
  - destruct (lt_irrefl _ (transport (fun x => m * k < x) e (nat_mul_r_strictly_monotone k hk h))).
Qed.

(** A digit [c < q] above [L < Q] stays below [q·Q]. *)
Lemma digit_bound {Q q L c : nat} (hL : L < Q) (hc : c < q) : L + c * Q < q * Q.
Proof.
  exact (lt_lt_leq_trans (nat_add_r_strictly_monotone (c * Q) hL) (nat_mul_r_monotone Q hc)).
Qed.

(** The digit at [Q] of a number in base [q] is unique. *)
Lemma digit_unique {Q q L L' c c' h h' : nat} (hL : L < Q) (hL' : L' < Q) (hc : c < q)
  (hc' : c' < q) (e : L + c * Q + h * (q * Q) = L' + c' * Q + h' * (q * Q))
  : c = c'.
Proof.
  assert (e1 : L + c * Q = L' + c' * Q).
  { refine (nat_cong_lt_eq (k := q * Q) (h; (h'; _)) (digit_bound hL hc) (digit_bound hL' hc')).
    refine (_ @ e @ _); nat_norm. }
  assert (e2 : L = L').
  { refine (nat_cong_lt_eq (k := Q) (c; (c'; _)) hL hL'). refine (_ @ e1 @ _); nat_norm. }
  destruct e2.
  exact (nat_mul_r_cancel (lt_leq_lt_trans (leq_zero_l L) hL) (isinj_nat_add_l L _ _ e1)).
Qed.

Lemma binom_low_lt (b q a : nat) (hq : forall i, nat_choose b i < q)
  : binom_low b q a < nat_pow q a.
Proof.
  induction a as [|a IH]; [exact (leq_refl 1) |].
  exact (digit_bound IH (hq a)).
Qed.

(** [C(b, a)] is the digit at [qᵃ] of [(1 + q)ᵇ], [q = 2ᵇ⁺¹]. *)
Lemma binom_digit (b a : nat)
  : {L : nat & {h : nat & prod (L < nat_pow (nat_pow 2 (S b)) a)
      (nat_pow (1 + nat_pow 2 (S b)) b = L + nat_choose b a * nat_pow (nat_pow 2 (S b)) a
        + h * (nat_pow 2 (S b) * nat_pow (nat_pow 2 (S b)) a))}}.
Proof.
  destruct (binom_expand b (nat_pow 2 (S b)) (S a)) as [h e].
  exact (binom_low b _ a; (h; (binom_low_lt b _ a (nat_choose_lt_pow b), e))).
Qed.

(** * 3. The binomial coefficient is Diophantine *)

(** [c = C(b, a)] through the digit of [(1 + q)ᵇ], with [Q = qᵃ]. *)
Definition choose_rel (b a c : nat) : Type
  := hexists (fun q => hexists (fun Q => hexists (fun L => hexists (fun h =>
       prod (q = nat_pow 2 (1 + b))
       (prod (Q = nat_pow q a)
       (prod (L < Q)
       (prod (c < q)
             (nat_pow (1 + q) b = L + c * Q + h * (q * Q))))))))).

(** [17³ = 4913 = 1 + 3·16 + 19·16²], so [C(3, 1) = 3]. *)
Example choose_rel_example : choose_rel 3 1 3
  := tr (16; tr (16; tr (1; tr (19; (idpath, (idpath, (_, (_, idpath)))))))).

Lemma choose_rel_iff (b a c : nat) : c = nat_choose b a <-> choose_rel b a c.
Proof.
  split.
  - intro e. apply (transport (choose_rel b a) e^).
    destruct (binom_digit b a) as [L [h [hL e']]].
    exact (tr (_; tr (_; tr (L; tr (h; (idpath, (idpath, (hL, (nat_choose_lt_pow b a, e'))))))))).
  - intro r. strip_truncations. destruct r as [q r]. strip_truncations.
    destruct r as [Q r]. strip_truncations. destruct r as [L r]. strip_truncations.
    destruct r as [h [eq [eQ [hL [hc e]]]]]. destruct eq^, eQ^.
    destruct (binom_digit b a) as [L' [h' [hL' e']]].
    exact (digit_unique hL hL' hc (nat_choose_lt_pow b a) (e^ @ e')).
Qed.

(** A [Dfun] for a polynomial with powers. *)
Local Ltac dio_fun_pow :=
  first [ exact (dfun_var _) | exact (dfun_cst _)
        | refine (dfun_add _ _); dio_fun_pow | refine (dfun_mul _ _); dio_fun_pow
        | refine (dfun_pow _ _); dio_fun_pow ].

(** Variables: [c] is [0], [b] is [1], [a] is [2]. *)
Theorem drel_choose : Drel (fun ν => ν 0 = nat_choose (ν 1) (ν 2)).
Proof.
  refine (drel_equiv (fun ν => choose_rel_iff (ν 1) (ν 2) (ν 0)) _).
  unfold choose_rel. dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_pow).
Defined. (* data: the formula is built *)

Theorem dfun_choose {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
  : Dfun (fun ν => nat_choose (f ν) (g ν)).
Proof.
  refine (dfun_bin (fun i j k =>
    df_ren (fun p => match p with 0 => i | 1 => j | _ => k end) drel_choose.1) nat_choose _ hf hg).
  intros i j k ν. exact (iff_compose (df_sem_ren _ drel_choose.1 ν) (drel_choose.2 _)).
Defined. (* data: the formula is built *)

(** * 4. The digit-wise order is Diophantine *)

(** Oddness is decidable, so its truncation can be removed. *)
Lemma nat_cong_two_stable (x : nat) : merely (nat_cong 2 x 1) -> nat_cong 2 x 1.
Proof.
  intro m. destruct (nat_parity x) as [[k e] | [k e]].
  - apply Empty_rec. strip_truncations. refine (nat_cong_two_zero_one _ m).
    refine (0; (k; _)). rewrite e, nat_double_plus. nat_norm.
  - refine (0; (k; _)). rewrite e, nat_double_plus. nat_norm.
Qed.

(** Variables: [a] is [0], [b] is [1]; [a ≼ b] is [C(b, a) ≡ 1 (mod 2)]. *)
Theorem drel_bitle : Drel (fun ν => nat_bitle (ν 0) (ν 1)).
Proof.
  refine (drel_equiv (R := fun ν => merely (nat_cong 2 (nat_choose (ν 1) (ν 0)) 1)) _ _).
  - intro ν. split.
    + intro h. exact (tr (snd (nat_choose_odd_iff _ _) h)).
    + intro m. exact (fst (nat_choose_odd_iff _ _) (nat_cong_two_stable _ m)).
  - exact (drel_cong (dfun_cst 2) (dfun_choose (dfun_var 1) (dfun_var 0)) (dfun_cst 1)).
Defined. (* data: the formula is built *)
