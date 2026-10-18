(** The binomial distribution: the real binomial coefficient [C n k],
    the mass function C(n, k) p^k (1 - p)^(n - k) on {0, ..., n}, its
    sum by the binomial theorem, its non-negativity, the absorption
    identity (k + 1) C(n + 1, k + 1) = (n + 1) C(n, k), the mean n p,
    the factorial moment E[X (X - 1)] = n (n - 1) p^2 and the variance
    n p (1 - p).

    Source: StatProofBook, definitions shared by the binomial proofs in
    this directory (P97, P23, P302); no single page. [C] is the
    kernel's [nat_choose] cast to the reals rather than a quotient of
    factorials, so absorption follows from Pascal's rule by induction.
    Layer: StatsBook.
    Dependencies: Hierarchy/Ring, Field, RangeSum, Power;
    Combinatorics/Binomial;
    Reals/Axioms, Ring, Order, Inequalities, Sum, Pow;
    StatsBook/StatsLibPMF.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Nat.Binomial.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing RangeSum
  Power.
From Quince.Combinatorics Require Import Binomial.
From Quince.Reals Require Import Axioms Ring Order Inequalities Sum Pow.
From Quince.StatsBook Require Import StatsLibPMF.
Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.
#[local] Instance iscommutativemonoid_mult_R : IsCommutativeMonoid (A := R) mult one
  := iscommutativemonoid_mult_iscommutativering.

(** * 1. The real binomial coefficient *)

Definition C (n k : nat) : R := INR (nat_choose n k).

Example C_4_2 : C 4 2 = INR 6 := idpath.

Lemma INR_plus (a b : nat) : INR (a + b) = INR a + INR b.
Proof.
  induction a as [| a IH]; [change (INR b = 0 + INR b); ring_paths |].
  change (1 + INR (a + b) = (1 + INR a) + INR b). rewrite IH. ring_paths.
Qed.

Lemma C_zero_r (n : nat) : C n 0 = 1.
Proof. change (1 + 0 = (1 : R)). ring_paths. Qed.

Lemma C_zero_l (k : nat) : C 0 (S k) = 0.
Proof. reflexivity. Qed.

Lemma C_one_r (n : nat) : C n 1 = INR n.
Proof. exact (ap INR (nat_choose_one_r n)). Qed.

(** Pascal's rule. *)
Lemma C_succ (n k : nat) : C (S n) (S k) = C n k + C n (S k).
Proof. exact (INR_plus (nat_choose n k) (nat_choose n (S k))). Qed.

(** The absorption identity. *)
Lemma absorption (m j : nat) : INR (S j) * C (S m) (S j) = INR (S m) * C m j.
Proof.
  revert j. induction m as [| m IH]; intros [| j].
  - rewrite C_succ, C_zero_r, C_zero_l. ring_paths.
  - rewrite C_succ, !C_zero_l. ring_paths.
  - rewrite C_one_r, C_zero_r. cbn [INR]. ring_paths.
  - rewrite (C_succ (S m) (S j)).
    transitivity (C (S m) (S j) + INR (S j) * C (S m) (S j)
                  + INR (S (S j)) * C (S m) (S (S j))).
    { change (INR (S (S j))) with (1 + INR (S j)). ring_paths. }
    rewrite (IH j), (IH (S j)), (C_succ m j).
    change (INR (S (S m))) with (1 + INR (S m)). ring_paths.
Qed.

(** * 2. The mass function *)

Definition bin_pmf (n : nat) (p : R) (k : nat) : R
  := C n k * pow p k * pow (1 - p) (n - k)%nat.

Example bin_pmf_unfold (n k : nat) (p : R)
  : bin_pmf n p k = C n k * pow p k * pow (1 - p) (n - k)%nat := idpath.

Lemma bin_pmf_sum_1 (n : nat) (p : R) : sum_f_R0 (bin_pmf n p) n = 1.
Proof.
  refine (sum_eq _ (binom_term p (1 - p)%hierarchy n) n (fun k _ => _) @ _).
  - unfold bin_pmf, binom_term, C, pow. rewrite INR_of_nat. ring_paths.
  - refine ((binomial_theorem p (1 - p)%hierarchy n)^ @ _).
    refine (ap (fun w => npow w n) (_ : (p + (1 - p) = 1)%hierarchy) @ pow_1_l n). ring_paths.
Qed.

Lemma bin_pmf_nonneg (n : nat) (p : R) (k : nat)
  : 0 ≤ p -> 0 ≤ 1 - p -> 0 ≤ bin_pmf n p k.
Proof.
  intros Hp Hq. unfold bin_pmf.
  exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (INR_nonneg _) (pow_le p k Hp)) (pow_le _ _ Hq)).
Qed.

(** * 3. Mean, factorial moment, variance *)

Lemma bin_mean (n : nat) (p : R) : E_disc (bin_pmf n p) n (fun i => INR i) = INR n * p.
Proof.
  destruct n as [| m].
  { change (0 + 0 * bin_pmf 0 p 0 = 0 * p). ring_paths. }
  unfold E_disc. rewrite (decomp_sum _ (S m) ltac:(exact _)).
  assert (Hterm : forall i, (i <= m)%nat ->
    INR (S i) * bin_pmf (S m) p (S i) = INR (S m) * p * bin_pmf m p i).
  { intros i _. unfold bin_pmf. rewrite pow_S.
    change (S m - S i)%nat with (m - i)%nat.
    transitivity ((INR (S i) * C (S m) (S i)) * p * (pow p i * pow (1 - p) (m - i)%nat));
      [ring_paths |].
    rewrite (absorption m i). ring_paths. }
  rewrite (sum_eq _ _ m Hterm), sum_f_R0_scal, bin_pmf_sum_1.
  change (0 * bin_pmf (S m) p 0 + INR (S m) * p * 1 = INR (S m) * p). ring_paths.
Qed.

Lemma bin_EXX1 (n : nat) (p : R)
  : E_disc (bin_pmf n p) n (fun i => INR i * (INR i - 1)) = INR n * (INR n - 1) * p * p.
Proof.
  destruct n as [| [| m]].
  { change (0 + 0 * (0 - 1) * bin_pmf 0 p 0 = 0 * (0 - 1) * p * p). ring_paths. }
  { change ((0 + 0 * (0 - 1) * bin_pmf 1 p 0) + (1 + 0) * ((1 + 0) - 1) * bin_pmf 1 p 1
            = (1 + 0) * ((1 + 0) - 1) * p * p). ring_paths. }
  unfold E_disc. rewrite (decomp_sum _ (S (S m)) ltac:(exact _)).
  rewrite (decomp_sum _ (S m) ltac:(exact _)).
  assert (Hterm : forall i, (i <= m)%nat ->
    INR (S (S i)) * (INR (S (S i)) - 1) * bin_pmf (S (S m)) p (S (S i))
    = INR (S (S m)) * INR (S m) * p * p * bin_pmf m p i).
  { intros i _. unfold bin_pmf. rewrite !pow_S.
    change (S (S m) - S (S i))%nat with (m - i)%nat.
    pose proof (absorption (S m) (S i)) as Ha1.
    pose proof (absorption m i) as Ha2.
    change (INR (S (S i)) - 1) with (1 + INR (S i) - 1).
    transitivity ((INR (S (S i)) * C (S (S m)) (S (S i))) * INR (S i) * (p * p)
                  * (pow p i * pow (1 - p) (m - i)%nat)).
    { change (INR (S (S i))) with (1 + INR (S i)). ring_paths. }
    rewrite Ha1.
    transitivity (INR (S (S m)) * (INR (S i) * C (S m) (S i)) * (p * p)
                  * (pow p i * pow (1 - p) (m - i)%nat)); [ring_paths |].
    rewrite Ha2. ring_paths. }
  rewrite (sum_eq _ _ m Hterm), sum_f_R0_scal, bin_pmf_sum_1.
  change (0 * (0 - 1) * bin_pmf (S (S m)) p 0
          + ((1 + 0) * ((1 + 0) - 1) * bin_pmf (S (S m)) p 1
             + INR (S (S m)) * INR (S m) * p * p * 1)
          = INR (S (S m)) * (INR (S (S m)) - 1) * p * p).
  change (INR (S (S m))) with (1 + INR (S m)). ring_paths.
Qed.

Lemma bin_var (n : nat) (p : R) : Var_disc (bin_pmf n p) n = INR n * p * (1 - p).
Proof.
  unfold Var_disc.
  assert (Hsplit : E_disc (bin_pmf n p) n (fun i => INR i * INR i)
                   = E_disc (bin_pmf n p) n (fun i => INR i * (INR i - 1))
                     + E_disc (bin_pmf n p) n (fun i => INR i)).
  { rewrite <- E_disc_add. apply E_disc_ext. intros i _. ring_paths. }
  rewrite Hsplit, bin_EXX1, bin_mean. ring_paths.
Qed.
