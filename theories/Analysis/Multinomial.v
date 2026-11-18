(** The multinomial coefficient [|α|! / α!] of a multi-index and the
    multinomial theorem [Σ_(|α| = d) (|α|! / α!) x^α = (x_1 + ... + x_n)^d],
    by induction on the number of variables through the binomial
    theorem in the last one. The coefficient is defined by the same
    recursion, [mnom (α', k) = mnom α' · C(|α'| + k, k)], so it is a
    natural number with no division. Since it is at least [1], for
    [y_i ≥ 0] the monomials of degree [d] sum to at most
    [(y_1 + ... + y_n)^d] ([msum_mpow_le]), the bound on each degree
    part that the convergence of [MultiPowerSeries.v] uses.

    Original, following Gantumur, MATH 580 Lecture Notes 2 (2011), (25),
    p. 7, for [α!], and docs/hints/05-analysis.md (Power series (c),
    route step 3).

    Contents:
    1. The coefficient
    2. The multinomial theorem

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc Ring.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Sum Archimedean.
From Quince.Combinatorics Require Import ListSum Binomial BinomialCoefficient.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import MultiIndex.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The coefficient *)

Fixpoint mnom (n : nat) : (Fin n -> nat) -> nat :=
  match n with
  | O => fun _ => 1%nat
  | S n => fun a => (mnom n (fun i => a (inl i))
                    * nat_choose (mdeg (fun i => a (inl i)) + a (inr tt)) (a (inr tt)))%nat
  end.

(** [(1, 1)] has coefficient [2!/(1! 1!) = 2], [(2, 1)] has [3!/(2! 1!) = 3]. *)
Example mnom_one_one
  : mnom 2 (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 1%nat) = 2%nat
  := idpath.

Example mnom_two_one
  : mnom 2 (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat) 1%nat) = 3%nat
  := idpath.

Lemma nat_choose_add_ge_1 (m k : nat) : 1 ≤ INR (nat_choose (m + k) k).
Proof.
  revert m; induction k as [| k IH]; intros m.
  - rewrite nat_choose_zero_r. change (1 ≤ 1 + 0). linarith.
  - rewrite nat_add_succ_r, nat_choose_succ, INR_add.
    pose proof (IH m). pose proof (INR_nonneg (nat_choose (m + k) (S k))). linarith.
Qed.

Lemma mnom_ge_1 (n : nat) (a : Fin n -> nat) : 1 ≤ INR (mnom n a).
Proof.
  induction n as [| n IH].
  - change (1 ≤ 1 + 0). linarith.
  - change (1 ≤ INR (mnom n (fun i => a (inl i))
                     * nat_choose (mdeg (fun i => a (inl i)) + a (inr tt)) (a (inr tt)))%nat).
    rewrite INR_mul_nat.
    pose proof (IH (fun i => a (inl i))).
    pose proof (nat_choose_add_ge_1 (mdeg (fun i => a (inl i))) (a (inr tt))).
    refine (Rle_trans _ (1 * 1) _ _ _); [linarith | ].
    refine (Rle_trans _ (INR (mnom n (fun i => a (inl i))) * 1) _ _ _).
    + apply Rmult_le_compat_r; linarith.
    + apply Rmult_le_compat_l; linarith.
Qed.

(** * 2. The multinomial theorem *)

Lemma msum_multinomial (n d : nat) (x : Fin n -> R)
  : msum n d (fun a => INR (mnom n a) * mpow x a) = pow (sum_fin n x) d.
Proof.
  revert d x; induction n as [| n IH]; intros d x.
  - destruct d; [change ((1 + 0) * 1 = 1); cring_paths | change (0 = 0 * pow 0 d); cring_paths].
  - rewrite msum_succ.
    change (sum_fin (S n) x) with (sum_fin n (fun i => x (inl i)) + x (inr tt)).
    pose proof (@binomial_theorem R _ _ _ _ _ iscommutativemonoid_mult_iscommutativering
                  (x (inr tt)) (sum_fin n (fun i => x (inl i))) d) as B.
    change (Power.npow ?a ?k) with (pow a k) in B.
    rewrite Rplus_comm. refine (_ @ B^).
    change (RangeSum.sum_range ?f (S d)) with (sum_f_R0 f d).
    apply sum_eq; intros k hk. unfold binom_term.
    change (Power.npow ?a ?k) with (pow a k).
    rewrite <- IH, <- INR_of_nat.
    rewrite <- (msum_scal n (d - k) (pow (x (inr tt)) k)), <- msum_scal.
    apply msum_ext; intros a ha.
    change (mnom (S n) (fin_snoc a k)) with (mnom n a * nat_choose (mdeg a + k) k)%nat.
    rewrite ha, (nat_add_sub_l_cancel hk), INR_mul_nat.
    change (mpow x (fin_snoc a k)) with (mpow (fun i => x (inl i)) a * pow (x (inr tt)) k).
    cring_paths.
Qed.

(** The hint's test: [x_1² + 2 x_1 x_2 + x_2² = (x_1 + x_2)²]. *)
Example msum_multinomial_two (x : Fin 2 -> R)
  : msum 2 2 (fun a => INR (mnom 2 a) * mpow x a) = pow (x (inl (inr tt)) + x (inr tt)) 2.
Proof. rewrite msum_multinomial. change (sum_fin 2 x) with (0 + x (inl (inr tt)) + x (inr tt)).
  apply (ap (fun t => pow t 2)). cring_paths. Qed.

(** For [y_i ≥ 0], [Σ_(|α| = d) y^α ≤ (y_1 + ... + y_n)^d]. *)
Lemma msum_mpow_le (n d : nat) (y : Fin n -> R) (hy : forall i, 0 ≤ y i)
  : msum n d (mpow y) ≤ pow (sum_fin n y) d.
Proof.
  rewrite <- msum_multinomial. apply msum_le; intros a.
  pose proof (mnom_ge_1 n a). pose proof (mpow_nonneg y a hy).
  refine (Rle_trans _ (1 * mpow y a) _ _ _); [linarith | apply Rmult_le_compat_r; assumption].
Qed.

End Classical.
