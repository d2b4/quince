(** The binomial expansion in several variables. With
    [C(α, β) = Π_i C(α_i, β_i)] ([mchoose]) and the terms
    [C(α, β) c^(α - β) h^β] ([mbinom]),
    [(c + h)^α = Σ_(e ≤ E) Σ_(|β| = e) C(α, β) c^(α - β) h^β] for every
    [E ≥ |α|] ([mpow_plus_expand]), one binomial theorem per
    coordinate; the terms of degree [e > |α|] sum to [0]
    ([msum_mbinom_high]); and for [c, h ≥ 0] each term is at most
    [(c + h)^α] ([mbinom_le]).

    Original, written in docs/hints/05-analysis.md, Power series (e),
    route step 2 and lemma 2 ([mchoose], the expansion of
    [(c + h)^α]); in one variable it is the identity under the proof of
    T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy-Kovalevskaya
    theorem (2011), Lemma 4, pp. 2–3.

    Contents:
    1. One variable
    2. Several variables

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc Ring RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Sum Archimedean.
From Quince.Combinatorics Require Import ListSum Binomial BinomialCoefficient.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import MultiIndex MultiMajorant TriSeries.
Local Open Scope hierarchy_scope.

(** * 1. One variable *)

(** [(x + y)^a = Σ_(k ≤ a) C(a, k) x^(a - k) y^k]. *)
Lemma pow_plus_expand `{ua : Univalence} (x y : R) (a : nat)
  : pow (x + y) a = sum_f_R0 (fun k => INR (nat_choose a k) * pow x (a - k) * pow y k) a.
Proof.
  pose proof (@binomial_theorem R _ _ _ _ _ iscommutativemonoid_mult_iscommutativering y x a) as B.
  change (Power.npow ?u ?k) with (pow u k) in B.
  rewrite Rplus_comm. refine (B @ _).
  change (RangeSum.sum_range ?f (S a)) with (sum_f_R0 f a).
  apply sum_eq; intros k _. unfold binom_term.
  change (Power.npow ?u ?k) with (pow u k). rewrite <- INR_of_nat. cring_paths.
Qed.

Lemma pow_plus_expand_long `{ua : Univalence} (x y : R) (a E : nat) (hE : (a <= E)%nat)
  : sum_f_R0 (fun k => INR (nat_choose a k) * pow x (a - k) * pow y k) E = pow (x + y) a.
Proof.
  rewrite (pow_plus_expand x y a). apply sum_f_R0_extend; [exact hE |].
  intros k l. rewrite (nat_choose_lt a k l). change (INR 0) with 0. cring_paths.
Qed.

(** One term of the expansion is at most the whole, for [x, y ≥ 0]. *)
Lemma binom_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (a k : nat)
  : INR (nat_choose a k) * pow x (a - k) * pow y k ≤ pow (x + y) a.
Proof.
  destruct (dec (a < k)%nat) as [l | nl].
  - rewrite (nat_choose_lt a k l). change (INR 0) with 0.
    pose proof (pow_le (x + y) a (Rplus_le_0_compat _ _ hx hy)). linarith.
  - rewrite (pow_plus_expand x y a).
    refine (sum_f_R0_term_le (fun k => INR (nat_choose a k) * pow x (a - k) * pow y k) _ a k
              (fst geq_iff_not_lt nl)).
    intros j. apply Rmult_le_pos; [apply Rmult_le_pos; [apply INR_nonneg | apply pow_le, hx]
                                  | apply pow_le, hy].
Qed.

(** * 2. Several variables *)

Definition mchoose {n : nat} (α β : Fin n -> nat) : R
  := prod_fin n (fun i => INR (nat_choose (α i) (β i))).

(** [C((2), (1)) = 2], after the empty product [1]. *)
Example mchoose_one
  : mchoose (n := 1) (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat)
                     (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat)
    = 1 * INR 2
  := idpath.

Definition mbinom {n : nat} (c h : Fin n -> R) (α β : Fin n -> nat) : R
  := mchoose α β * mpow c (fun i => (α i - β i)%nat) * mpow h β.

Example mbinom_one (c h : Fin 1 -> R)
  : mbinom c h (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat)
               (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat)
    = (1 * INR 2) * (1 * pow (c (inr tt)) 1) * (1 * pow (h (inr tt)) 1)
  := idpath.

Lemma mbinom_succ `{ua : Univalence} {n : nat} (c h : Fin (S n) -> R) (α β : Fin (S n) -> nat)
  : mbinom c h α β
    = mbinom (fun i => c (inl i)) (fun i => h (inl i)) (fun i => α (inl i)) (fun i => β (inl i))
      * (INR (nat_choose (α (inr tt)) (β (inr tt))) * pow (c (inr tt)) (α (inr tt) - β (inr tt))
         * pow (h (inr tt)) (β (inr tt))).
Proof.
  unfold mbinom, mchoose. rewrite !mpow_succ.
  change (prod_fin (S n) ?f) with (prod_fin n (fun i => f (inl i)) * f (inr tt)).
  cbn beta. cring_paths.
Qed.

Lemma mbinom_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} : forall (c h : Fin n -> R), (forall i, 0 ≤ c i)
  -> (forall i, 0 ≤ h i) -> forall (α β : Fin n -> nat), 0 ≤ mbinom c h α β.
Proof.
  induction n as [| n IH]; intros c h hc hh α β.
  - change (0 ≤ 1 * 1 * 1). linarith.
  - rewrite mbinom_succ.
    apply Rmult_le_pos; [apply IH; intros; [apply hc | apply hh] |].
    apply Rmult_le_pos; [apply Rmult_le_pos; [apply INR_nonneg | apply pow_le, hc]
                        | apply pow_le, hh].
Qed.

(** Each term is at most [(c + h)^α], for [c, h ≥ 0]. *)
Lemma mbinom_le `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} : forall (c h : Fin n -> R), (forall i, 0 ≤ c i)
  -> (forall i, 0 ≤ h i) -> forall (α β : Fin n -> nat),
  mbinom c h α β ≤ mpow (fun i => c i + h i) α.
Proof.
  induction n as [| n IH]; intros c h hc hh α β.
  - change (1 * 1 * 1 ≤ 1). linarith.
  - rewrite mbinom_succ, mpow_succ.
    pose proof (IH _ _ (fun i => hc (inl i)) (fun i => hh (inl i)) (fun i => α (inl i))
                  (fun i => β (inl i))) as I1.
    pose proof (binom_term_le _ _ (hc (inr tt)) (hh (inr tt)) (α (inr tt)) (β (inr tt))) as I2.
    pose proof (mbinom_nonneg _ _ (fun i => hc (inl i)) (fun i => hh (inl i))
                  (fun i => α (inl i)) (fun i => β (inl i))) as N1.
    assert (N2 : 0 ≤ INR (nat_choose (α (inr tt)) (β (inr tt)))
                     * pow (c (inr tt)) (α (inr tt) - β (inr tt)) * pow (h (inr tt)) (β (inr tt))).
    { apply Rmult_le_pos; [apply Rmult_le_pos; [apply INR_nonneg | apply pow_le, hc]
                          | apply pow_le, hh]. }
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ N2 I1) _).
    apply Rmult_le_compat_l; [| exact I2].
    apply mpow_nonneg; intros i. exact (Rplus_le_0_compat _ _ (hc _) (hh _)).
Qed.

(** [(c + h)^α], summed by the degree of [β] up to any [E ≥ |α|]. *)
Theorem mpow_plus_expand `{ua : Univalence}
  (n : nat) : forall (c h : Fin n -> R) (α : Fin n -> nat) (E : nat),
  (mdeg α <= E)%nat
  -> sum_f_R0 (fun e => msum n e (mbinom c h α)) E = mpow (fun i => c i + h i) α.
Proof.
  induction n as [| n IH]; intros c h α E hE.
  - clear hE. induction E as [| E IH].
    + change (0 + 1 * 1 * 1 = 1). cring_paths.
    + rewrite tech5, IH. change (1 + 0 = 1). cring_paths.
  - transitivity (sum_f_R0 (fun k => sum_f_R0 (fun l => msum n l (fun β =>
                    mbinom c h α (fin_snoc β k))) (E - k)) E).
    { rewrite <- sum_tri. apply sum_eq; intros e _. apply msum_succ. }
    transitivity (sum_f_R0 (fun k => mpow (fun i => c (inl i) + h (inl i)) (fun i => α (inl i))
                    * (INR (nat_choose (α (inr tt)) k) * pow (c (inr tt)) (α (inr tt) - k)
                       * pow (h (inr tt)) k)) E).
    + apply sum_eq; intros k hk.
      transitivity (sum_f_R0 (fun l => msum n l (mbinom (fun i => c (inl i)) (fun i => h (inl i))
                      (fun i => α (inl i)))) (E - k)
                    * (INR (nat_choose (α (inr tt)) k) * pow (c (inr tt)) (α (inr tt) - k)
                       * pow (h (inr tt)) k)).
      * rewrite Rmult_comm, scal_sum. apply sum_eq; intros l _.
        rewrite Rmult_comm, <- msum_scal. apply msum_ext; intros β _.
        exact (mbinom_succ c h α (fin_snoc β k) @ Rmult_comm _ _).
      * destruct (dec (α (inr tt) < k)%nat) as [lt | nlt].
        -- rewrite (nat_choose_lt _ _ lt). change (INR 0) with 0. cring_paths.
        -- rewrite IH; [reflexivity |]. apply leq_moveL_nV.
           refine (leq_trans (nat_add_l_monotone _ (fst geq_iff_not_lt nlt)) hE).
    + rewrite sum_f_R0_scal, mpow_succ. apply ap.
      apply pow_plus_expand_long.
      exact (leq_trans (leq_add_l _ _) hE).
Qed.

(** The terms of degree [e > |α|] sum to [0]. *)
Lemma msum_mbinom_high `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (c h : Fin n -> R) (α : Fin n -> nat) (e : nat)
  (he : (mdeg α < e)%nat)
  : msum n e (mbinom c h α) = 0.
Proof.
  destruct e as [| e]; [destruct (not_lt_zero_r _ he) |].
  pose proof (mpow_plus_expand n c h α (S e) (leq_trans (leq_succ_r (leq_refl _)) he)) as E1.
  pose proof (mpow_plus_expand n c h α e (leq_pred' he)) as E2.
  rewrite tech5, E2 in E1. linarith.
Qed.
