(** Finite hypothesis classes are PAC learnable in the realizable case:
    with probability at least [1 - δ] over an i.i.d. sample of size
    [m ≥ ln (|H|/δ) / ε], every hypothesis consistent with the sample,
    and so every ERM output, has risk at most [ε].

    Original, following Shalev-Shwartz and Ben-David, *Understanding
    Machine Learning* (2014), authors' online copy, section 2.3.1,
    pp. 38-41: the union bound over misleading samples, eqs. (2.7)-(2.9)
    and Corollary 2.3 (read on the rendered pp. 40-41). The route is
    docs/hints/20-learning.md.

    A sample is a sequence [z k : X -> Z] with [IndependentSeq] and
    [IdenticalLaws]; [Z] holds instances with their labels, or the
    instances alone under a labelling function. Hypotheses [0, ..., n]
    are given by their error sets [err i ⊆ Z], where [h_i] mislabels, so
    the risk [L(h_i)] is [P (z 0 ∈ err i)] and [h_i] has empirical risk
    [0] on the first [m] points when none of them lies in [err i]. The
    theorems give the exceptional set [B] of samples explicitly and bound
    the risk off [B]. This way the ERM rule need not be measurable, the
    issue Tassarotti et al. (CPP 2021) discuss. An ERM rule is any choice
    [erm x ≤ n] that is consistent whenever a hypothesis is; under
    realizability some hypothesis is consistent almost surely.

    Contents:
    1. Risk and consistency
    2. Misleading samples
    3. The sample complexity bound
    4. Empirical risk minimisation

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations HPropLattice Subsets RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Analysis Require Import Exp Ln ProductDivergent SquareSums.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap FiniteMeasure.
From Quince.Probability Require Import ProbabilityMeasure FiniteSelection UnionBound
  Independence IndependentSample.

Local Open Scope hierarchy_scope.

Section Realizable.

  Context {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
    (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (err : nat -> Z -> HProp) (merr : forall i, is_measurable (err i)).

  (** * 1. Risk and consistency *)

  (** The risk of hypothesis [i]: the probability that it mislabels a
      draw. *)
  Definition true_risk (i : nat) : R := P (preimage (z 0%nat) (err i)).

  (** Hypothesis [i] labels the first [m] points correctly. *)
  Definition consistent `{ua : Univalence} (i m : nat) : X -> HProp
    := sel_inter (fun k => preimage (z k) (complement (err i))) (fun _ => true) m.

  (** Every hypothesis is consistent with the empty sample. *)
  Example consistent_zero `{ua : Univalence} (i : nat) (x : X) : consistent i 0 x := tt.

  (** A hypothesis that never errs has risk [0]. *)
  Example true_risk_bot `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (i : nat) (e : err i = ⊥) : true_risk i = 0.
  Proof. unfold true_risk. rewrite e. exact (measure_bot (mu := P)). Qed.

  Lemma measurable_consistent `{lem : ExcludedMiddle} `{ua : Univalence}
      (i m : nat) : is_measurable (consistent i m).
  Proof.
    exact (measurable_sel_inter _ (fun k => mz k _ (measurable_compl _ (merr i))) _ m).
  Qed.

  Lemma true_risk_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (i : nat) : true_risk i ≤ 1.
  Proof. exact (prob_le_one P _ (mz 0%nat _ (merr i))). Qed.

  (** Eq. (2.8): consistency on [m] points has probability
      [(1 - L(h_i))^m]. *)
  Lemma prob_consistent `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (i m : nat)
    : P (consistent i m) = prod_range (fun _ => 1 - true_risk i) m.
  Proof.
    unfold consistent.
    rewrite (prob_sample_all P z hi hl _ (measurable_compl _ (merr i)) m).
    assert (e : P (preimage (z 0%nat) (complement (err i))) = 1 - true_risk i)
      by exact (prob_compl P (preimage (z 0%nat) (err i)) (mz 0%nat _ (merr i))).
    rewrite e. reflexivity.
  Qed.

  (** Eq. (2.9), with [1 - L ≤ e^{-L}]. *)
  Lemma prob_consistent_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (i m : nat)
    : P (consistent i m) ≤ exp (- (INR m * true_risk i)).
  Proof.
    rewrite prob_consistent.
    pose proof (prod_one_minus_le_exp (fun _ => true_risk i) (fun _ => true_risk_le_one i) m)
      as h.
    rewrite sum_range_const, <- INR_of_nat in h. exact h.
  Qed.

  (** A hypothesis of risk [0] is consistent with almost every sample. *)
  Lemma prob_consistent_realizable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (i : nat) (h0 : true_risk i = 0) (m : nat)
    : P (consistent i m) = 1.
  Proof.
    rewrite prob_consistent, h0.
    induction m as [| m IH].
    - reflexivity.
    - change (prod_range (fun _ => 1 - 0) m * (1 - 0) = 1). rewrite IH. cring_paths.
  Qed.

  (** * 2. Misleading samples *)

  (** The sample misleads about hypothesis [i] when [i] has risk above
      [ε] and is consistent with it. *)
  Definition misleading `{ua : Univalence} (eps : R) (i m : nat) : X -> HProp
    := fun x => Build_HProp (eps < true_risk i) ⊓ consistent i m x.

  (** The empty sample misleads about every hypothesis of risk above
      [ε]. *)
  Example misleading_zero `{ua : Univalence} (eps : R) (i : nat) (h : eps < true_risk i) (x : X)
    : misleading eps i 0 x := (h, tt).

  Lemma measurable_misleading `{lem : ExcludedMiddle} `{ua : Univalence}
      (eps : R) (i m : nat) : is_measurable (misleading eps i m).
  Proof.
    destruct (LEM (eps < true_risk i) _) as [h | h].
    - exact (measurable_ext (consistent i m) _ (fun x c => (h, c)) (fun x c => snd c)
               (measurable_consistent i m)).
    - exact (measurable_ext ⊥ _ (fun x c => Empty_rec c) (fun x c => h (fst c))
               measurable_bot).
  Qed.

  Lemma prob_misleading_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (eps : R) (i m : nat)
    : P (misleading eps i m) ≤ exp (- (INR m * eps)).
  Proof.
    destruct (LEM (eps < true_risk i) _) as [h | h].
    - rewrite (measure_ext P (misleading eps i m) (consistent i m)
                 (fun x c => snd c) (fun x c => (h, c))).
      refine (Rle_trans _ _ _ (prob_consistent_le i m) _).
      apply exp_le. apply Ropp_le_contravar.
      exact (Rmult_le_compat_l _ _ _ (INR_nonneg m) (Rlt_le_incl _ _ h)).
    - rewrite (measure_ext P (misleading eps i m) ⊥
                 (fun x c => h (fst c)) (fun x c => Empty_rec c)).
      rewrite (measure_bot (mu := P)).
      exact (Rlt_le_incl _ _ (exp_pos _)).
  Qed.

  (** * 3. The sample complexity bound *)

  (** Eq. (2.7) with (2.9): outside a set of probability at most
      [(n + 1) e^{-εm}], every hypothesis among [0, ..., n] consistent
      with the sample has risk at most [ε]. *)
  Theorem realizable_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (n m : nat) (eps : R)
    : {B : X -> HProp & prod (is_measurable B)
        (prod (P B ≤ INR (S n) * exp (- (INR m * eps)))
          (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x -> consistent i m x
           -> true_risk i ≤ eps))}.
  Proof.
    exists (union_upto (fun i => misleading eps i m) n). refine (_, (_, _)).
    - exact (measurable_union_upto _ (fun i => measurable_misleading eps i m) n).
    - refine (Rle_trans _ _ _ (prob_union_upto_le P _ (fun i => measurable_misleading eps i m) n) _).
      exact (sum_range_le_const _ _ (fun i => prob_misleading_le eps i m) (S n)).
    - intros x i hin nb hc. destruct (Rle_lt_dec (true_risk i) eps) as [hle | hlt].
      1: exact hle.
      apply Empty_rec, nb. apply (union_upto_mono _ i n hin). apply subset_union_upto_in. exact (hlt, hc).
  Qed.

  (** Corollary 2.3: [m ≥ ln ((n + 1)/δ) / ε] makes the exceptional
      set's probability at most [δ]. *)
  Corollary realizable_sample_complexity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (n m : nat) (eps delta : R) (he : 0 < eps)
    (hd : 0 < delta) (hm : ln (INR (S n) / delta) / eps ≤ INR m)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x -> consistent i m x
         -> true_risk i ≤ eps))}.
  Proof.
    destruct (realizable_finite n m eps) as [B [mB [hB hc]]].
    exists B. refine (mB, (Rle_trans _ _ _ hB _, hc)).
    pose proof (INR_S_pos n) as hN.
    set (N := INR n.+1) in *.
    assert (hc0 : 0 < N / delta) by exact (Rdiv_pos _ _ hN hd).
    assert (h1 : ln (N / delta) ≤ INR m * eps).
    { assert (e : ln (N / delta) = ln (N / delta) / eps * eps)
        by (cfield_paths; repeat split; positivity).
      rewrite e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ he) hm). }
    assert (h2 : exp (- (INR m * eps)) ≤ / (N / delta)).
    { rewrite <- (exp_ln _ hc0), <- exp_Ropp. exact (exp_le _ _ (Ropp_le_contravar _ _ h1)). }
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN) h2) _).
    assert (e : N * / (N / delta) = delta)
      by (cfield_paths; split; apply Rlt_neq; assumption).
    rewrite e. exact (Rle_refl _).
  Qed.

  (** * 4. Empirical risk minimisation *)

  (** Corollary 2.3 for an ERM rule. When hypothesis [i*] among
      [0, ..., n] has risk [0], an ERM rule [erm], which picks a
      hypothesis consistent with the sample whenever one of
      [0, ..., n] is, outputs a hypothesis of risk at most [ε] off a
      measurable set of probability at most [δ]. *)
  Theorem erm_realizable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (n m : nat) (eps delta : R) (he : 0 < eps) (hd : 0 < delta)
    (hm : ln (INR (S n) / delta) / eps ≤ INR m)
    (istar : nat) (hstar : (istar <= n)%nat) (h0 : true_risk istar = 0)
    (erm : X -> nat) (herm_le : forall x, (erm x <= n)%nat)
    (herm : forall (x : X) (j : nat), (j <= n)%nat -> consistent j m x
            -> consistent (erm x) m x)
    : {B : X -> HProp & prod (is_measurable B)
        (prod (P B ≤ delta) (forall x : X, ~ B x -> true_risk (erm x) ≤ eps))}.
  Proof.
    destruct (realizable_sample_complexity n m eps delta he hd hm) as [B [mB [hB hc]]].
    pose proof (measurable_compl _ (measurable_consistent istar m)) as mC.
    exists (B ⊔ complement (consistent istar m)). refine (_, (_, _)).
    - exact (measurable_join _ _ mB mC).
    - refine (Rle_trans _ _ _ (prob_join_le P _ _ mB mC) _).
      rewrite (prob_compl P _ (measurable_consistent istar m)),
        (prob_consistent_realizable istar h0 m).
      assert (e : P B + (1 - 1) = P B) by cring_paths. rewrite e. exact hB.
    - intros x nb.
      destruct (LEM (consistent istar m x) _) as [hs | hs].
      + exact (hc x (erm x) (herm_le x) (fun b => nb (tr (inl b)))
                 (herm x istar hstar hs)).
      + apply Empty_rec, nb. exact (tr (inr hs)).
  Qed.

End Realizable.
