(** Finite hypothesis classes are agnostically PAC learnable: for a
    loss with values in [[0, 1]], with high probability the empirical
    risk of every hypothesis is within [ε] of its risk (uniform
    convergence), and then every ERM output has risk within [2 ε] of the
    best in the class.

    Original, following Shalev-Shwartz and Ben-David, *Understanding
    Machine Learning* (2014), authors' online copy, chapter 4, pp. 54-57:
    Definition 4.1 (an [ε]-representative sample), Lemma 4.2 (ERM on an
    [ε/2]-representative sample), the union bound with Hoeffding's
    inequality (eq. (4.2)) and Corollary 4.6 (read on the rendered
    pp. 54 and 57). The probabilistic content is
    [Hoeffding.hoeffding_union]; the route is docs/hints/20-learning.md.

    The sample is that of [FiniteRealizable]; hypotheses [0, ..., n]
    are given by their losses [loss i : Z -> [0, 1]]. As there, the
    theorems give the exceptional set of samples explicitly, so no ERM
    rule needs to be measurable.

    Contents:
    1. Risk and empirical risk
    2. Uniform convergence
    3. Empirical risk minimisation
    4. Sample complexity

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  MarkovIntegral SubGaussian Hoeffding IndependentSample.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** If [ln (2 N / δ) ≤ a], then [N · 2 e^{-a} ≤ δ]: the step from a
    union bound to a sample size. *)
Lemma union_bound_le_delta `{lem : ExcludedMiddle} `{ua : Univalence}
    (N delta a : R) (hN : 0 < N) (hd : 0 < delta)
  (h : ln ((1 + 1) * N / delta) ≤ a)
  : N * ((1 + 1) * exp (- a)) ≤ delta.
Proof.
  pose proof Rlt_0_2 as h2.
  assert (hc : 0 < (1 + 1) * N / delta)
    by exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ h2 hN) hd).
  assert (he : exp (- a) ≤ / ((1 + 1) * N / delta)).
  { rewrite <- (exp_ln _ hc), <- exp_Ropp. exact (exp_le _ _ (Ropp_le_contravar _ _ h)). }
  refine (Rle_trans _ _ _
            (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN)
               (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h2) he)) _).
  assert (e : N * ((1 + 1) * / ((1 + 1) * N / delta)) = delta)
    by (cfield_paths; repeat split; apply Rlt_neq; assumption).
  rewrite e. exact (Rle_refl _).
Qed.

Section Agnostic.

  Context {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
    (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)).

  (** * 1. Risk and empirical risk *)

  (** The risk [L_D(h_i)], the expected loss on a draw. *)
  Definition risk `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : R := expectation P (fun x => loss i (z 0%nat x)).

  (** The total loss on the first [m] points. *)
  Definition emp_sum (i m : nat) (x : X) : R := sum_range (fun k => loss i (z k x)) m.

  (** The empirical risk [L_S(h_i)] on the first [m] points. *)
  Definition emp_risk `{lem : ExcludedMiddle} `{ua : Univalence}
      (i m : nat) (x : X) : R := emp_sum i m x / INR m.

  Example emp_sum_one (i : nat) (x : X) : emp_sum i 1 x = 0 + loss i (z 0%nat x)
    := idpath.

  Lemma centred_sum_loss `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (i m : nat) (x : X)
    : centred_sum P (fun k x => loss i (z k x)) m x = emp_sum i m x - INR m * risk i.
  Proof.
    unfold centred_sum, emp_sum.
    transitivity (sum_range (fun k => loss i (z k x) - risk i) m).
    - apply ap011; [| reflexivity]. apply path_forall. intros k.
      unfold risk. rewrite (expectation_identical P z mz hl (loss i) (mloss i) k).
      reflexivity.
    - rewrite sum_range_minus_const, <- INR_of_nat. reflexivity.
  Qed.

  (** * 2. Uniform convergence *)

  (** Eq. (4.2) with the union bound: outside a set of probability at
      most [(n + 1) · 2 e^{-2 m ε²}], the sample is [ε]-representative
      for hypotheses [0, ..., n] (Definition 4.1, strictly). *)
  Theorem uniform_convergence_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      (n m : nat) (hm : (0 < m)%nat) (eps : R) (he : 0 ≤ eps)
    : {B : X -> HProp & prod (is_measurable B)
        (prod (P B ≤ INR (S n) * ((1 + 1) * exp (- ((1 + 1) * (INR m * (eps * eps))))))
          (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x
           -> Rabs (emp_risk i m x - risk i) < eps))}.
  Proof.
    pose proof (INR_pos m hm) as hm0.
    pose (F := fun i k x => loss i (z k x)).
    assert (mF : forall i k, IsMeasurableMap (F i k))
      by (intros i k; pose proof (mz k); pose proof (mloss i);
          exact (measurable_compose (z k) (loss i))).
    assert (iF : forall i, IndependentRVSeq P (F i))
      by (intros i; exact (independent_seq_real P z hi (fun _ => loss i) (fun _ => mloss i))).
    assert (w : hoeffding_width (fun _ => 0) (fun _ => 1) m = INR m).
    { unfold hoeffding_width.
      transitivity (sum_range (fun _ : nat => 1) m).
      - apply ap011; [| reflexivity]. apply path_forall. intros k. cring_paths.
      - rewrite sum_range_const, <- INR_of_nat. cring_paths. }
    assert (hw : 0 < hoeffding_width (fun _ => 0) (fun _ => 1) m) by (rewrite w; exact hm0).
    assert (ht : 0 ≤ INR m * eps) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hm0) he).
    pose (U := fun i => abs_ge_event (centred_sum P (F i) m) (INR m * eps)).
    exists (union_upto U n). refine (_, (_, _)).
    - apply measurable_union_upto. intros i.
      pose proof (measurable_centred_sum P (F i) (mF i) m).
      exact (measurable_ge_event (fun x => Rabs (centred_sum P (F i) m x)) _).
    - refine (Rle_trans _ _ _ (hoeffding_union P F mF iF (fun _ => 0) (fun _ => 1)
                (fun _ => Rlt_0_1) (fun i k x => hloss i (z k x)) m hw _ ht n) _).
      rewrite w.
      assert (e : - ((1 + 1) * (INR m * eps * (INR m * eps))) / INR m
                  = - ((1 + 1) * (INR m * (eps * eps))))
        by (cfield_paths; apply Rlt_neq; exact hm0).
      rewrite e. exact (Rle_refl _).
    - intros x i hin nb.
      destruct (Rle_lt_dec (INR m * eps) (Rabs (centred_sum P (F i) m x))) as [hle | hlt].
      + apply Empty_rec, nb. apply (union_upto_mono _ i n hin). apply subset_union_upto_in.
        exact hle.
      + rewrite (centred_sum_loss mloss i m x) in hlt.
        destruct (Rabs_def2 _ _ hlt) as [h1 h2].
        assert (e : emp_risk i m x - risk i = (emp_sum i m x - INR m * risk i) * / INR m)
          by (unfold emp_risk; cfield_paths; apply Rlt_neq; exact hm0).
        assert (hinv : 0 < / INR m) by exact (Rinv_pos _ hm0).
        assert (k : INR m * eps * / INR m = eps)
          by (cfield_paths; apply Rlt_neq; exact hm0).
        rewrite e. apply Rabs_def1.
        * refine (Rlt_le_trans _ _ _ (Rmult_lt_compat_r _ _ _ hinv h1) _).
          rewrite k. exact (Rle_refl _).
        * assert (k' : - eps = - (INR m * eps) * / INR m)
            by (cfield_paths; apply Rlt_neq; exact hm0).
          rewrite k'. exact (Rmult_lt_compat_r _ _ _ hinv h2).
  Qed.

  (** * 3. Empirical risk minimisation *)

  (** Lemma 4.2: on an [ε/2]-representative sample, a minimiser [j] of
      the empirical risks [e] has true risk within [ε] of every [r i]. *)
  Lemma erm_of_representative `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (e r : nat -> R) (eps : R)
    (hrep : forall i, (i <= n)%nat -> Rabs (e i - r i) < eps / (1 + 1))
    (j : nat) (hj : (j <= n)%nat) (hmin : forall i, (i <= n)%nat -> e j ≤ e i)
    : forall i, (i <= n)%nat -> r j ≤ r i + eps.
  Proof.
    intros i hin.
    destruct (Rabs_def2 _ _ (hrep j hj)) as [_ hj2].
    destruct (Rabs_def2 _ _ (hrep i hin)) as [hi1 _].
    pose proof (hmin i hin) as hm.
    assert (h2 : eps / (1 + 1) + eps / (1 + 1) = eps)
      by (cfield_paths; repeat split; positivity).
    linarith.
  Qed.

  (** Corollary 4.6, the agnostic part: outside a set of probability at
      most [(n + 1) · 2 e^{-m ε²/2}], every ERM output [j] over
      [0, ..., n] has risk within [ε] of every hypothesis. *)
  Theorem agnostic_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i))
      (n m : nat) (hm : (0 < m)%nat) (eps : R) (he : 0 < eps)
    : {B : X -> HProp & prod (is_measurable B)
        (prod (P B ≤ INR (S n) * ((1 + 1) * exp (- (INR m * (eps * eps) / (1 + 1)))))
          (forall (x : X) (j : nat), (j <= n)%nat -> ~ B x
           -> (forall i, (i <= n)%nat -> emp_risk j m x ≤ emp_risk i m x)
           -> forall i, (i <= n)%nat -> risk j ≤ risk i + eps))}.
  Proof.
    pose proof Rlt_0_2 as h2.
    assert (he2 : 0 ≤ eps / (1 + 1))
      by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ he h2)).
    destruct (uniform_convergence_finite mloss n m hm (eps / (1 + 1)) he2) as [B [mB [hB hc]]].
    exists B. refine (mB, (_, _)).
    - assert (e : (1 + 1) * (INR m * (eps / (1 + 1) * (eps / (1 + 1))))
                  = INR m * (eps * eps) / (1 + 1))
        by (cfield_paths; apply Rlt_neq; exact h2).
      rewrite <- e. exact hB.
    - intros x j hj nb hmin.
      exact (erm_of_representative n (fun i => emp_risk i m x) risk eps
               (fun i hin => hc x i hin nb) j hj hmin).
  Qed.

  (** * 4. Sample complexity *)

  (** Corollary 4.6, uniform convergence: [m ≥ ln (2 (n + 1)/δ) / (2 ε²)]
      makes the exceptional set's probability at most [δ]. *)
  Corollary uniform_convergence_sample_complexity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (n m : nat) (hm : (0 < m)%nat)
    (eps delta : R) (he : 0 < eps) (hd : 0 < delta)
    (hmc : ln ((1 + 1) * INR (S n) / delta) / ((1 + 1) * (eps * eps)) ≤ INR m)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x
         -> Rabs (emp_risk i m x - risk i) < eps))}.
  Proof.
    destruct (uniform_convergence_finite mloss n m hm eps (Rlt_le_incl _ _ he)) as [B [mB [hB hc]]].
    exists B. refine (mB, (Rle_trans _ _ _ hB _, hc)).
    apply union_bound_le_delta; [exact (INR_S_pos n) | exact hd |].
    assert (hq : 0 < (1 + 1) * (eps * eps))
      by (apply Rmult_lt_0_compat; [exact Rlt_0_2 | exact (Rmult_lt_0_compat _ _ he he)]).
    assert (e : (1 + 1) * (INR m * (eps * eps)) = INR m * ((1 + 1) * (eps * eps)))
      by cring_paths.
    rewrite e.
    assert (e2 : ln ((1 + 1) * INR (S n) / delta)
                 = ln ((1 + 1) * INR (S n) / delta) / ((1 + 1) * (eps * eps))
                   * ((1 + 1) * (eps * eps)))
      by (cfield_paths; repeat split; apply Rlt_neq; first [exact he | exact Rlt_0_2]).
    rewrite e2. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hq) hmc).
  Qed.

  (** Corollary 4.6, agnostic learning: [m ≥ 2 ln (2 (n + 1)/δ) / ε²]
      makes the exceptional set's probability at most [δ]. *)
  Corollary agnostic_sample_complexity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (n m : nat) (hm : (0 < m)%nat)
    (eps delta : R) (he : 0 < eps) (hd : 0 < delta)
    (hmc : (1 + 1) * ln ((1 + 1) * INR (S n) / delta) / (eps * eps) ≤ INR m)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (j : nat), (j <= n)%nat -> ~ B x
         -> (forall i, (i <= n)%nat -> emp_risk j m x ≤ emp_risk i m x)
         -> forall i, (i <= n)%nat -> risk j ≤ risk i + eps))}.
  Proof.
    destruct (agnostic_finite mloss n m hm eps he) as [B [mB [hB hc]]].
    exists B. refine (mB, (Rle_trans _ _ _ hB _, hc)).
    apply union_bound_le_delta; [exact (INR_S_pos n) | exact hd |].
    assert (hq : 0 < eps * eps / (1 + 1))
      by (apply Rdiv_pos; [exact (Rmult_lt_0_compat _ _ he he) | exact Rlt_0_2]).
    assert (e : INR m * (eps * eps) / (1 + 1) = INR m * (eps * eps / (1 + 1)))
      by (cfield_paths; repeat split; positivity).
    rewrite e.
    assert (e2 : ln ((1 + 1) * INR (S n) / delta)
                 = (1 + 1) * ln ((1 + 1) * INR (S n) / delta) / (eps * eps)
                   * (eps * eps / (1 + 1)))
      by (cfield_paths; repeat split; apply Rlt_neq; first [exact he | exact Rlt_0_2]).
    rewrite e2. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hq) hmc).
  Qed.

End Agnostic.
