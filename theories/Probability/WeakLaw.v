(** The weak law of large numbers for Bernoulli trials. On the binomial
    space of [n] trials with success probability [p], the proportion of
    successes [k / n] has mean [p] and variance [p (1 - p) / n], by the
    binomial mean and variance. Chebyshev's inequality then bounds the
    probability that the proportion is at least [eps] away from [p] by
    [p (1 - p) / (n eps²)], which tends to zero as [n] grows. The
    number of trials is written [S m], so that [n > 0].

    Original; standard statement (Bernoulli's form of the weak law,
    through Chebyshev's inequality).

    Contents:
    1. The proportion of successes
    2. The weak law

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs.
From Quince.Probability Require Import FiniteSpace Expectation Markov BinomialMoments.
Local Open Scope hierarchy_scope.

Section WeakLaw.

  Context (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : nat).

  (** * 1. The proportion of successes *)

  Definition trials `{ua : Univalence} : FinProbSpace := binomial_space p hp0 hp1 (S m).

  Definition proportion `{lem : ExcludedMiddle} `{ua : Univalence}
      : random_variable trials := fun k => INR (fin_to_nat k) / INR (S m).

  Example proportion_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (k : Fin (S (S m)))
    : proportion k = INR (fin_to_nat k) / INR (S m) := idpath.

  Lemma proportion_mean `{lem : ExcludedMiddle} `{ua : Univalence} : expect trials proportion = p.
  Proof.
    pose proof (INR_S_pos m) as q.
    refine (expect_binomial_space p hp0 hp1 (S m) (fun i => INR i / INR (S m)) @ _).
    rewrite (bin_expect_ext p (S m) _ (fun i => / INR (S m) * INR i) (fun i => Rmult_comm _ _)).
    rewrite (bin_expect_scal _), (bin_mean _). cfield_paths. exact (Rlt_neq _ q).
  Qed.

  Lemma proportion_variance `{lem : ExcludedMiddle} `{ua : Univalence}
      : variance trials proportion = p * (1 - p) / INR (S m).
  Proof.
    pose proof (INR_S_pos m) as q.
    unfold variance. rewrite proportion_mean.
    refine (expect_binomial_space p hp0 hp1 (S m)
              (fun i => (INR i / INR (S m) - p) * (INR i / INR (S m) - p)) @ _).
    assert (e : forall i, (INR i / INR (S m) - p) * (INR i / INR (S m) - p)
                          = / (INR (S m) * INR (S m))
                            * ((INR i - INR (S m) * p) * (INR i - INR (S m) * p))).
    { intro i. cfield_paths. exact (Rlt_neq _ q). }
    rewrite (bin_expect_ext p (S m) _ _ e), (bin_expect_scal _), (bin_variance _).
    cfield_paths. exact (Rlt_neq _ q).
  Qed.

  (** * 2. The weak law *)

  Theorem weak_law `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) (he : 0 < eps)
    : prob trials (ev_ge trials (fun k => Rabs (proportion k - p)) eps)
      ≤ p * (1 - p) / (INR (S m) * (eps * eps)).
  Proof.
    pose proof (INR_S_pos m) as q.
    pose proof (chebyshev trials proportion eps he) as h.
    rewrite proportion_mean, proportion_variance in h.
    refine (Rle_rewrite_r _ h). cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

End WeakLaw.
