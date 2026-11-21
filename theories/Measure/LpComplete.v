(** Completeness of [Lᵖ] (Riesz-Fischer). For [1 ≤ p], a Cauchy
    sequence of [Lᵖ] functions has a limit in [Lᵖ]. Indices [Nₖ] past
    which the sequence stays within [2⁻ᵏ] exist merely; the least one is
    found by bounded search, the condition being decidable under
    [ExcludedMiddle]. Along their running maxima the sequence telescopes
    with gaps [2⁻ᵏ] and tails [2¹⁻ᵏ], so [LpTelescope] gives a limit,
    which is the limit of the whole sequence by Minkowski's inequality.

    The statement is for sequences of functions. The completeness of
    the quotient [LpSpace.Lp] does not follow here: [IsLp]'s closure
    lemmas return [IsLp] at a higher universe than their arguments, so
    the limit of representatives does not land in the type of the
    sequence (see docs/process/backlog.md).

    Re-proved from FormalML ProbTheory/RandomVariableLpR (the
    completeness of [LpRRVq_UniformSpace], through [cauchy_filter_sum];
    the module names no author; IBM's FormalML project); Folland, *Real
    Analysis*, Theorem 6.6, for the statement. The statement is Axler,
    *Measure, Integration & Real Analysis* (GTM 282, 2020), 7.20, p. 204,
    for real-valued functions and [p < ∞] ([p = ∞] is [LinfComplete]).
    Changes: sequences in place of Cauchy filters; any measure, where
    FormalML's is a probability space; the indices by bounded search, so
    no choice.

    Contents:
    1. Geometric gaps
    2. Cauchy sequences converge

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR (the
    completeness of `LpRRVq_UniformSpace` through `cauchy_filter_sum`, lines
    2290-2470 and 3330-3500 read; at `8ee433dc` the limit is `LpRRV_lim` (line
    3469), its convergence `L2RRV_lim_complete` (line 4343, for every `p`
    despite its name) and the quotient's `LpRRVq_lim_complete` (line 4470),
    over a probability space; the statement is Axler, *Measure, Integration &
    Real Analysis* (2020), 7.20, p. 204); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower Sequences PowLimit.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure LpIntegrable Minkowski
  LpTelescope.

Local Open Scope hierarchy_scope.

(** * 1. Geometric gaps *)

Lemma half_double `{lem : ExcludedMiddle} `{ua : Univalence} : 2 * (1 / 2) = 1.
Proof. pose proof (Rhalf_sum 1) as q. refine (_ @ q). cring_paths. Qed.

Lemma half_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ 1 / 2.
Proof. exact (Rlt_le_incl _ _ (Rhalf_pos 1 Rlt_0_1)). Qed.

Lemma half_abs_lt `{lem : ExcludedMiddle} `{ua : Univalence} : Rabs (1 / 2) < 1.
Proof.
  rewrite (Rabs_pos_eq _ half_nonneg). pose proof (Rhalf_sum 1). pose proof (Rhalf_pos 1 Rlt_0_1).
  linarith.
Qed.

Lemma geometric_tail `{lem : ExcludedMiddle} `{ua : Univalence} (k K : nat)
  : sum_range (fun j => pow (1 / 2) (j + k)%nat) K ≤ 2 * pow (1 / 2) k.
Proof.
  assert (eq : forall K, sum_range (fun j => pow (1 / 2) (j + k)%nat) K + 2 * pow (1 / 2) (K + k)%nat
                         = 2 * pow (1 / 2) k).
  { intros K'. induction K' as [| K' IH].
    - change (0 + 2 * pow (1 / 2) k = 2 * pow (1 / 2) k). cring_paths.
    - change (sum_range (fun j => pow (1 / 2) (j + k)%nat) K' + pow (1 / 2) (K' + k)%nat
              + 2 * (1 / 2 * pow (1 / 2) (K' + k)%nat) = 2 * pow (1 / 2) k).
      rewrite <- IH.
      transitivity (sum_range (fun j => pow (1 / 2) (j + k)%nat) K' + pow (1 / 2) (K' + k)%nat
                    + 2 * (1 / 2) * pow (1 / 2) (K' + k)%nat); [cring_paths |].
      rewrite half_double. cring_paths. }
  pose proof (eq K) as q. clear eq. pose proof (pow_le (1 / 2) (K + k)%nat half_nonneg) as w.
  generalize dependent (pow (1 / 2) (K + k)%nat). generalize (pow (1 / 2) k).
  generalize (sum_range (fun j => pow (1 / 2) (j + k)%nat) K). intros r r0 r1 q w. rewrite <- q.
  pose proof (Rplus_le_compat_l r 0 (2 * r1)). linarith.
Qed.

(** * 2. Cauchy sequences converge

    A Cauchy sequence of [Lᵖ] functions has indices [Nₖ] past which it
    stays within [2⁻ᵏ]; they exist merely, but the least one is found by
    bounded search, the condition being decidable under
    [ExcludedMiddle]. Along their running maxima the sequence telescopes
    with gaps [2⁻ᵏ], and its limit is the limit of the whole sequence. *)

Section Cauchy.

  Definition IsLpCauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p : R) (F : nat -> X -> R)
      : Type
    := forall eps, 0 < eps
       -> merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                                     -> lp_norm mu p (fun x => F m x - F n x) < eps}.

  Example islpcauchy_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p : R) (F : nat -> X -> R)
      (c : IsLpCauchy mu p F) (eps : R) (h : 0 < eps)
    : merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                                 -> lp_norm mu p (fun x => F m x - F n x) < eps}
    := c eps h.

  Definition cauchy_index `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p : R) (F : nat -> X -> R)
      (c : IsLpCauchy mu p F) (k : nat)
    : {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                             -> lp_norm mu p (fun x => F m x - F n x) < pow (1 / 2) k}
    := minimal_n _ (fun N => LEM _ _) (c _ (pow_lt _ k (Rhalf_pos 1 Rlt_0_1))).

  (** The Riesz-Fischer theorem for functions, Axler 7.20: a Cauchy
      sequence in [ℒᵖ] has a limit in [ℒᵖ]. *)
  Theorem lp_cauchy_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p : R) (hp : 1 ≤ p)
      (F : nat -> X -> R) `{hF : forall n, IsLp mu p (F n)} (c : IsLpCauchy mu p F)
    : {G : X -> R & {_ : IsLp mu p G & forall eps, 0 < eps
        -> merely {N : nat & forall n, (N <= n)%nat -> lp_norm mu p (fun x => G x - F n x) < eps}}}.
  Proof.
    pose (idx := cauchy_index mu p F c).
    pose (M := nat_rec (fun _ => nat) (idx 0%nat).1 (fun k Mk => nat_max Mk (idx (S k)).1)).
    assert (hM : forall k, ((idx k).1 <= M k)%nat).
    { intros [| k]; [exact (leq_refl _) | exact (leq_nat_max_r _ _)]. }
    assert (hMS : forall k, (M k <= M (S k))%nat) by (intros k; exact (leq_nat_max_l _ _)).
    assert (he : forall k, lp_norm mu p (gap (fun k => F (M k)) k) ≤ pow (1 / 2) k).
    { intros k.
      exact (Rlt_le_incl _ _ ((idx k).2 (M (S k)) (M k) (leq_trans (hM k) (hMS k)) (hM k))). }
    destruct (lp_telescope_limit mu p hp (fun k => F (M k)) (hF := fun k => hF (M k))
                (fun k => pow (1 / 2) k) (fun k => 2 * pow (1 / 2) k) geometric_tail he)
      as [G [iG bG]].
    refine (G; (iG; _)). intros eps heps.
    pose proof (Rhalf_pos _ (Rhalf_pos _ heps)) as h4.
    pose proof (pow_lt_1_zero (1 / 2) half_abs_lt _ h4) as cv.
    strip_truncations. destruct cv as [k hk].
    pose proof (hk k (leq_refl k)) as pk. unfold Rdist in pk.
    assert (e0 : pow (1 / 2) k - 0 = pow (1 / 2) k) by cring_paths.
    rewrite e0, (Rabs_pos_eq _ (pow_le _ k half_nonneg)) in pk.
    refine (tr ((idx k).1; fun n hn => _)).
    pose proof (bG k) as b1. pose proof ((idx k).2 (M k) n (hM k) hn) as b2.
    pose proof (islp_minus mu p hp G (F (M k))). pose proof (islp_minus mu p hp (F (M k)) (F n)).
    pose proof (minkowski mu p hp (fun x => G x - F (M k) x) (fun x => F (M k) x - F n x)) as mk.
    assert (q : (fun x => G x - F (M k) x + (F (M k) x - F n x)) = (fun x => G x - F n x)).
    { apply path_forall. intros x. cring_paths. }
    rewrite q in mk. clear q e0 hk.
    pose proof (pow_le (1 / 2) k half_nonneg). linarith.
  Qed.

End Cauchy.
