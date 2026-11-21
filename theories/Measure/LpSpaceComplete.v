(** The quotients [Lᵖ] for [1 ≤ p] and [L∞] are complete metric
    spaces. Membership in [Lᵖ] and in [L∞] is a proposition, so the
    types of [Lᵖ] and [L∞] functions are sets, and countable choice
    picks a representative of each term of a Cauchy sequence of
    classes. The representatives are Cauchy for the norm, since the
    distance of two classes is the norm of the difference of any
    representatives; the limit of the representatives from LpComplete
    or LinfComplete is in the space, and its class is the limit of the
    sequence.

    Re-proved from FormalML ProbTheory/RandomVariableLpR
    ([LpRRVq_lim_complete]) and ProbTheory/RandomVariableLinf
    ([LiRRVq_Linf_sequential_complete]); the modules name no author;
    IBM's FormalML project.
    Changes: over any [[0, ∞]]-valued measure; completeness for
    sequences ([IsComplete]) rather than for Cauchy filters; countable
    choice for families of sets ([HasTrChoice 0 nat]) as a section
    hypothesis in place of FormalML's classical choice.

    Contents:
    1. [Lᵖ] is complete
    2. [L∞] is complete

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR
    (`LpRRVq_lim_complete`, lines 4470-4505 read) and
    ProbTheory/RandomVariableLinf (`LiRRVq_Linf_sequential_complete`, lines
    2107-2140 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 and
    2634 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Metric MetricLimit CompleteMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal EssentialSup LpIntegrable LinfIntegrable LpSpace LpComplete LinfSpace
  LinfComplete.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Complete.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. [Lᵖ] is complete *)

  Section Lp.

    Context (p : R) (hp : 1 ≤ p).

    Global Instance ishset_lpfun `{lem : ExcludedMiddle} `{ua : Univalence} : IsHSet (LpFun mu p).
    Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> LpFun mu p)). Qed.

    Theorem lp_complete `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} : IsComplete (lp_dist mu p hp).
    Proof.
      intros u c.
      pose (B := fun n => {f : LpFun mu p & lp_class mu p f = u n}).
      assert (hB : forall n, IsHSet (B n)) by (intros n; exact _).
      refine (Trunc_rec (fun r : forall n, B n => _) (hasochoice B hB (fun n => _))).
      2: { unfold B. generalize (u n). srapply Quotient_ind_hprop. intros f.
           exact (tr (f; idpath)). }
      pose (F := fun n => (r n).1).
      assert (cF : IsLpCauchy mu p F).
      { intros e he. pose proof (c e he) as cn. strip_truncations. destruct cn as [N hN].
        refine (tr (N; fun m n hm hn => _)). pose proof (hN m n hm hn) as h.
        rewrite <- (r m).2, <- (r n).2 in h. exact h. }
      destruct (lp_cauchy_limit mu p hp F cF) as [G [iG lG]].
      refine (tr (lp_class mu p (Build_LpFun mu p G iG); _)).
      apply (snd (is_lim_sequence_metric_iff (lp_dist mu p hp) u _)).
      intros e he. pose proof (lG e he) as l. strip_truncations. destruct l as [N hN].
      refine (tr (N; fun n hn => _)). rewrite <- (r n).2. exact (hN n hn).
    Qed.

  End Lp.

  Example lp_complete_two `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (h2 : 1 ≤ 2) : IsComplete (lp_dist mu 2 h2) := lp_complete 2 h2.

  (** * 2. [L∞] is complete *)

  Global Instance ishset_linffun `{lem : ExcludedMiddle} `{ua : Univalence} : IsHSet (LinfFun mu).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> LinfFun mu)). Qed.

  Theorem linf_complete `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : IsComplete (linf_dist mu).
  Proof.
    intros u c.
    pose (B := fun n => {f : LinfFun mu & linf_class mu f = u n}).
    assert (hB : forall n, IsHSet (B n)) by (intros n; exact _).
    refine (Trunc_rec (fun r : forall n, B n => _) (hasochoice B hB (fun n => _))).
    2: { unfold B. generalize (u n). srapply Quotient_ind_hprop. intros f.
         exact (tr (f; idpath)). }
    pose (F := fun n => (r n).1).
    assert (cF : IsLinfCauchy mu F).
    { intros e he. pose proof (c e he) as cn. strip_truncations. destruct cn as [N hN].
      refine (tr (N; fun m n hm hn => _)). pose proof (hN m n hm hn) as h.
      rewrite <- (r m).2, <- (r n).2 in h. exact h. }
    destruct (linf_cauchy_limit mu F cF) as [G [iG lG]].
    refine (tr (linf_class mu (Build_LinfFun mu G iG); _)).
    apply (snd (is_lim_sequence_metric_iff (linf_dist mu) u _)).
    intros e he. pose proof (lG (e / 2) (Rhalf_pos e he)) as l. strip_truncations.
    destruct l as [N hN]. refine (tr (N; fun n hn => _)). rewrite <- (r n).2.
    pose proof (hN n hn). change (linf_norm mu (fun x => G x - F n x) < e). linarith.
  Qed.

End Complete.
