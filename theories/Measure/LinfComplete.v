(** Completeness of [L∞]. A sequence [Fₙ] of [L∞] functions that is
    Cauchy for the essential supremum is Cauchy uniformly off one null
    set: [|Fₘ - Fₙ| ≤ ‖Fₘ - Fₙ‖∞] almost everywhere for each of the
    countably many pairs, hence for all of them together. Its limit there
    is measurable, and past the index where [‖Fₘ - Fₙ‖∞ < ε] the bound
    [|G - Fₙ| ≤ ε] holds off the null set, so [G] is in [L∞] and
    [‖G - Fₙ‖∞ → 0].

    Re-proved from FormalML ProbTheory/RandomVariableLinf
    ([uniformly_convergent_cauchy_almostR2], [Linf_sequential_complete];
    the module names no author; IBM's FormalML project); Folland, *Real
    Analysis*, Theorem 6.8, for the statement.
    Changes: over any [[0, ∞]]-valued measure; the null set of all
    pairs by [AELimit]'s countable conjunction, the limit by its
    almost-everywhere limit; the statement for sequences of functions,
    with no choice.

    Contents:
    1. The pairwise bounds hold together
    2. The limit

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLinf
    (`uniformly_convergent_cauchy_almostR2`, `Linf_sequential_complete`, lines
    1790-2110 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2634
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete LimitAlgebra LimitOrder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere EssentialSup LinfIntegrable AELimit.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LinfComplete.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (F : nat -> X -> R).

  Definition IsLinfCauchy `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      `{hF : forall n, IsLinf mu (F n)}
      : Type
    := forall eps, 0 < eps
       -> merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                                     -> linf_norm mu (fun x => F m x - F n x) < eps}.

  Example islinfcauchy_at `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      `{hF : forall n, IsLinf mu (F n)}
      (c : IsLinfCauchy) (eps : R) (h : 0 < eps)
    : merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                                 -> linf_norm mu (fun x => F m x - F n x) < eps}
    := c eps h.

  (** * 1. The pairwise bounds hold together *)

  Definition pair_bound `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      `{hF : forall n, IsLinf mu (F n)}
    : ae mu (fun x => forall m n, Rabs (F m x - F n x) ≤ linf_norm mu (fun x => F m x - F n x))
    := ae_countable mu _ (fun m => ae_countable mu _
                            (fun n => linf_ae mu (fun x => F m x - F n x))).

  Lemma cauchy_pointwise `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      `{hF : forall n, IsLinf mu (F n)}
      (c : IsLinfCauchy) (x : X)
    (hx : forall m n, Rabs (F m x - F n x) ≤ linf_norm mu (fun x => F m x - F n x))
    : Cauchy_crit (fun n => F n x).
  Proof.
    intros eps heps. refine (Trunc_functor (-1) _ (c eps heps)). intros [N hN].
    exists N. intros n m hn hm. exact (Rle_lt_trans _ _ _ (hx n m) (hN n m hn hm)).
  Qed.

  (** * 2. The limit *)

  Section Limit.

    Definition linf_ae_cauchy
        `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLinf mu (F n)} (c : IsLinfCauchy)
        : ae mu (fun x => Cauchy_crit (fun n => F n x))
      := ae_mono mu _ _ (cauchy_pointwise c) pair_bound.

    Definition linf_lim
        `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLinf mu (F n)} (c : IsLinfCauchy)
        : X -> R := ae_lim mu F (linf_ae_cauchy c).

    Example linf_lim_def
        `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLinf mu (F n)} (c : IsLinfCauchy)
        : linf_lim c = ae_lim mu F (linf_ae_cauchy c) := idpath.

    Lemma linf_lim_bound
        `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLinf mu (F n)} (c : IsLinfCauchy)
        (eps : R) (heps : 0 < eps)
      : merely {N : nat & forall n, (N <= n)%nat
                 -> ae mu (fun x => Rabs (linf_lim c x - F n x) ≤ eps)}.
    Proof.
      refine (Trunc_functor (-1) _ (c eps heps)). intros [N hN].
      refine (N; fun n hn => Build_ae mu (ae_null (linf_ae_cauchy c))
                                (ae_measurable (linf_ae_cauchy c))
                                (ae_zero (linf_ae_cauchy c)) (fun x nx => _)).
      pose proof (ae_holds pair_bound x nx) as hx.
      pose proof (ae_lim_cv mu F (linf_ae_cauchy c) x nx) as cv.
      assert (cvn : Un_cv (fun m => Rabs (F (m + N)%nat x - F n x)) (Rabs (linf_lim c x - F n x))).
      { exact (cv_cvabs _ _ (CV_minus _ _ _ _ (Un_cv_shift _ _ N cv) (Un_cv_const (F n x)))). }
      refine (Un_cv_le_const _ _ _ cvn (fun m => _)).
      exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (hx (m + N)%nat n)
                                (hN (m + N)%nat n (leq_add_l N m) hn))).
    Qed.

    Theorem linf_cauchy_limit
        `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLinf mu (F n)} (c : IsLinfCauchy)
      : {G : X -> R & {iG : IsLinf mu G & forall eps, 0 < eps
          -> merely {N : nat & forall n, (N <= n)%nat
                       -> linf_norm mu (fun x => G x - F n x) ≤ eps}}}.
    Proof.
      assert (mG : IsMeasurableMap (linf_lim c)) by (unfold linf_lim; exact _).
      assert (iG : IsLinf mu (linf_lim c)).
      { split; [exact mG |]. pose proof Rlt_0_1 as h1.
        refine (Trunc_functor (-1) _ (linf_lim_bound c 1 h1)). intros [N hN].
        pose proof (linf_norm_nonneg mu (F N)) as h0.
        refine (1 + linf_norm mu (F N); ess_bound_of_ae mu _ _ _ _); [linarith |].
        refine (ae_mono mu _ _ _ (ae_and mu _ _ (hN N (leq_refl N)) (linf_ae mu (F N)))).
        intros x [a b].
        assert (e : linf_lim c x = (linf_lim c x - F N x) + F N x) by cring_paths.
        rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith. }
      refine ((linf_lim c); (iG; fun eps heps => _)).
      refine (Trunc_functor (-1) _ (linf_lim_bound c eps heps)). intros [N hN].
      exact (N; fun n hn => linf_norm_le_of_ae mu _ eps (Rlt_le_incl _ _ heps) (hN n hn)).
    Qed.

  End Limit.

End LinfComplete.
