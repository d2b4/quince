(** Pointwise limits of measurable real functions. A pointwise limit
    [f] of measurable [u n : X -> R] is measurable, by the ray criterion
    of Measure/MeasurableReal: [f x ≤ t] exactly when for every [m] the
    terms [u n x] are eventually below [t + 1 / (m + 1)], a countable
    meet of countable joins of countable meets of measurable sets.

    Original; Folland, *Real Analysis*, section 2.1 (Proposition 2.7
    for real-valued functions), for the statement.

    Layer: Measure.
    Dependencies: MeasurableReal, SigmaAlgebra, Borel, MeasurableMap;
    Analysis Sequences; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Archimedean, Dist; Hierarchy Operations, Notations,
    Orders, OrderedRing, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing
  HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean Dist.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableMap MeasurableReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Limit.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  Theorem measurable_real_lim (u : nat -> X -> R) (hu : forall n, IsMeasurableMap (u n))
    (f : X -> R) (c : forall x, Un_cv (fun n => u n x) (f x)) : IsMeasurableMap f.
  Proof.
    apply measurable_real_of_le. intros t.
    refine (measurable_ext
              (inf_seq (fun m => sup (fun N => inf_seq (fun k =>
                 level_lt (u (k + N)%nat) (t + / INR (S m)))))) _ _ _ _).
    - intros x w. change (f x ≤ t).
      destruct (Rle_lt_dec (f x) t) as [l | l]; [exact l |]. apply Empty_rec.
      assert (pe : 0 < (f x - t) / 2) by linarith.
      pose proof (archimedes_inv _ pe) as an. strip_truncations. destruct an as [m hm].
      pose proof (w m) as wm. strip_truncations. destruct wm as [N hN].
      pose proof (c x _ pe) as cv. strip_truncations. destruct cv as [N' hN'].
      pose proof (hN N') as a. change (u (N' + N)%nat x < t + / INR (S m)) in a.
      pose proof (Rdist_lt_bounds _ _ _ (hN' (N' + N)%nat (leq_add_r _ _))) as [b _].
      linarith.
    - intros x le. change (f x ≤ t) in le. intros m.
      pose proof (Rinv_pos _ (INR_S_pos m)) as pm.
      pose proof (c x _ pm) as cv. strip_truncations. destruct cv as [N hN].
      refine (tr (N; fun k => _)). change (u (k + N)%nat x < t + / INR (S m)).
      pose proof (Rdist_lt_bounds _ _ _ (hN (k + N)%nat (leq_add_l _ _))) as [_ b].
      linarith.
    - apply measurable_inf_seq. intros m. apply measurable_sup. intros N.
      apply measurable_inf_seq. intros k. exact (measurable_real_lt _ _).
  Qed.

End Limit.
