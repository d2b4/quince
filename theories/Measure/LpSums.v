(** Finite sums in [Lᵖ]. [Lᵖ] membership read off from an integral in
    [[0, ∞]], and Minkowski's inequality for the finite sums
    [Σ_{j < K} |dⱼ|], as a bound on the integral of their [p]-th power.
    [IsLp]'s closure lemmas return [IsLp] at a higher universe than
    their arguments, so a recursion through [IsLp] cannot close; the
    sums recurse through measurability and the integral bound instead
    (see docs/process/backlog.md).

    Re-proved from FormalML ProbTheory/RandomVariableLpR (the finite
    sums inside [islp_Rbar_lim_telescope_abs]; the module names no
    author; IBM's FormalML project).
    Changes: the bound on [∫ |Σ dⱼ|ᵖ] in [[0, ∞]] carried through the
    recursion in place of [IsLp].

    Contents:
    1. Sums of absolute values

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR (the finite sums
    inside `islp_Rbar_lim_telescope_abs`, lines 1860-1930 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower Sequences CauchyComplete LimitAlgebra LimitOrder
  AbsoluteSeries MonotoneConvergence.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries ExtendedSup Measure MeasurableReal MeasurableExtended
  Integral Integrable DominatedConvergence LpIntegrable Minkowski AlmostEverywhere
  IntegralAE AELimit.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.


(** [Lᵖ] membership read off from an integral in [[0, ∞]]. These sit in
    their own section: [islp_plus] returns [IsLp] at a higher universe
    than its arguments, so a recursion through [IsLp] cannot close, and
    section 1 recurses through these bounds instead. *)
Section Helpers.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (p : R)
    (hp : 1 ≤ p).

  Let hp0 `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < p.
  Proof. pose proof Rlt_0_1. linarith. Qed.

  Lemma islp_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (h : forall x, f x = g x) `{!IsLp mu p f} : IsLp mu p g.
  Proof. exact (transport (IsLp mu p) (path_forall _ _ h) _). Qed.

  (** A measurable function whose [p]-th power has integral at most [c]
      in [[0, ∞]] is in [Lᵖ], with [∫ |f|ᵖ ≤ c]. *)
  Lemma islp_of_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsMeasurableMap f} (c : R) (hc : 0 ≤ c)
    (h : lintegral mu (fun x => of_real (power (Rabs (f x)) p)) ≤ of_real c)
    : {_ : IsLp mu p f & lp_integral mu p f ≤ c}.
  Proof.
    rewrite (of_real_fin c hc) in h.
    assert (e : (fun x => of_real (Rabs (power (Rabs (f x)) p)))
                = (fun x => of_real (power (Rabs (f x)) p))).
    { apply path_forall. intros x. exact (ap of_real (Rabs_pos_eq _ (power_nonneg _ _))). }
    assert (i : IsLp mu p f).
    { split; [exact _ |]. split; [exact (measurable_power p hp0 f) |].
      rewrite e. intros q. rewrite q in h. exact h. }
    refine (i; _).
    pose proof (lintegral_integral mu (fun x => power (Rabs (f x)) p)
                  (fun x => power_nonneg _ _)) as q.
    rewrite q in h. exact (fst (of_real_le_iff _ (c; hc)) h).
  Qed.

  Lemma lp_norm_le_of_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsMeasurableMap f} (c : R) (hc : 0 ≤ c)
    (h : lintegral mu (fun x => of_real (power (Rabs (f x)) p)) ≤ of_real (power c p))
    : {_ : IsLp mu p f & lp_norm mu p f ≤ c}.
  Proof.
    destruct (islp_of_lintegral f _ (power_nonneg _ _) h) as [i l]. refine (i; _).
    unfold lp_norm. rewrite <- (power_inv_cancel c p hc hp0).
    exact (power_le_base _ _ _ (Rlt_le_incl _ _ (Rinv_pos p hp0)) l).
  Qed.

End Helpers.

(** * 1. Sums of absolute values *)

Section AbsSum.

  Context {X : Type}.

  Definition abs_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (d : nat -> X -> R) (K : nat) (x : X) : R
    := sum_range (fun j => Rabs (d j x)) K.

  Example abs_sum_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (d : nat -> X -> R) (K : nat) (x : X)
    : abs_sum d (S K) x = abs_sum d K x + Rabs (d K x) := idpath.

  Lemma abs_sum_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (d : nat -> X -> R) (K : nat) (x : X) : 0 ≤ abs_sum d K x.
  Proof. exact (sum_range_nonneg _ K (fun j _ => Rabs_pos _)). Qed.

  Lemma abs_sum_le_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (d : nat -> X -> R) (K : nat) (x : X) : abs_sum d K x ≤ abs_sum d (S K) x.
  Proof.
    change (abs_sum d K x ≤ abs_sum d K x + Rabs (d K x)). pose proof (Rabs_pos (d K x)).
    linarith.
  Qed.

End AbsSum.

Section LpSums.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (p : R)
    (hp : 1 ≤ p).

  Let hp0 `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < p.
  Proof. pose proof Rlt_0_1. linarith. Qed.

  (** Minkowski's inequality for finite sums, as a bound on the integral
      of the [p]-th power. *)
  Lemma abs_sum_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (d : nat -> X -> R) (hd : forall j, IsLp mu p (d j)) (K : nat)
    : IsMeasurableMap (abs_sum d K)
      * (lintegral mu (fun x => of_real (power (Rabs (abs_sum d K x)) p))
         ≤ of_real (power (sum_range (fun j => lp_norm mu p (d j)) K) p)).
  Proof.
    induction K as [| K [m l]].
    - split; [exact (measurable_real_const 0) |].
      assert (e : (fun x => of_real (power (Rabs (abs_sum d 0 x)) p)) = (fun _ => 0)).
      { apply path_forall. intros x. change (of_real (power (Rabs 0) p) = 0).
        rewrite Rabs_R0, (power_nonpos_base 0 p (Rle_refl 0)). exact (of_real_fin 0 (Rle_refl 0)). }
      rewrite e, (lintegral_zero mu). exact (zero_le _).
    - pose proof (sum_range_nonneg _ K (fun j _ => lp_norm_nonneg mu p (d j))) as s0.
      destruct (lp_norm_le_of_lintegral mu p hp (abs_sum d K) _ s0 l) as [i mn].
      pose proof (hd K).
      pose proof (islp_plus mu p hp (abs_sum d K) (fun x => Rabs (d K x))) as iS.
      split; [exact (@lp_measurable _ _ mu _ _ p _ iS) |].
      change (lintegral mu (fun x => of_real (power (Rabs (abs_sum d K x + Rabs (d K x))) p))
              ≤ of_real (power (sum_range (fun j => lp_norm mu p (d j)) K + lp_norm mu p (d K)) p)).
      rewrite (lintegral_integral mu (fun x => power (Rabs (abs_sum d K x + Rabs (d K x))) p)
                 (fun x => power_nonneg _ _)).
      apply of_real_le.
      change (lp_integral mu p (fun x => abs_sum d K x + Rabs (d K x))
              ≤ power (sum_range (fun j => lp_norm mu p (d j)) K + lp_norm mu p (d K)) p).
      rewrite <- (lp_norm_power mu p hp0). apply power_le_base; [linarith |].
      refine (Rle_trans _ _ _ (minkowski mu p hp (abs_sum d K) (fun x => Rabs (d K x))) _).
      rewrite (lp_norm_abs mu p (d K)). clear l. linarith.
  Qed.

End LpSums.
