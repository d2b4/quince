(** The space [Lᵖ]. For a measure [mu] and [1 ≤ p], [Lp] is the
    quotient of the [Lᵖ] functions by almost-everywhere equality, over
    the kernel's set quotient. Zero, sums, negation and scaling respect
    the relation and descend; so does the norm [‖f‖ₚ], which is
    absolutely homogeneous, subadditive by Minkowski's inequality, and
    zero only at the class of zero. The distance [‖f - g‖ₚ] makes [Lp]
    a metric space: a zero distance means equality almost everywhere,
    which is equality in the quotient.

    Re-proved from FormalML ProbTheory/RandomVariableLpR ([LpRRV],
    [LpRRV_eq], [LpRRVq], [LpRRVq_plus], [LpRRVq_scale], [LpRRVq_opp],
    [LpRRVq_norm], [LpRRVq_norm_scal], [LpRRVq_norm_plus],
    [LpRRVq_norm0], and the metric of its [UniformSpace]; the module names
    no author; IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure; the kernel's
    [Colimits.Quotient] in place of FormalML's [quot]; the metric an
    [IsMetric] of section 12 rather than a Coquelicot uniform space; no
    module or Hilbert structure here. The quotient and its operations
    for [1 ≤ p] only, where upstream's [LpRRVq] and [LpRRVq_plus] take
    every [p ≥ 0].

    Contents:
    1. [Lᵖ] functions as a type
    2. The quotient and its operations
    3. The norm
    4. The metric, and the representatives of equal classes

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR (`LpRRV`,
    `LpRRV_eq`, `LpRRVq` and its operations, `LpRRVq_norm` and its laws, lines
    465-1060 and 1190-1400 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Topology Require Import Metric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable LpIntegrable Minkowski AlmostEverywhere IntegralAE.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LpSpace.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (p : R) (hp : 1 ≤ p).

  Let hp0 `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < p.
  Proof. pose proof Rlt_0_1. linarith. Qed.

  (** * 1. [Lᵖ] functions as a type *)

  Record LpFun `{lem : ExcludedMiddle} `{ua : Univalence}
      := Build_LpFun { lp_fun :> X -> R ; lp_fun_islp :: IsLp mu p lp_fun }.
  Arguments Build_LpFun {lem ua} lp_fun lp_fun_islp.

  Definition lpf_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      : LpFun := Build_LpFun (fun _ => 0) _.

  Definition lpf_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (f g : LpFun) : LpFun
    := Build_LpFun (fun x => f x + g x) (islp_plus mu p hp f g).

  Definition lpf_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : LpFun) : LpFun := Build_LpFun (fun x => - f x) _.

  Definition lpf_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (c : R) (f : LpFun) : LpFun := Build_LpFun (fun x => c * f x) _.

  Definition lpf_minus `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (f g : LpFun) : LpFun
    := Build_LpFun (fun x => f x - g x) (islp_minus mu p hp f g).

  Example lpf_plus_at `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (f g : LpFun) (x : X) : lpf_plus f g x = f x + g x := idpath.

  (** * 2. The quotient and its operations *)

  Definition lp_rel `{lem : ExcludedMiddle} `{ua : Univalence} (f g : LpFun) : Type := ae_eq mu f g.

  Definition Lp `{lem : ExcludedMiddle} `{ua : Univalence} : Type := Quotient lp_rel.

  Definition lp_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : LpFun) : Lp := class_of lp_rel f.

  Definition lp_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      : Lp := lp_class lpf_zero.

  Definition lp_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu} : Lp -> Lp -> Lp
    := Quotient_rec2 lp_rel Lp (fun f g => lp_class (lpf_plus f g))
         (fun f f' g e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => t + g x) q) e))
         (fun f g g' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => f x + t) q) e)).

  Definition lp_neg `{lem : ExcludedMiddle} `{ua : Univalence} : Lp -> Lp
    := Quotient_rec lp_rel Lp (fun f => lp_class (lpf_neg f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => - t) q) e)).

  Definition lp_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu} (c : R) : Lp -> Lp
    := Quotient_rec lp_rel Lp (fun f => lp_class (lpf_scal c f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => c * t) q) e)).

  Example lp_plus_class `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu} (f g : LpFun)
    : lp_plus (lp_class f) (lp_class g) = lp_class (lpf_plus f g) := idpath.

  Lemma lp_class_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : LpFun) (h : ae_eq mu f g) : lp_class f = lp_class g.
  Proof. exact (@qglue _ lp_rel f g h). Qed.

  (** * 3. The norm *)

  Definition lp_qnorm `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu} : Lp -> R
    := Quotient_rec lp_rel R (fun f => lp_norm mu p f) (fun f g e => lp_norm_ae_eq mu p f g e).

  Example lp_qnorm_class `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (f : LpFun) : lp_qnorm (lp_class f) = lp_norm mu p f := idpath.

  Lemma lp_qnorm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (u : Lp) : 0 ≤ lp_qnorm u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f. exact (lp_norm_nonneg mu p f).
  Qed.

  Lemma lp_qnorm_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      : lp_qnorm lp_zero = 0.
  Proof. exact (lp_norm_zero mu p). Qed.

  Theorem lp_qnorm_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (c : R) (u : Lp) : lp_qnorm (lp_scal c u) = Rabs c * lp_qnorm u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f. exact (lp_norm_scal mu p hp0 c f).
  Qed.

  Theorem lp_qnorm_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (u v : Lp) : lp_qnorm (lp_plus u v) ≤ lp_qnorm u + lp_qnorm v.
  Proof.
    revert u v. srapply Quotient_ind2_hprop. intros f g. exact (minkowski mu p hp f g).
  Qed.

  Theorem lp_qnorm_eq_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (u : Lp) (z : lp_qnorm u = 0) : u = lp_zero.
  Proof.
    revert u z. srapply Quotient_ind_hprop. intros f z.
    exact (@qglue _ lp_rel f lpf_zero (ae_zero_of_lp_norm mu p hp0 f z)).
  Qed.

  (** * 4. The metric, and the representatives of equal classes *)

  Definition lp_dist `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu} : Lp -> Lp -> R
    := Quotient_rec2 lp_rel R (fun f g => lp_norm mu p (lpf_minus f g))
         (fun f f' g e => lp_norm_ae_eq mu p _ _ (ae_mono mu _ _ (fun x q => ap (fun t => t - g x) q) e))
         (fun f g g' e => lp_norm_ae_eq mu p _ _ (ae_mono mu _ _ (fun x q => ap (fun t => f x - t) q) e)).

  Example lp_dist_class `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu} (f g : LpFun)
    : lp_dist (lp_class f) (lp_class g) = lp_norm mu p (fun x => f x - g x) := idpath.

  Global Instance ismetric_lp `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      : IsMetric lp_dist.
  Proof.
    split.
    - srapply Quotient_ind_hprop. intros f.
      refine (lp_norm_of_ae_zero mu p _ (ae_of_all mu _ _)). intros x. cbn. cring_paths.
    - srapply Quotient_ind2_hprop. intros f g z.
      refine (@qglue _ lp_rel f g (ae_mono mu _ _ _ (ae_zero_of_lp_norm mu p hp0 (lpf_minus f g) z))).
      intros x e. cbn in e. refine (_ @ ap (fun t => t + g x) e @ _); cring_paths.
    - srapply Quotient_ind2_hprop. intros f g.
      change (lp_norm mu p (fun x => f x - g x) = lp_norm mu p (fun x => g x - f x)).
      rewrite <- (lp_norm_opp mu p (fun x => g x - f x)).
      refine (ap (lp_norm mu p) (path_forall _ _ _)). intros x. cring_paths.
    - srapply Quotient_ind3_hprop. intros f g h.
      change (lp_norm mu p (fun x => f x - h x)
              ≤ lp_norm mu p (fun x => f x - g x) + lp_norm mu p (fun x => g x - h x)).
      pose proof (minkowski mu p hp (lpf_minus f g) (lpf_minus g h)) as M. cbn in M.
      refine (Rle_rewrite_l _ M). refine (ap (lp_norm mu p) (path_forall _ _ _)).
      intros x. cring_paths.
  Qed.

  (** Two classes are equal only when their representatives agree almost everywhere: the
      distance between them vanishes. *)
  Theorem ae_eq_of_lp_class `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
      (f g : LpFun) (e : lp_class f = lp_class g) : ae_eq mu f g.
  Proof.
    assert (z : lp_dist (lp_class f) (lp_class g) = 0).
    { rewrite e. refine (lp_norm_of_ae_zero mu p _ (ae_of_all mu _ _)). intros x. cbn. cring_paths. }
    refine (ae_mono mu _ _ _ (ae_zero_of_lp_norm mu p hp0 (lpf_minus f g) z)).
    intros x q. cbn in q. refine (_ @ ap (fun t => t + g x) q @ _); cring_paths.
  Qed.

End LpSpace.

Arguments Build_LpFun {X H} mu p {lem ua} lp_fun lp_fun_islp.
Arguments LpFun_rect {X H} mu p {lem ua} P f l.
Arguments LpFun_ind {X H} mu p {lem ua} P f l.
Arguments LpFun_rec {X H} mu p {lem ua} P f l.
Arguments LpFun_sind {X H} mu p {lem ua} P f l.
