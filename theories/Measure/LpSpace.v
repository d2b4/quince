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
    module or Hilbert structure here.

    Contents:
    1. [Lᵖ] functions as a type
    2. The quotient and its operations
    3. The norm
    4. The metric, and the representatives of equal classes

    Layer: Measure.
    Dependencies: IntegralAE, AlmostEverywhere, Minkowski, LpIntegrable,
    Integrable, MeasurableReal, Measure, Borel, MeasurableMap,
    SigmaAlgebra, ExtendedReal; Topology Metric; Analysis RealPower;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs;
    Hierarchy Operations, Notations, Orders, OrderedRing; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Colimits.Quotient.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Topology Require Import Metric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable LpIntegrable Minkowski AlmostEverywhere IntegralAE.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LpSpace.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (p : R) (hp : 1 ≤ p).

  Let hp0 : 0 < p.
  Proof. pose proof Rlt_0_1. linarith. Qed.

  (** * 1. [Lᵖ] functions as a type *)

  Record LpFun := Build_LpFun { lp_fun :> X -> R ; lp_fun_islp :: IsLp mu p lp_fun }.

  Definition lpf_zero : LpFun := Build_LpFun (fun _ => 0) _.

  Definition lpf_plus (f g : LpFun) : LpFun
    := Build_LpFun (fun x => f x + g x) (islp_plus mu p hp f g).

  Definition lpf_neg (f : LpFun) : LpFun := Build_LpFun (fun x => - f x) _.

  Definition lpf_scal (c : R) (f : LpFun) : LpFun := Build_LpFun (fun x => c * f x) _.

  Definition lpf_minus (f g : LpFun) : LpFun
    := Build_LpFun (fun x => f x - g x) (islp_minus mu p hp f g).

  Example lpf_plus_at (f g : LpFun) (x : X) : lpf_plus f g x = f x + g x := idpath.

  (** * 2. The quotient and its operations *)

  Definition lp_rel (f g : LpFun) : Type := ae_eq mu f g.

  Definition Lp : Type := Quotient lp_rel.

  Definition lp_class (f : LpFun) : Lp := class_of lp_rel f.

  Definition lp_zero : Lp := lp_class lpf_zero.

  Definition lp_plus : Lp -> Lp -> Lp
    := Quotient_rec2 lp_rel Lp (fun f g => lp_class (lpf_plus f g))
         (fun f f' g e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => t + g x) q) e))
         (fun f g g' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => f x + t) q) e)).

  Definition lp_neg : Lp -> Lp
    := Quotient_rec lp_rel Lp (fun f => lp_class (lpf_neg f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => - t) q) e)).

  Definition lp_scal (c : R) : Lp -> Lp
    := Quotient_rec lp_rel Lp (fun f => lp_class (lpf_scal c f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => c * t) q) e)).

  Example lp_plus_class (f g : LpFun)
    : lp_plus (lp_class f) (lp_class g) = lp_class (lpf_plus f g) := idpath.

  Lemma lp_class_eq (f g : LpFun) (h : ae_eq mu f g) : lp_class f = lp_class g.
  Proof. exact (@qglue _ lp_rel f g h). Qed.

  (** * 3. The norm *)

  Definition lp_qnorm : Lp -> R
    := Quotient_rec lp_rel R (fun f => lp_norm mu p f) (fun f g e => lp_norm_ae_eq mu p f g e).

  Example lp_qnorm_class (f : LpFun) : lp_qnorm (lp_class f) = lp_norm mu p f := idpath.

  Lemma lp_qnorm_nonneg (u : Lp) : 0 ≤ lp_qnorm u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f. exact (lp_norm_nonneg mu p f).
  Qed.

  Lemma lp_qnorm_zero : lp_qnorm lp_zero = 0.
  Proof. exact (lp_norm_zero mu p). Qed.

  Theorem lp_qnorm_scal (c : R) (u : Lp) : lp_qnorm (lp_scal c u) = Rabs c * lp_qnorm u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f. exact (lp_norm_scal mu p hp0 c f).
  Qed.

  Theorem lp_qnorm_plus (u v : Lp) : lp_qnorm (lp_plus u v) ≤ lp_qnorm u + lp_qnorm v.
  Proof.
    revert u v. srapply Quotient_ind2_hprop. intros f g. exact (minkowski mu p hp f g).
  Qed.

  Theorem lp_qnorm_eq_zero (u : Lp) (z : lp_qnorm u = 0) : u = lp_zero.
  Proof.
    revert u z. srapply Quotient_ind_hprop. intros f z.
    exact (@qglue _ lp_rel f lpf_zero (ae_zero_of_lp_norm mu p hp0 f z)).
  Qed.

  (** * 4. The metric, and the representatives of equal classes *)

  Definition lp_dist : Lp -> Lp -> R
    := Quotient_rec2 lp_rel R (fun f g => lp_norm mu p (lpf_minus f g))
         (fun f f' g e => lp_norm_ae_eq mu p _ _ (ae_mono mu _ _ (fun x q => ap (fun t => t - g x) q) e))
         (fun f g g' e => lp_norm_ae_eq mu p _ _ (ae_mono mu _ _ (fun x q => ap (fun t => f x - t) q) e)).

  Example lp_dist_class (f g : LpFun)
    : lp_dist (lp_class f) (lp_class g) = lp_norm mu p (fun x => f x - g x) := idpath.

  Global Instance ismetric_lp : IsMetric lp_dist.
  Proof.
    split.
    - srapply Quotient_ind_hprop. intros f.
      refine (lp_norm_of_ae_zero mu p _ (ae_of_all mu _ _)). intros x. cbn. ring_paths.
    - srapply Quotient_ind2_hprop. intros f g z.
      refine (@qglue _ lp_rel f g (ae_mono mu _ _ _ (ae_zero_of_lp_norm mu p hp0 (lpf_minus f g) z))).
      intros x e. cbn in e. refine (_ @ ap (fun t => t + g x) e @ _); ring_paths.
    - srapply Quotient_ind2_hprop. intros f g.
      change (lp_norm mu p (fun x => f x - g x) = lp_norm mu p (fun x => g x - f x)).
      rewrite <- (lp_norm_opp mu p (fun x => g x - f x)).
      refine (ap (lp_norm mu p) (path_forall _ _ _)). intros x. ring_paths.
    - srapply Quotient_ind3_hprop. intros f g h.
      change (lp_norm mu p (fun x => f x - h x)
              ≤ lp_norm mu p (fun x => f x - g x) + lp_norm mu p (fun x => g x - h x)).
      pose proof (minkowski mu p hp (lpf_minus f g) (lpf_minus g h)) as M. cbn in M.
      refine (Rle_rewrite_l _ M). refine (ap (lp_norm mu p) (path_forall _ _ _)).
      intros x. ring_paths.
  Qed.

  (** Two classes are equal only when their representatives agree almost everywhere: the
      distance between them vanishes. *)
  Theorem ae_eq_of_lp_class (f g : LpFun) (e : lp_class f = lp_class g) : ae_eq mu f g.
  Proof.
    assert (z : lp_dist (lp_class f) (lp_class g) = 0).
    { rewrite e. refine (lp_norm_of_ae_zero mu p _ (ae_of_all mu _ _)). intros x. cbn. ring_paths. }
    refine (ae_mono mu _ _ _ (ae_zero_of_lp_norm mu p hp0 (lpf_minus f g) z)).
    intros x q. cbn in q. refine (_ @ ap (fun t => t + g x) q @ _); ring_paths.
  Qed.

End LpSpace.
