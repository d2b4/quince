(** The space [L∞]. [Linf] is the quotient of the [L∞] functions by
    almost-everywhere equality, over the kernel's set quotient. Zero,
    sums, negation and scaling descend to it, and so does the essential
    supremum, which is absolutely homogeneous, subadditive and zero
    only at the class of zero. The distance [‖f - g‖∞] makes [Linf] a
    metric space.

    Re-proved from FormalML ProbTheory/RandomVariableLinf ([LiRRV],
    [LiRRV_eq], [LiRRVq], [LiRRVq_plus], [LiRRVq_scale], [LiRRVq_opp],
    [LiRRVq_norm] and its laws; the module names no author; IBM's
    FormalML project).
    Changes: over any [[0, ∞]]-valued measure; the kernel's
    [Colimits.Quotient] in place of FormalML's [quot]; the metric an
    [IsMetric] of section 12 rather than a Coquelicot uniform space;
    the symmetry and triangle laws through [linf_norm_ae_eq] applied to
    pointwise equal functions, so no function extensionality is
    needed for the instances.

    Contents:
    1. [L∞] functions as a type
    2. The quotient and its operations
    3. The norm
    4. The metric

    Layer: Measure.
    Dependencies: EssentialSup, LinfIntegrable, AlmostEverywhere,
    Integrable, MeasurableReal, Measure, Borel, MeasurableMap,
    SigmaAlgebra, ExtendedReal; Topology Metric; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities, Abs; Hierarchy Operations,
    Notations, Orders, OrderedRing; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Colimits.Quotient.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Metric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable AlmostEverywhere EssentialSup LinfIntegrable.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LinfSpace.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** * 1. [L∞] functions as a type *)

  Record LinfFun := Build_LinfFun { linf_fun :> X -> R ; linf_fun_islinf :: IsLinf mu linf_fun }.

  Definition linff_zero : LinfFun := Build_LinfFun (fun _ => 0) _.

  Definition linff_plus (f g : LinfFun) : LinfFun := Build_LinfFun (fun x => f x + g x) _.

  Definition linff_neg (f : LinfFun) : LinfFun := Build_LinfFun (fun x => - f x) _.

  Definition linff_scal (c : R) (f : LinfFun) : LinfFun := Build_LinfFun (fun x => c * f x) _.

  Definition linff_minus (f g : LinfFun) : LinfFun := Build_LinfFun (fun x => f x - g x) _.

  Example linff_plus_at (f g : LinfFun) (x : X) : linff_plus f g x = f x + g x := idpath.

  (** * 2. The quotient and its operations *)

  Definition linf_rel (f g : LinfFun) : Type := ae_eq mu f g.

  Definition Linf : Type := Quotient linf_rel.

  Definition linf_class (f : LinfFun) : Linf := class_of linf_rel f.

  Definition linf_zero : Linf := linf_class linff_zero.

  Definition linf_plus : Linf -> Linf -> Linf
    := Quotient_rec2 linf_rel Linf (fun f g => linf_class (linff_plus f g))
         (fun f f' g e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => t + g x) q) e))
         (fun f g g' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => f x + t) q) e)).

  Definition linf_neg : Linf -> Linf
    := Quotient_rec linf_rel Linf (fun f => linf_class (linff_neg f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => - t) q) e)).

  Definition linf_scal (c : R) : Linf -> Linf
    := Quotient_rec linf_rel Linf (fun f => linf_class (linff_scal c f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => c * t) q) e)).

  Example linf_plus_class (f g : LinfFun)
    : linf_plus (linf_class f) (linf_class g) = linf_class (linff_plus f g) := idpath.

  (** * 3. The norm *)

  Definition linf_qnorm : Linf -> R
    := Quotient_rec linf_rel R (fun f => linf_norm mu f)
         (fun f g e => linf_norm_ae_eq mu f g e).

  Example linf_qnorm_class (f : LinfFun) : linf_qnorm (linf_class f) = linf_norm mu f := idpath.

  Lemma linf_qnorm_nonneg (u : Linf) : 0 ≤ linf_qnorm u.
  Proof. revert u. srapply Quotient_ind_hprop. intros f. exact (linf_norm_nonneg mu f). Qed.

  Theorem linf_qnorm_scal (c : R) (u : Linf) : linf_qnorm (linf_scal c u) = Rabs c * linf_qnorm u.
  Proof. revert u. srapply Quotient_ind_hprop. intros f. exact (linf_norm_scal mu c f). Qed.

  Theorem linf_qnorm_plus (u v : Linf) : linf_qnorm (linf_plus u v) ≤ linf_qnorm u + linf_qnorm v.
  Proof.
    revert u v. srapply Quotient_ind2_hprop. intros f g. exact (linf_norm_plus mu f g).
  Qed.

  Theorem linf_qnorm_eq_zero (u : Linf) (z : linf_qnorm u = 0) : u = linf_zero.
  Proof.
    revert u z. srapply Quotient_ind_hprop. intros f z.
    exact (@qglue _ linf_rel f linff_zero (ae_zero_of_linf_norm mu f z)).
  Qed.

  (** * 4. The metric *)

  Definition linf_dist : Linf -> Linf -> R
    := Quotient_rec2 linf_rel R (fun f g => linf_norm mu (linff_minus f g))
         (fun f f' g e => linf_norm_ae_eq mu _ _
                            (ae_mono mu _ _ (fun x q => ap (fun t => t - g x) q) e))
         (fun f g g' e => linf_norm_ae_eq mu _ _
                            (ae_mono mu _ _ (fun x q => ap (fun t => f x - t) q) e)).

  Example linf_dist_class (f g : LinfFun)
    : linf_dist (linf_class f) (linf_class g) = linf_norm mu (fun x => f x - g x) := idpath.

  Global Instance ismetric_linf : IsMetric linf_dist.
  Proof.
    split.
    - srapply Quotient_ind_hprop. intros f.
      refine (linf_norm_of_ae_zero mu _ (ae_of_all mu _ _)). intros x. cbn. ring_paths.
    - srapply Quotient_ind2_hprop. intros f g z.
      refine (@qglue _ linf_rel f g
                (ae_mono mu _ _ _ (ae_zero_of_linf_norm mu (linff_minus f g) z))).
      intros x e. cbn in e. refine (_ @ ap (fun t => t + g x) e @ _); ring_paths.
    - srapply Quotient_ind2_hprop. intros f g.
      change (linf_norm mu (fun x => f x - g x) = linf_norm mu (fun x => g x - f x)).
      rewrite <- (linf_norm_opp mu (fun x => g x - f x)).
      refine (linf_norm_ae_eq mu _ _ (ae_of_all mu _ _)). intros x. ring_paths.
    - srapply Quotient_ind3_hprop. intros f g h.
      change (linf_norm mu (fun x => f x - h x)
              ≤ linf_norm mu (fun x => f x - g x) + linf_norm mu (fun x => g x - h x)).
      refine (Rle_rewrite_l _ (linf_norm_plus mu (fun x => f x - g x) (fun x => g x - h x))).
      refine (linf_norm_ae_eq mu _ _ (ae_of_all mu _ _)). intros x. ring_paths.
  Qed.

End LinfSpace.
