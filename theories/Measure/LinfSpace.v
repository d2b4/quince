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

    Provenance: FormalML; module ProbTheory/RandomVariableLinf (`LiRRV`,
    `LiRRV_eq`, `LiRRVq` and its operations and norm laws, lines 1000-1400
    read; `LiRRVq` at lines 1424-1650 read in the audit of 2026-11-07); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2634 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Metric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable AlmostEverywhere EssentialSup LinfIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LinfSpace.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. [L∞] functions as a type *)

  Record LinfFun `{lem : ExcludedMiddle} `{ua : Univalence}
      := Build_LinfFun { linf_fun :> X -> R ; linf_fun_islinf :: IsLinf mu linf_fun }.
  Arguments Build_LinfFun {lem ua} linf_fun linf_fun_islinf.

  Definition linff_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : LinfFun := Build_LinfFun (fun _ => 0) _.

  Definition linff_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f g : LinfFun) : LinfFun := Build_LinfFun (fun x => f x + g x) _.

  Definition linff_neg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f : LinfFun) : LinfFun := Build_LinfFun (fun x => - f x) _.

  Definition linff_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (c : R) (f : LinfFun) : LinfFun := Build_LinfFun (fun x => c * f x) _.

  Definition linff_minus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f g : LinfFun) : LinfFun := Build_LinfFun (fun x => f x - g x) _.

  Example linff_plus_at `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f g : LinfFun) (x : X) : linff_plus f g x = f x + g x := idpath.

  (** * 2. The quotient and its operations *)

  Definition linf_rel `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : LinfFun) : Type := ae_eq mu f g.

  Definition Linf `{lem : ExcludedMiddle} `{ua : Univalence} : Type := Quotient linf_rel.

  Definition linf_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : LinfFun) : Linf := class_of linf_rel f.

  Definition linf_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : Linf := linf_class linff_zero.

  Definition linf_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : Linf -> Linf -> Linf
    := Quotient_rec2 linf_rel Linf (fun f g => linf_class (linff_plus f g))
         (fun f f' g e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => t + g x) q) e))
         (fun f g g' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => f x + t) q) e)).

  Definition linf_neg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : Linf -> Linf
    := Quotient_rec linf_rel Linf (fun f => linf_class (linff_neg f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => - t) q) e)).

  Definition linf_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (c : R) : Linf -> Linf
    := Quotient_rec linf_rel Linf (fun f => linf_class (linff_scal c f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => c * t) q) e)).

  Example linf_plus_class `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f g : LinfFun)
    : linf_plus (linf_class f) (linf_class g) = linf_class (linff_plus f g) := idpath.

  (** * 3. The norm *)

  Definition linf_qnorm `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : Linf -> R
    := Quotient_rec linf_rel R (fun f => linf_norm mu f)
         (fun f g e => linf_norm_ae_eq mu f g e).

  Example linf_qnorm_class `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f : LinfFun) : linf_qnorm (linf_class f) = linf_norm mu f := idpath.

  Lemma linf_qnorm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (u : Linf) : 0 ≤ linf_qnorm u.
  Proof. revert u. srapply Quotient_ind_hprop. intros f. exact (linf_norm_nonneg mu f). Qed.

  Theorem linf_qnorm_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (c : R) (u : Linf) : linf_qnorm (linf_scal c u) = Rabs c * linf_qnorm u.
  Proof. revert u. srapply Quotient_ind_hprop. intros f. exact (linf_norm_scal mu c f). Qed.

  Theorem linf_qnorm_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (u v : Linf) : linf_qnorm (linf_plus u v) ≤ linf_qnorm u + linf_qnorm v.
  Proof.
    revert u v. srapply Quotient_ind2_hprop. intros f g. exact (linf_norm_plus mu f g).
  Qed.

  Theorem linf_qnorm_eq_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (u : Linf) (z : linf_qnorm u = 0) : u = linf_zero.
  Proof.
    revert u z. srapply Quotient_ind_hprop. intros f z.
    exact (@qglue _ linf_rel f linff_zero (ae_zero_of_linf_norm mu f z)).
  Qed.

  (** * 4. The metric *)

  Definition linf_dist `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : Linf -> Linf -> R
    := Quotient_rec2 linf_rel R (fun f g => linf_norm mu (linff_minus f g))
         (fun f f' g e => linf_norm_ae_eq mu _ _
                            (ae_mono mu _ _ (fun x q => ap (fun t => t - g x) q) e))
         (fun f g g' e => linf_norm_ae_eq mu _ _
                            (ae_mono mu _ _ (fun x q => ap (fun t => f x - t) q) e)).

  Example linf_dist_class `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (f g : LinfFun)
    : linf_dist (linf_class f) (linf_class g) = linf_norm mu (fun x => f x - g x) := idpath.

  Global Instance ismetric_linf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      : IsMetric linf_dist.
  Proof.
    split.
    - srapply Quotient_ind_hprop. intros f.
      refine (linf_norm_of_ae_zero mu _ (ae_of_all mu _ _)). intros x. cbn. cring_paths.
    - srapply Quotient_ind2_hprop. intros f g z.
      refine (@qglue _ linf_rel f g
                (ae_mono mu _ _ _ (ae_zero_of_linf_norm mu (linff_minus f g) z))).
      intros x e. cbn in e. refine (_ @ ap (fun t => t + g x) e @ _); cring_paths.
    - srapply Quotient_ind2_hprop. intros f g.
      change (linf_norm mu (fun x => f x - g x) = linf_norm mu (fun x => g x - f x)).
      rewrite <- (linf_norm_opp mu (fun x => g x - f x)).
      refine (linf_norm_ae_eq mu _ _ (ae_of_all mu _ _)). intros x. cring_paths.
    - srapply Quotient_ind3_hprop. intros f g h.
      change (linf_norm mu (fun x => f x - h x)
              ≤ linf_norm mu (fun x => f x - g x) + linf_norm mu (fun x => g x - h x)).
      refine (Rle_rewrite_l _ (linf_norm_plus mu (fun x => f x - g x) (fun x => g x - h x))).
      refine (linf_norm_ae_eq mu _ _ (ae_of_all mu _ _)). intros x. cring_paths.
  Qed.

End LinfSpace.

Arguments Build_LinfFun {X H} mu {lem ua} linf_fun linf_fun_islinf.
