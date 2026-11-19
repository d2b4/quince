(** Products and reciprocals of continuous real functions on a metric
    space. A continuous real function followed by a map of [R] that is
    continuous at each of its values is continuous
    ([continuous_real_comp]). Squares are continuous, so products are,
    through [x y = ((x + y)² - x² - y²) / 2]
    ([continuous_real_mult]); the reciprocal is continuous at each
    nonzero point, so the reciprocal of a continuous function without
    zeros is continuous ([continuous_real_inv]), and so is a quotient
    by one ([continuous_real_div]).

    Original; the statements are the textbook ones (Rudin, Principles of
    Mathematical Analysis, 4.9), with Mathlib's [Continuous.mul] and
    [Continuous.inv₀] read for the shapes, as RealContinuous was.

    Contents:
    1. Composition with a map of [R]
    2. Products
    3. Reciprocals and quotients

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Dist.
From Quince.Analysis Require Import Continuity Reciprocal.
From Quince.Topology Require Import Space FilterLimit Metric MetricLimit RealMetric RealContinuous.

Local Open Scope hierarchy_scope.

Section RealContinuousMult.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Existing Instance open_R.

  (** * 1. Composition with a map of [R] *)

  Lemma continuous_real_comp `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (f : X -> R) (cf : IsContinuous f)
    (ch : forall x, continuity_pt h (f x))
    : IsContinuous (fun x => h (f x)).
  Proof.
    apply (snd (continuous_metric_iff d _)). intro x.
    exact (continuous_at_compose f h x (fst (continuous_metric_iff d f) cf x)
             (fst (continuity_pt_iff h (f x)) (ch x))).
  Qed.

  (** * 2. Products *)

  Lemma continuous_real_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => f x * f x).
  Proof.
    exact (continuous_real_comp (fun t => t * t) f cf
             (fun x => continuity_pt_mult _ _ (f x) (continuity_pt_id _) (continuity_pt_id _))).
  Qed.

  Lemma continuous_real_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x * g x).
  Proof.
    assert (e : (fun x => / 2 * ((f x + g x) * (f x + g x) - f x * f x - g x * g x))
                = (fun x => f x * g x)).
    { apply path_forall. intro x. cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
    rewrite <- e. apply (continuous_real_scal d).
    repeat apply (continuous_real_minus d); apply continuous_real_sq; try assumption.
    exact (continuous_real_plus d f g cf cg).
  Qed.

  (** * 3. Reciprocals and quotients *)

  Lemma continuous_real_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f) (hf : forall x, f x <> 0)
    : IsContinuous (fun x => / f x).
  Proof.
    exact (continuous_real_comp (fun t => / t) f cf
             (fun x => continuity_pt_inv (fun t => t) (f x) (hf x) (continuity_pt_id _))).
  Qed.

  Lemma continuous_real_div `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    (hg : forall x, g x <> 0)
    : IsContinuous (fun x => f x / g x).
  Proof. exact (continuous_real_mult f _ cf (continuous_real_inv g cg hg)). Qed.

End RealContinuousMult.

(** The square function of [R] is continuous on [R] with its own metric. *)
Example continuous_square `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext}
  : @IsContinuous R R open_R open_R (fun t => t * t)
  := @continuous_real_sq _ R Rdist _ _ _ idmap _.
