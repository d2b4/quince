(** Continuity of maps from a metric space into a normed module. A map [f : X -> F] is
    continuous for the metric topologies of [dX] and of [F]'s norm exactly when it is in the
    epsilon-delta sense ([continuous_normed_iff]). Sums, opposites, scalar multiples and
    constants of continuous maps are continuous, and so is [x ↦ ‖f x‖]
    ([continuous_norm_comp]), by the reverse triangle inequality.

    Original; the statements are the textbook ones, with Topology/RealContinuous's real-valued
    case as the model. Lebl, *Basic Analysis II*, version 6.3, Exercise 11.2.3, p. 151, takes
    the continuous maps [C(X, C)] to be a vector space; the closure lemmas here prove it, for
    any metric space [X] and any normed module.

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Metric MetricLimit RealMetric RealContinuous
  LinearFunctional.
From Quince.Functional Require Import Normed.

Local Open Scope hierarchy_scope.

Section Continuity.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}.

  #[local] Instance open_X : Open X := open_metric dX.
  #[local] Instance open_F : Open F := open_metric (norm_dist nF).

  Definition continuous_normed_at (f : X -> F) (x : X) : Type
    := forall e : R, 0 < e
       -> merely {r : R & (0 < r) * (forall y, dX x y < r -> nF (f x - f y) < e)}%type.

  Lemma continuous_normed_iff `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> F)
    : IsContinuous f <-> (forall x, continuous_normed_at f x).
  Proof.
    split.
    - intros c x. exact (fst (continuous_at_metric_iff dX (norm_dist nF) f x)
                           (fst (continuous_metric_iff dX f) c x)).
    - intros c. apply (snd (continuous_metric_iff dX f)). intros x.
      exact (snd (continuous_at_metric_iff dX (norm_dist nF) f x) (c x)).
  Qed.

  (** Two moduli give a common one, their minimum. *)
  Lemma continuous_normed_two `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> F) (cf : IsContinuous f) (cg : IsContinuous g) (x : X)
    (e : R) (he : 0 < e)
    : merely {r : R & (0 < r)
               * (forall y, dX x y < r -> (nF (f x - f y) < e) * (nF (g x - g y) < e))}%type.
  Proof.
    pose proof (fst (continuous_normed_iff f) cf x e he) as a.
    pose proof (fst (continuous_normed_iff g) cg x e he) as b.
    strip_truncations. destruct a as [r [hr a]], b as [s [hs b]].
    refine (tr (Rmin r s; (Rmin_pos _ _ hr hs, fun y hy => (a y _, b y _)))).
    - exact (Rlt_le_trans _ _ _ hy (Rmin_l r s)).
    - exact (Rlt_le_trans _ _ _ hy (Rmin_r r s)).
  Qed.

  Lemma continuous_normed_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> F) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x + g x).
  Proof.
    apply (snd (continuous_normed_iff _)). intros x e he.
    pose proof (continuous_normed_two f g cf cg x (e / 2) (Rhalf_pos e he)) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y hy => _))).
    destruct (h y hy) as [a b].
    rewrite (abgroup_minus_interchange (op := plus)).
    refine (Rle_lt_trans _ _ _ (normed_triangle (abs := abs) _ _)
              (Rlt_rewrite_r (Rhalf_sum e) (Rplus_lt_compat _ _ _ _ a b))).
  Qed.

  Lemma continuous_normed_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> F) (cf : IsContinuous f)
    : IsContinuous (fun x => - f x).
  Proof.
    apply (snd (continuous_normed_iff _)). intros x e he.
    pose proof (fst (continuous_normed_iff f) cf x e he) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y hy => _))).
    rewrite <- (group_inv_op (op := plus)), (normed_neg abs nF), (abgroup_comm (op := plus)).
    exact (h y hy).
  Qed.

  Lemma continuous_normed_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : K) (f : X -> F) (cf : IsContinuous f)
    : IsContinuous (fun x => scalar c (f x)).
  Proof.
    apply (snd (continuous_normed_iff _)). intros x e he.
    pose proof (absval_nonneg (abs := abs) c) as hc.
    assert (p : 0 < e / (abs c + 1)) by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < abs c + 1)).
    pose proof (fst (continuous_normed_iff f) cf x _ p) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y hy => _))).
    rewrite <- (scalar_neg_r c), <- (scalar_plus_r c), (normed_scalar (abs := abs)).
    exact (mult_lt_of_lt_div (abs c) e _ hc he (h y hy)).
  Qed.

  Lemma continuous_normed_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : F) : IsContinuous (fun _ : X => v).
  Proof.
    apply (snd (continuous_normed_iff _)). intros x e he.
    refine (tr (1; (Rlt_0_1, fun y _ => _))).
    rewrite (group_inv_r (op := plus)), (normed_norm_zero abs nF). exact he.
  Qed.

  (** [x ↦ ‖f x‖] is continuous, by the reverse triangle inequality. *)
  Lemma continuous_norm_comp `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> F) (cf : IsContinuous f)
    : @IsContinuous X R open_X open_R (fun x => nF (f x)).
  Proof.
    apply (snd (continuous_real_iff dX _)). intros x e he.
    pose proof (fst (continuous_normed_iff f) cf x e he) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y hy => _))).
    refine (Rle_lt_trans _ _ _ (normed_triangle_inv abs nF (f y) (f x)) _).
    rewrite (normed_minus_sym abs nF). exact (h y hy).
  Qed.

End Continuity.

Example continuous_normed_at_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) (f : X -> R) (x : X)
  : continuous_normed_at dX Rabs f x
    = forall e : R, 0 < e
      -> merely {r : R & (0 < r) * (forall y, dX x y < r -> Rabs (f x - f y) < e)}%type
  := idpath.
