(** Products and quotients of continuous real functions on any topological space.
    [continuous_space_comp] composes a continuous [f : X -> R] with a map
    [h : R -> R] that is continuous at each value of [f]: the preimage
    of an open [V] is the union of the level-set intervals
    [c - e < f x < c + e] whose image under [h] lies in [V]. Absolute
    values, squares and reciprocals follow, and products by
    [f g = ((f + g)^2 - f^2 - g^2) / 2], as RealContinuousMult does on a
    metric space.

    Original. The inputs are Analysis Continuity's and Reciprocal's
    pointwise continuity of maps of [R], and RealSpace's level sets.

    Contents:
    1. Composition with a map of [R]
    2. Absolute values and products
    3. Reciprocals and quotients

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations Subsets CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Reciprocal.
From Quince.Topology Require Import Space Metric RealMetric RealContinuous RealSpace.

Local Open Scope hierarchy_scope.

Section RealSpaceMult.

  #[local] Existing Instance open_R.

  (** * 1. Composition with a map of [R] *)

  Lemma continuous_space_comp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X} (h : R -> R) (f : X -> R) (cf : IsContinuous f)
    (ch : forall x, continuity_pt h (f x))
    : IsContinuous (fun x => h (f x)).
  Proof.
    intros V oV.
    pose (I := {ce : R * R & forall t, Rdist t (fst ce) < snd ce -> V (h t)}).
    refine (open_of_cover (preimage (fun x => h (f x)) V)
              (fun i : I => (fun x => Build_HProp (fst i.1 - snd i.1 < f x))
                            ⊓ (fun x => Build_HProp (f x < fst i.1 + snd i.1))) _ _ _).
    - intros i. exact (open_meet _ _ (open_level_gt f cf _) (open_level_lt f cf _)).
    - intros [[c e] s] x [h1 h2]. apply s. cbn in *. apply Rdist_lt_of_bounds; assumption.
    - intros x v. pose proof (fst (open_metric_iff Rdist V) oV (h (f x)) v) as b.
      strip_truncations. destruct b as [e [pe s]].
      pose proof (ch x e pe) as n. strip_truncations. destruct n as [dl [pd hd]].
      assert (k : forall t, Rdist t (f x) < dl -> V (h t)).
      { intros t lt. apply s. cbn. destruct (R_decpaths t (f x)) as [q | q].
        - rewrite q, Rdist_eq. exact pe.
        - rewrite Rdist_sym. exact (hd t q lt). }
      refine (tr (((f x, dl); k); _)). cbn. split; linarith.
  Qed.

  (** * 2. Absolute values and products *)

  Lemma continuous_space_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => Rabs (f x)).
  Proof.
    pose proof (continuous_real_abs Rdist idmap continuous_idmap) as c.
    exact (continuous_compose f Rabs).
  Qed.

  Lemma continuous_space_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X} (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => f x * f x).
  Proof.
    exact (continuous_space_comp (fun t => t * t) f cf
             (fun x => continuity_pt_mult _ _ (f x) (continuity_pt_id _) (continuity_pt_id _))).
  Qed.

  Lemma continuous_space_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x * g x).
  Proof.
    assert (e : (fun x => / 2 * ((f x + g x) * (f x + g x) - f x * f x - g x * g x))
                = (fun x => f x * g x)).
    { apply path_forall. intro x. cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
    rewrite <- e. apply continuous_space_scal.
    repeat apply continuous_space_minus; apply continuous_space_sq; try assumption.
    exact (continuous_space_plus f g cf cg).
  Qed.

  (** * 3. Reciprocals and quotients *)

  Lemma continuous_space_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X}
      (f : X -> R) (cf : IsContinuous f) (hf : forall x, f x <> 0)
    : IsContinuous (fun x => / f x).
  Proof.
    exact (continuous_space_comp (fun t => / t) f cf
             (fun x => continuity_pt_inv (fun t => t) (f x) (hf x) (continuity_pt_id _))).
  Qed.

  Lemma continuous_space_div `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    (hg : forall x, g x <> 0)
    : IsContinuous (fun x => f x / g x).
  Proof. exact (continuous_space_mult f _ cf (continuous_space_inv g cg hg)). Qed.

End RealSpaceMult.

(** On [R] itself, the absolute value is continuous. *)
Example continuous_space_abs_R `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsContinuous (fun t : R => Rabs t)
  := continuous_space_abs idmap continuous_idmap.
