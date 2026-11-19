(** The sup metric on real functions over a finite type. For a finite
    type [X], the distance [sup_dist f g] between [f, g : X -> R] is the
    maximum over [X] of [|f x - g x|] (Analysis/FiniteMax's [fmax]). It
    bounds each coordinate distance and is the least non-negative bound
    of them; it is a metric under [Funext], and a complete one: a
    sequence Cauchy for it is Cauchy in each coordinate, its coordinate
    limits form a function, and the sequence tends to it uniformly.
    Example: over [Fin 1] it is the distance of the two values.

    Original; Mathlib's (commit 56a00585) [dist_pi_def]
    (Topology.MetricSpace.Pseudo.Pi, the distance on a finite product
    the supremum of the coordinate distances) and [Pi.complete]
    (Topology.UniformSpace.Pi, products of complete spaces complete)
    gave the statement shapes only. FormalML's CertRL/mdp ([Rmax_norm], [Rfct_UniformSpace],
    [Rfct_CompleteSpace]) builds the same space over Coquelicot's
    uniform spaces; none of its proofs is used.

    Contents:
    1. The sup distance
    2. The metric
    3. Completeness
    4. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteMax.
From Quince.Topology Require Import Metric MetricLimit RealMetric CompleteMetric.
Local Open Scope hierarchy_scope.

Section SupMetric.

  Context {X : Type} `{Finite X}.

  (** * 1. The sup distance *)

  Definition sup_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) : R := fmax (fun x => Rdist (f x) (g x)).

  Lemma sup_dist_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) : 0 ≤ sup_dist f g.
  Proof. exact (fmax_nonneg _). Qed.

  Lemma coord_le_sup_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (x : X) : Rdist (f x) (g x) ≤ sup_dist f g.
  Proof. exact (fmax_ge (fun x => Rdist (f x) (g x)) x). Qed.

  Lemma sup_dist_le `{lem : ExcludedMiddle} `{ua : Univalence} (f g : X -> R) (c : R) (hc : 0 ≤ c)
    (h : forall x, Rdist (f x) (g x) ≤ c)
    : sup_dist f g ≤ c.
  Proof. exact (fmax_le _ c hc h). Qed.

  (** * 2. The metric *)

  Global Instance ismetric_sup_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} : IsMetric sup_dist.
  Proof.
    split.
    - intros f. exact (fmax_ext _ _ (fun x => Rdist_eq (f x)) @ fmax_zero).
    - intros f g e. apply path_forall. intros x.
      exact (fst (Rdist_refl _ _) (fmax_eq_0 _ (fun y => Rdist_pos (f y) (g y)) e x)).
    - intros f g. exact (fmax_ext _ _ (fun x => Rdist_sym (f x) (g x))).
    - intros f g h. apply sup_dist_le.
      + pose proof (sup_dist_nonneg f g). pose proof (sup_dist_nonneg g h). linarith.
      + intros x. refine (Rle_trans _ _ _ (Rdist_tri (f x) (h x) (g x)) _).
        exact (Rplus_le_compat _ _ _ _ (coord_le_sup_dist f g x) (coord_le_sup_dist g h x)).
  Qed.

  (** * 3. Completeness *)

  Lemma iscauchy_coord_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X -> R) (c : IsCauchy sup_dist u) (x : X)
    : IsCauchy Rdist (fun m => u m x).
  Proof.
    intros e p. pose proof (c e p) as h. strip_truncations. destruct h as [N h].
    exact (tr (N; fun k m hk hm => Rle_lt_trans _ _ _ (coord_le_sup_dist _ _ x) (h k m hk hm))).
  Qed.

  Global Instance iscomplete_sup_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} : IsComplete sup_dist.
  Proof.
    intros u c.
    pose (l := fun x => lim_complete Rdist (fun m => u m x) (iscauchy_coord_sup u c x)).
    refine (tr ((fun x => (l x).1); _)).
    apply (snd (is_lim_sequence_metric_iff sup_dist u _)). intros e p.
    assert (p2 : 0 < e / 2) by linarith.
    pose proof (c (e / 2) p2) as h. strip_truncations. destruct h as [N h].
    assert (p4 : 0 < e / 4) by linarith.
    assert (q : e / 4 + e / 2 < e) by linarith.
    refine (tr (N; fun n hn => Rle_lt_trans _ _ _ _ q)).
    apply sup_dist_le; [linarith |]. intros x.
    pose proof (fst (is_lim_sequence_metric_iff Rdist _ _) (l x).2 (e / 4) p4) as hx.
    strip_truncations. destruct hx as [M hx].
    refine (Rle_trans _ _ _ (Rdist_tri _ _ (u (N + M)%nat x)) _).
    apply Rlt_le_incl. refine (Rplus_lt_compat _ _ _ _ (hx _ (leq_add_l _ _)) _).
    exact (Rle_lt_trans _ _ _ (coord_le_sup_dist _ _ x) (h _ _ (leq_add_r _ _) hn)).
  Qed.

End SupMetric.

(** * 4. Examples *)

Example sup_dist_fin_one `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
  : sup_dist (fun _ : Fin 1 => a) (fun _ => b) = Rdist a b.
Proof. exact (fmax_const _ (Rdist_pos a b)). Qed.
