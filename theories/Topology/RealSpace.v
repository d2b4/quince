(** Real functions on a topological space. A real function whose strict
    sublevel and superlevel sets [{g < a}] and [{a < g}] are open is
    continuous ([continuous_of_level_sets]), and those sets of a
    continuous function are open ([open_level_lt], [open_level_gt]).
    Through them, sums of continuous real functions are continuous
    ([continuous_space_plus]): [{f + g < a}] is the union over [r] of
    [{f < r} ∩ {g < a - r}]. Negatives, multiples and constants come by
    composing with continuous maps of [R]. A uniform limit of continuous
    real functions is continuous ([continuous_uniform_lim], under
    [ExcludedMiddle]), Badzioch's Proposition 11.6 for the metric space
    [R] in place of any metric space. Topology/RealContinuous proves the
    same facts on a metric space by moduli of continuity; here the
    domain is any space. The section takes [Univalence].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07):
    Proposition 11.6 (p. 72).

    Contents:
    1. Continuity from strict level sets
    2. Sums, negatives, multiples
    3. Uniform limits

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric RealMetric RealContinuous DistSet.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.

Section RealSpace.

  (** * 1. Continuity from strict level sets *)

  Definition open_level_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} (g : X -> R) (cg : IsContinuous g) (a : R)
    : is_open (fun x => Build_HProp (g x < a))
    := cg _ (open_R_lt a).

  Definition open_level_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} (g : X -> R) (cg : IsContinuous g) (a : R)
    : is_open (fun x => Build_HProp (a < g x))
    := cg _ (open_R_gt a).

  (** An open of [R] is a union of intervals [(c - e, c + e)], so its preimage is a union of
      meets of the two level sets. *)
  Lemma continuous_of_level_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X} (g : X -> R)
    (hlt : forall a, is_open (fun x => Build_HProp (g x < a)))
    (hgt : forall a, is_open (fun x => Build_HProp (a < g x)))
    : IsContinuous g.
  Proof.
    intros V oV.
    pose (I := {ce : R * R & subset (ball Rdist (fst ce) (snd ce)) V}).
    refine (open_of_cover (preimage g V)
              (fun i : I => (fun x => Build_HProp (fst i.1 - snd i.1 < g x))
                            ⊓ (fun x => Build_HProp (g x < fst i.1 + snd i.1))) _ _ _).
    - intros i. apply open_meet; [apply hgt | apply hlt].
    - intros [[c e] s] x [h1 h2]. apply s. cbn in *. unfold Rdist.
      apply Rabs_def1; linarith.
    - intros x v. pose proof (fst (open_metric_iff Rdist V) oV (g x) v) as h.
      strip_truncations. destruct h as [e [pe s]]. refine (tr (((g x, e); s); _)).
      cbn. split; linarith.
  Qed.

  (** * 2. Sums, negatives, multiples *)

  Lemma continuous_space_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x + g x).
  Proof.
    apply continuous_of_level_sets; intros a.
    - refine (open_of_cover _ (fun r : R => (fun x => Build_HProp (f x < r))
                                            ⊓ (fun x => Build_HProp (g x < a - r))) _ _ _).
      + intros r. exact (open_meet _ _ (open_level_lt f cf r) (open_level_lt g cg _)).
      + intros r x [h1 h2]. cbn in *. linarith.
      + intros x l. cbn in l. refine (tr (f x + (a - f x - g x) / 2; _)). cbn. split; linarith.
    - refine (open_of_cover _ (fun r : R => (fun x => Build_HProp (r < f x))
                                            ⊓ (fun x => Build_HProp (a - r < g x))) _ _ _).
      + intros r. exact (open_meet _ _ (open_level_gt f cf r) (open_level_gt g cg _)).
      + intros r x [h1 h2]. cbn in *. linarith.
      + intros x l. cbn in l. refine (tr (f x - (f x + g x - a) / 2; _)). cbn. split; linarith.
  Qed.

  Lemma continuous_space_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => - f x).
  Proof.
    pose proof (continuous_real_opp Rdist idmap continuous_idmap) as c.
    exact (continuous_compose f (fun t => - t)).
  Qed.

  Lemma continuous_space_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x - g x).
  Proof. exact (continuous_space_plus f _ cf (continuous_space_opp g cg)). Qed.

  Lemma continuous_space_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} (c : R) (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => c * f x).
  Proof.
    pose proof (continuous_real_scal Rdist c idmap continuous_idmap) as cc.
    exact (continuous_compose f (fun t => c * t)).
  Qed.

  Lemma continuous_space_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X} (c : R) : IsContinuous (fun _ : X => c).
  Proof. exact (continuous_const c). Qed.

  (** * 3. Uniform limits *)

  (** Badzioch's Proposition 11.6, with one [n] for each [e]: if [f n] is within [e] of [f]
      everywhere, [{f n < a - e}] lies in [{f < a}]. The bound is resized so that the
      index of the union is a small type. *)
  Lemma continuous_uniform_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Open X} `{H0 : !IsTopology X} (fn : nat -> X -> R)
    (cf : forall n, IsContinuous (fn n)) (f : X -> R)
    (h : forall e, 0 < e -> merely {n : nat & forall x, Rabs (fn n x - f x) < e})
    : IsContinuous f.
  Proof.
    pose (I := {ne : nat * R & resize_hprop (Build_HProp (forall x, Rabs (fn (fst ne) x - f x)
                                                                   < snd ne))}).
    assert (near : forall (i : I) x, Rabs (fn (fst i.1) x - f x) < snd i.1)
      by (intros i; exact (fst (resize_hprop_iff _) i.2)).
    assert (index : forall e, 0 < e -> merely {i : I & snd i.1 = e}).
    { intros e he. pose proof (h e he) as hn. strip_truncations. destruct hn as [n hn].
      exact (tr (((n, e); snd (resize_hprop_iff _) hn); idpath)). }
    apply continuous_of_level_sets; intros a.
    - refine (open_of_cover _ (fun i : I => fun x => Build_HProp (fn (fst i.1) x < a - snd i.1))
                _ _ _).
      + intros i. exact (open_level_lt _ (cf _) _).
      + intros i x l. destruct (Rabs_def2 _ _ (near i x)) as [n1 n2]. cbn in *. linarith.
      + intros x l. cbn in l. assert (p : 0 < (a - f x) / 2) by linarith.
        pose proof (index _ p) as hi. strip_truncations. destruct hi as [i e].
        refine (tr (i; _)). destruct (Rabs_def2 _ _ (near i x)) as [n1 n2]. cbn. rewrite e in *. linarith.
    - refine (open_of_cover _ (fun i : I => fun x => Build_HProp (a + snd i.1 < fn (fst i.1) x))
                _ _ _).
      + intros i. exact (open_level_gt _ (cf _) _).
      + intros i x l. destruct (Rabs_def2 _ _ (near i x)) as [n1 n2]. cbn in *. linarith.
      + intros x l. cbn in l. assert (p : 0 < (f x - a) / 2) by linarith.
        pose proof (index _ p) as hi. strip_truncations. destruct hi as [i e].
        refine (tr (i; _)). destruct (Rabs_def2 _ _ (near i x)) as [n1 n2]. cbn. rewrite e in *. linarith.
  Qed.

End RealSpace.

(** On [R] itself, a level set of the identity is a ray. *)
Example open_level_lt_R `{lem : ExcludedMiddle} `{ua : Univalence} (a : R)
  : is_open (fun y : R => Build_HProp (y < a))
  := open_level_lt idmap continuous_idmap a.
