(** Compact metric spaces, the constructive part: covering numbers and
    uniform continuity. A compact subset [K] of a metric space is
    totally bounded ([compact_totally_bounded]): for each [e > 0]
    finitely many points of [K] have every point of [K] within [e] of
    one of them. Every open cover of [K] has a Lebesgue number
    ([lebesgue_number]): a [δ > 0] such that the ball of radius [δ]
    about each point of [K] lies in one member of the cover. A
    continuous map from a compact metric space into a metric space is
    uniformly continuous ([heine_cantor]).

    The Lebesgue number is read off the cover directly: about each
    point of [K] some ball of radius [2 r] lies in a member, the balls
    of radius [r] cover [K], and the least radius of a finite subcover
    is a Lebesgue number, by the triangle inequality. Lebl proves the
    lemma instead for sequentially compact [K], by contradiction; this
    route takes no choice and no excluded middle. Heine-Cantor is
    Lebl's proof, with the Lebesgue number of the cover by the sets
    where [f] is within [e / 2] of its value at a point.

    Original, following Lebl, Basic Analysis I, version 6.3, Lemma
    7.4.10 (p. 282), Definition 7.5.10 and Theorem 7.5.11 (p. 291), for
    the statements. Sequential compactness, and with it completeness of
    a compact space, is [Topology/SeqCompact].

    Contents:
    1. Totally bounded subsets
    2. The Lebesgue number of an open cover
    3. Uniform continuity and the Heine-Cantor theorem

    Layer: Topology.
    Dependencies: Space, Metric, Compact, MetricCompact; Analysis
    Sequences; Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities;
    Hierarchy List, ListTheory, Operations, Notations, Orders,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import List ListTheory Operations Notations Orders
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Metric Compact MetricCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** A point listed by the first projection of a list of points of [K]
    is in [K]. *)
Lemma inlist_map_pr1 {X : Type} (K : X -> HProp) (l : list {y : X & K y}) (y : X)
  : InList y (list_map pr1 l) -> K y.
Proof.
  induction l as [| j l IH]; cbn.
  - intros [].
  - intros [p | h].
    + exact (transport K p j.2).
    + exact (IH h).
Qed.

Section CompactMetric.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 1. Totally bounded subsets *)

  Definition IsTotallyBounded (K : X -> HProp) : Type
    := forall e : R, 0 < e
       -> merely {l : list X & ((forall y, InList y l -> K y)
                                * (forall x, K x -> merely {y : X & (InList y l * (d y x < e))%type}))%type}.

  (** The balls of radius [e] about the points of [K] cover it. *)
  Theorem compact_totally_bounded (K : X -> HProp) (cK : IsCompact K) : IsTotallyBounded K.
  Proof.
    intros e p.
    pose proof (cK {y : X & K y} (fun j => ball d j.1 e) (fun j => open_ball d j.1 e)
                  (fun y k => tr ((y; k); ball_center d y e p))) as a.
    strip_truncations. destruct a as [l a].
    refine (tr (list_map pr1 l; (inlist_map_pr1 K l, fun x k => _))).
    pose proof (a x k) as b. strip_truncations. destruct b as [j [h b]].
    exact (tr (j.1; (inlist_map pr1 l j h, b))).
  Qed.

  (** * 2. The Lebesgue number of an open cover *)

  Theorem lebesgue_number (K : X -> HProp) (cK : IsCompact K) {I : Type}
    (U : I -> X -> HProp) (oU : forall i, is_open (U i)) (c : covers U K)
    : merely {δ : R & ((0 < δ)
                       * forall x, K x -> merely {i : I & subset (ball d x δ) (U i)})%type}.
  Proof.
    pose (J := {i : I & {x : X & {r : R & ((0 < r) * subset (ball d x (2 * r)) (U i))%type}}}).
    assert (cov : covers (fun j : J => ball d j.2.1 j.2.2.1) K).
    { intros x k. refine (Trunc_rec _ (c x k)). intros [i u].
      refine (Trunc_functor (-1) _ (fst (open_metric_iff d (U i)) (oU i) x u)).
      intros [r [pr sr]].
      assert (s2 : subset (ball d x (2 * (r / 2))) (U i)).
      { intros z b. apply sr. cbn in b |- *. linarith. }
      exact ((i; (x; (r / 2; (Rhalf_pos r pr, s2)))); ball_center d x _ (Rhalf_pos r pr)). }
    pose proof (cK J _ (fun j => open_ball d _ _) cov) as a. strip_truncations.
    destruct a as [l a].
    pose (r := fun j : J => j.2.2.1).
    refine (tr (list_rmin r l; (list_rmin_pos r (fun j => fst j.2.2.2) l, fun x k => _))).
    pose proof (a x k) as b. strip_truncations. destruct b as [j [h v]].
    refine (tr (j.1; fun z b => snd j.2.2.2 z _)).
    pose proof (list_rmin_le r j l h). pose proof (dist_tri j.2.1 x z).
    cbn in *; unfold r in *; linarith.
  Qed.

End CompactMetric.

(** * 3. Uniform continuity and the Heine-Cantor theorem *)

Definition uniformly_continuous {X Y : Type} (dX : X -> X -> R) (dY : Y -> Y -> R)
  (f : X -> Y) : Type
  := forall e : R, 0 < e
     -> merely {δ : R & ((0 < δ) * forall x y, dX x y < δ -> dY (f x) (f y) < e)%type}.

Section HeineCantor.

  Context {X Y : Type} (dX : X -> X -> R) `{!IsMetric dX} (dY : Y -> Y -> R) `{!IsMetric dY}.

  #[local] Instance open_X' : Open X := open_metric dX.
  #[local] Instance open_Y' : Open Y := open_metric dY.

  Theorem heine_cantor (cX : IsCompact (⊤ : X -> HProp)) (f : X -> Y) (cf : IsContinuous f)
    : uniformly_continuous dX dY f.
  Proof.
    intros e p.
    pose (U := fun c : X => preimage f (ball dY (f c) (e / 2))).
    pose proof (lebesgue_number dX ⊤ cX U (fun c => cf _ (open_ball dY _ _))
                  (fun c _ => tr (c; ball_center dY (f c) _ (Rhalf_pos e p)))) as h.
    strip_truncations. destruct h as [δ [q h]].
    refine (tr (δ; (q, fun x y b => _))).
    pose proof (h x tt) as k. strip_truncations. destruct k as [c s].
    pose proof (s x (ball_center dX x δ q)) as u. pose proof (s y b) as v.
    cbn in u, v. pose proof (dist_tri (f x) (f c) (f y)). pose proof (dist_sym (f x) (f c)).
    linarith.
  Qed.

End HeineCantor.

(** * 4. Examples *)

Example istotallybounded_at {X : Type} (d : X -> X -> R) (K : X -> HProp)
  : IsTotallyBounded d K
    = forall e : R, 0 < e
      -> merely {l : list X & ((forall y, InList y l -> K y)
                               * (forall x, K x -> merely {y : X & (InList y l * (d y x < e))%type}))%type}
  := idpath.

Example uniformly_continuous_at {X Y : Type} (dX : X -> X -> R) (dY : Y -> Y -> R) (f : X -> Y)
  : uniformly_continuous dX dY f
    = forall e : R, 0 < e
      -> merely {δ : R & ((0 < δ) * forall x y, dX x y < δ -> dY (f x) (f y) < e)%type}
  := idpath.

(** The identity of a metric space is uniformly continuous, with [δ = e]. *)
Example uniformly_continuous_id {X : Type} (d : X -> X -> R) : uniformly_continuous d d idmap
  := fun e p => tr (e; (p, fun x y b => b)).
