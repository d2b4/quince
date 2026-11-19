(** Closed subsets of a metric space. A point outside a closed set has
    a ball outside it ([closed_ball_out]), and a set is closed when
    each point outside has such a ball ([closed_of_ball]). From this:
    the level sets [{f = c}], [{f ≤ c}] and [{c ≤ f}] of a continuous
    real function are closed ([closed_level_eq], [closed_sublevel],
    [closed_superlevel]); closed
    sets are closed under arbitrary intersections ([closed_forall]),
    binary ones ([closed_and]) and implications from a proposition
    ([closed_imp]); and a predicate equivalent to a closed one is
    closed ([closed_iff]).

    These hold in any topological space, but [Space]'s [open_ext]
    needs [Univalence]; the metric proofs need only [Funext] and, for
    the intersections and implications, [ExcludedMiddle].

    Original, for Lemma 17 of Soudry, Hoffer, Nacson, Gunasekar and
    Srebro, arXiv 1710.10345v7 (DeepLearning/ExpSystemExists); split
    from Topology/CompactMin.

    Contents:
    1. Closed sets from balls
    2. Level sets and intersections
    3. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms Derived Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric RealMetric Compact RealContinuous.

Local Open Scope hierarchy_scope.

Section MetricClosed.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Existing Instance open_R.

  (** * 1. Closed sets from balls *)

  (** A point outside a closed set has a ball outside it. *)
  Local Lemma closed_ball_out `{ua : Univalence}
      (K : X -> HProp) (cK : closed K) (x : X) (nk : ~ K x)
    : merely {e : R & (0 < e) * (forall y, d x y < e -> ~ K y)}%type.
  Proof.
    pose proof (fst (open_metric_iff d (complement K)) cK x nk) as b. strip_truncations.
    destruct b as [e [he b]]. exact (tr (e; (he, fun y q => b y q))).
  Qed.

  Local Lemma closed_of_ball `{ua : Univalence} (K : X -> HProp)
    (h : forall x, ~ K x -> merely {e : R & (0 < e) * (forall y, d x y < e -> ~ K y)}%type)
    : closed K.
  Proof.
    apply (snd (open_metric_iff d (complement K))). intros x nk.
    pose proof (h x nk) as b. strip_truncations. destruct b as [e [he b]].
    exact (tr (e; (he, fun y q => b y q))).
  Qed.

  (** A predicate equivalent to a closed one is closed. *)
  Lemma closed_iff `{ua : Univalence} (K L : X -> HProp) (cK : closed K) (h : forall x, K x <-> L x)
    : closed L.
  Proof.
    apply closed_of_ball. intros x nl.
    pose proof (closed_ball_out K cK x (fun k => nl (fst (h x) k))) as b. strip_truncations.
    destruct b as [e [he b]]. exact (tr (e; (he, fun y q l => b y q (snd (h y) l)))).
  Qed.

  (** * 2. Level sets and intersections *)

  Lemma closed_level_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f) (c : R)
    : closed (fun x => Build_HProp (f x = c)).
  Proof.
    apply closed_of_ball. intros x nx.
    assert (ne : f x - c <> 0) by (intro p; apply nx; linarith).
    pose proof (fst (continuous_real_iff d f) cf x _ (Rabs_pos_lt _ ne)) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y q p => _))).
    pose proof (h y q) as a. cbn in p. rewrite p in a.
    rewrite (Rabs_minus_sym c (f x)) in a. exact (Rlt_irrefl _ a).
  Qed.

  Lemma closed_sublevel `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f) (c : R)
    : closed (fun x => Build_HProp (f x ≤ c)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (Rle_lt_dec (f x) c) as [k | k]; [exact (Empty_rec (nx k)) |].
    assert (he : 0 < f x - c) by linarith.
    pose proof (fst (continuous_real_iff d f) cf x _ he) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y q p => _))).
    pose proof (h y q) as a. destruct (Rabs_def2 _ _ a) as [a1 a2]. cbn in p. linarith.
  Qed.

  Lemma closed_superlevel `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f) (c : R)
    : closed (fun x => Build_HProp (c ≤ f x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (Rle_lt_dec c (f x)) as [k | k]; [exact (Empty_rec (nx k)) |].
    assert (he : 0 < c - f x) by linarith.
    pose proof (fst (continuous_real_iff d f) cf x _ he) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y q p => _))).
    pose proof (h y q) as a. destruct (Rabs_def2 _ _ a) as [a1 a2]. cbn in p. linarith.
  Qed.

  Lemma closed_forall `{lem : ExcludedMiddle} `{ua : Univalence}
      {I : Type} (K : I -> X -> HProp) (cK : forall i, closed (K i))
    : closed (fun x => Build_HProp (forall i, K i x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (LEM (merely {i : I & ~ K i x}) _) as [m | n].
    - strip_truncations. destruct m as [i ni].
      pose proof (closed_ball_out (K i) (cK i) x ni) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (a i)))).
    - apply Empty_rec, nx. intro i.
      destruct (LEM (K i x) _) as [k | k]; [exact k |].
      exact (Empty_rec (n (tr (i; k)))).
  Qed.

  Lemma closed_imp `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : HProp) (K : X -> HProp) (cK : closed K)
    : closed (fun x => Build_HProp (P -> K x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (LEM P _) as [p | np].
    - assert (nk : ~ K x) by (intro k; exact (nx (fun _ => k))).
      pose proof (closed_ball_out K cK x nk) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (a p)))).
    - apply Empty_rec, nx. intro p. exact (Empty_rec (np p)).
  Qed.

  Lemma closed_and `{lem : ExcludedMiddle} `{ua : Univalence}
      (K L : X -> HProp) (cK : closed K) (cL : closed L)
    : closed (fun x => Build_HProp (K x * L x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (LEM (K x) _) as [k | k].
    - assert (nl : ~ L x) by (intro l; exact (nx (k, l))).
      pose proof (closed_ball_out L cL x nl) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (snd a)))).
    - pose proof (closed_ball_out K cK x k) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (fst a)))).
  Qed.

End MetricClosed.

(** * 3. Examples *)

Example closed_sublevel_R `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (c : R)
  : closed (H0 := open_R) (fun x : R => Build_HProp (x ≤ c))
  := closed_sublevel Rdist idmap continuous_idmap c.

Example closed_superlevel_R `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (c : R)
  : closed (H0 := open_R) (fun x : R => Build_HProp (c ≤ x))
  := closed_superlevel Rdist idmap continuous_idmap c.
