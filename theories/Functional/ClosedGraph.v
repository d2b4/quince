(** The closed graph theorem: a linear map between Banach spaces whose
    graph is sequentially closed is bounded ([closed_graph]); a bounded
    linear map has a sequentially closed graph
    ([closed_graph_of_bounded]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 6.85 (Closed Graph Theorem) and its proof, p. 189.
    Axler gives [graph(T)] the norm [max {‖f‖, ‖T f‖}] of [V × W] and
    applies the bounded inverse theorem to [(f, T f) ↦ f]. Here the
    graph is [V] itself with the graph norm [‖v‖ + ‖T v‖]
    ([graph_norm]), a norm for a linear [T] ([isnormed_graph_norm]),
    complete when the graph is sequentially closed
    ([iscomplete_graph_norm]), and the bounded inverse theorem,
    [OpenMapping.bounded_inverse], applies to the identity from the
    graph norm to [‖·‖]. Axler's [T] is any function and his graph a
    closed subspace, which makes [T] linear; here [T] is linear, and the
    graph closed means: [u_n → f] and [T u_n → g] give [T f = g]. The
    scalars are as in [OpenMapping]: a ring with a surjective absolute
    value whose scalars of positive absolute value have right inverses.
    The theorem takes excluded middle and dependent choice at [nat * V]
    and [nat * (V * R)], for the bounded inverse theorem on [V].

    Contents:
    1. The graph norm
    2. The theorem and its converse
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import LinearFunctional.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OpenMapping.

Local Open Scope hierarchy_scope.

Section ClosedGraph.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {V W : Type} `{Plus V, Zero V, Neg V, Scalar K V} `{Plus W, Zero W, Neg W, Scalar K W}
    (nV : V -> R) (nW : W -> R) `{!IsNormedModule V abs nV} `{!IsNormedModule W abs nW}.

  #[local] Instance open_V : Open V := open_metric (norm_dist nV).
  #[local] Instance open_W : Open W := open_metric (norm_dist nW).

  (** * 1. The graph norm *)

  (** [‖v‖ + ‖T v‖], the norm of [(v, T v)] in [V × W] with the sum
      norm. *)
  Definition graph_norm (T : V -> W) (v : V) : R := nV v + nW (T v).

  Lemma isnormed_graph_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) `{!IsModuleHom (R := K) T}
    : IsNormedModule V abs (graph_norm T).
  Proof.
    unfold graph_norm. constructor.
    - exact normed_module.
    - intros v. pose proof (normed_nonneg (nrm := nV) v).
      pose proof (normed_nonneg (nrm := nW) (T v)). linarith.
    - intros v hv. apply (normed_zero (nrm := nV)).
      pose proof (normed_nonneg (nrm := nV) v). pose proof (normed_nonneg (nrm := nW) (T v)).
      apply Rle_antisym; linarith.
    - intros c v.
      rewrite (modulehom_scalar (R := K) T), (normed_scalar (nrm := nV)),
        (normed_scalar (nrm := nW)).
      cring_paths.
    - intros x y. rewrite (modulehom_plus (R := K) T).
      pose proof (normed_triangle (abs := abs) (nrm := nV) x y).
      pose proof (normed_triangle (abs := abs) (nrm := nW) (T x) (T y)). linarith.
  Qed.

  Lemma graph_norm_dist (T : V -> W) `{!IsModuleHom (R := K) T} (x y : V)
    : norm_dist (graph_norm T) x y = norm_dist nV x y + norm_dist nW (T x) (T y).
  Proof. unfold norm_dist, graph_norm. rewrite (modulehom_minus (R := K) T). reflexivity. Qed.

  (** A Cauchy sequence for the graph norm is Cauchy in [V] and has a
      Cauchy image in [W]. *)
  Lemma iscauchy_graph_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) `{!IsModuleHom (R := K) T} (u : nat -> V)
    (cu : IsCauchy (norm_dist (graph_norm T)) u)
    : prod (IsCauchy (norm_dist nV) u) (IsCauchy (norm_dist nW) (fun n => T (u n))).
  Proof.
    split; intros e he; refine (Trunc_functor (-1) _ (cu e he)); intros [N h]; exists N;
      intros m n hm hn; pose proof (h m n hm hn); pose proof (graph_norm_dist T (u m) (u n));
      pose proof (normed_nonneg (nrm := nV) (u m - u n));
      pose proof (normed_nonneg (nrm := nW) (T (u m) - T (u n))); unfold norm_dist in *; linarith.
  Qed.

  (** If [u_n → f] and [T u_n → T f], then [u_n → f] for the graph
      norm. *)
  Lemma lim_graph_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) `{!IsModuleHom (R := K) T} (u : nat -> V) (f : V)
    (lf : is_lim u eventually f) (lg : is_lim (fun n => T (u n)) eventually (T f))
    : forall e, 0 < e
      -> merely {N : nat & forall n, (N <= n)%nat -> norm_dist (graph_norm T) f (u n) < e}.
  Proof.
    intros e he. assert (he2 : 0 < e / 2) by positivity.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nV) u f) lf _ he2) as l1.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nW) _ (T f)) lg _ he2) as l2.
    strip_truncations. destruct l1 as [N1 l1], l2 as [N2 l2].
    refine (tr ((N1 + N2)%nat; fun n hn => _)).
    pose proof (l1 n (leq_trans (leq_add_r N1 N2) hn)).
    pose proof (l2 n (leq_trans (leq_add_l N2 N1) hn)).
    pose proof (graph_norm_dist T f (u n)). cbn in *. linarith.
  Qed.

  (** The limits in [V] and in [W] are a point of the graph, the limit
      for the graph norm. *)
  Lemma iscomplete_graph_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsComplete (norm_dist nV)} `{!IsComplete (norm_dist nW)}
      (T : V -> W) `{!IsModuleHom (R := K) T}
    (cg : forall (u : nat -> V) (f : V) (g : W), is_lim u eventually f
       -> is_lim (fun n => T (u n)) eventually g -> T f = g)
    : IsComplete (norm_dist (graph_norm T)).
  Proof.
    pose proof (isnormed_graph_norm T) as gn.
    intros u cu. destruct (iscauchy_graph_norm T u cu) as [c1 c2].
    destruct (lim_complete (norm_dist nV) u c1) as [f lf].
    destruct (lim_complete (norm_dist nW) _ c2) as [g lg].
    pose proof (cg u f g lf lg) as tf. destruct tf.
    exact (tr (f; snd (is_lim_sequence_metric_iff (norm_dist (graph_norm T)) u f)
                    (lim_graph_norm T u f lf lg))).
  Qed.

  (** * 2. The theorem and its converse *)

  (** Axler's 6.85, the direction from a closed graph. *)
  Theorem closed_graph `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      `{!IsComplete (norm_dist nV)} `{!IsComplete (norm_dist nW)}
      `{HasDependentChoice (nat * V)} `{HasDependentChoice (nat * (V * R))}
      (hinv : scalar_right_inverses abs) (T : V -> W) `{!IsModuleHom (R := K) T}
    (cg : forall (u : nat -> V) (f : V) (g : W), is_lim u eventually f
       -> is_lim (fun n => T (u n)) eventually g -> T f = g)
    : IsBoundedLinear (K := K) nV nW T.
  Proof.
    pose proof (isnormed_graph_norm T) as gn. pose proof (iscomplete_graph_norm T cg) as gc.
    assert (bid : IsBoundedLinear (K := K) (graph_norm T) nV idmap).
    { apply Build_IsBoundedLinear; [by constructor |].
      refine (tr (1; (Rle_0_1, fun v => _))). unfold graph_norm.
      pose proof (normed_nonneg (nrm := nW) (T v)). linarith. }
    pose proof (bounded_inverse abs (graph_norm T) nV hinv idmap idmap
                  (fun _ => idpath) (fun _ => idpath)) as bi.
    apply Build_IsBoundedLinear; [exact _ |].
    refine (Trunc_functor (-1) _ (bounded_const nV (graph_norm T) idmap)). intros [c [hc hb]].
    refine (c; (hc, fun v => _)). pose proof (hb v) as h. unfold graph_norm in h.
    pose proof (normed_nonneg (nrm := nV) v). linarith.
  Qed.

  (** Axler's 6.85, the direction to a closed graph:
      [‖T f - g‖ ≤ c ‖f - u_n‖ + ‖T u_n - g‖]. *)
  Theorem closed_graph_of_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) `{!IsBoundedLinear (K := K) nV nW T}
      (u : nat -> V) (f : V) (g : W) (lf : is_lim u eventually f)
      (lg : is_lim (fun n => T (u n)) eventually g)
    : T f = g.
  Proof.
    pose proof (bounded_const nV nW T) as bc.
    apply (dist_eq_small (norm_dist nW) (T f) g). intros eps heps.
    strip_truncations. destruct bc as [c [hc hb]].
    assert (he2 : 0 < eps / 2) by positivity.
    assert (he3 : 0 < eps / 2 * / (c + 1)) by (assert (0 < c + 1) by linarith; positivity).
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nV) u f) lf _ he3) as l1.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nW) (fun n => T (u n)) g) lg _ he2)
      as l2.
    strip_truncations. destruct l1 as [N1 l1], l2 as [N2 l2].
    set (n := (N1 + N2)%nat).
    pose proof (l1 n (leq_add_r N1 N2)) as a1. pose proof (l2 n (leq_add_l N2 N1)) as a2.
    pose proof (mult_lt_of_lt_div c (eps / 2) _ hc he2 a1).
    pose proof (hb (f - u n)) as a5. rewrite (modulehom_minus (R := K) T) in a5.
    pose proof (normed_minus_split abs nW (T f) (T (u n)) g) as a6.
    rewrite (normed_minus_sym abs nW (T (u n)) g) in a6.
    unfold norm_dist in *. cbn in a2. linarith.
  Qed.

End ClosedGraph.

(** * 3. Examples *)

Example graph_norm_at {V W : Type} (nV : V -> R) (nW : W -> R) (T : V -> W) (v : V)
  : graph_norm nV nW T v = nV v + nW (T v)
  := idpath.
