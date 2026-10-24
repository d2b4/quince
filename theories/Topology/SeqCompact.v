(** Sequential compactness of compact metric spaces. A sequence [u] in
    a compact subset [K] of a metric space has a cluster point in [K]
    ([compact_cluster]), a point that [u] comes within every [e > 0] of
    beyond every index; a sequence with a cluster point [x] has a
    subsequence converging to [x] ([cluster_subseq]). So [K] is
    sequentially compact ([compact_seq_compact]). A Cauchy sequence with
    a convergent subsequence converges to the same limit
    ([cauchy_subseq_lim]), and so a compact metric space is complete
    ([compact_complete]).

    For the cluster point, Lebl's argument: if no point of [K] were
    one, each point of [K] would have a ball that [u] stays out of
    beyond some index; finitely many of these balls cover [K], and [u]
    beyond the largest of their indices is in none of them. This takes
    [ExcludedMiddle], to pass from "not a cluster point" to such a ball.
    The subsequence is built by search, not by choice: beyond the last
    index chosen, the next index within [1 / (k + 1)] of [x] exists
    merely, and the test is decidable, so [minimal_n] finds it.

    Original, following Lebl, Basic Analysis I, version 6.3, Theorem
    7.4.11 (p. 282), the first half of its proof, for the statement;
    the converse, which needs choice, is [Topology/SeqCompactCompact].

    Contents:
    1. Sequential compactness and cluster points
    2. A subsequence converging to a cluster point
    3. Compact subsets are sequentially compact
    4. Compact metric spaces are complete
    5. Examples

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit, Metric,
    MetricLimit, Compact,
    MetricCompact, CompleteMetric, ClosedLimit; Analysis Sequences,
    MonotoneSubsequence; Combinatorics BoundedSearch; Numbers Linarith;
    Reals Axioms, Derived, Order, Inequalities, Archimedean; Hierarchy
    List, ListTheory, Operations, Notations, Orders, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, Spaces.Nat.Core,
    Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory Operations Notations Orders
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Analysis Require Import Sequences MonotoneSubsequence.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric MetricLimit
  Compact MetricCompact CompleteMetric ClosedLimit.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section SeqCompact.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 1. Sequential compactness and cluster points *)

  Definition IsSeqCompact (K : X -> HProp) : Type
    := forall u : nat -> X, (forall n, K (u n))
       -> merely {φ : nat -> nat & (increasing_index φ
                                    * {x : X & (K x * is_lim (fun k => u (φ k)) eventually x)})%type}.

  Definition is_cluster (u : nat -> X) (x : X) : Type
    := forall (e : R) (N : nat), 0 < e
       -> merely {n : nat & ((N <= n)%nat * (d x (u n) < e))%type}.

  (** * 2. A subsequence converging to a cluster point *)

  Section ClusterSubseq.

    Context (u : nat -> X) (x : X) (hx : is_cluster u x).

    (** The first index from [N] on within [1 / (k + 1)] of [x]. *)
    Definition next_near (N k : nat)
      : {n : nat & ((N <= n)%nat * (d x (u n) < / INR (S k)))%type}.
    Proof.
      refine (minimal_n _ (fun n => decidable_prod) (hx _ N (Rinv_INR_S_pos k))).
      destruct (Rle_lt_dec (/ INR (S k)) (d x (u n))) as [l | g].
      - right. intros g. linarith.
      - left. exact g.
    Defined. (* computes: by the search of [minimal_n] *)

    Fixpoint close_index (k : nat) : nat
      := match k with
         | O => (next_near 0 0).1
         | S k => (next_near (S (close_index k)) (S k)).1
         end.

    Lemma close_index_increasing : increasing_index close_index.
    Proof. intros k. exact (fst (next_near _ _).2). Qed.

    Lemma close_index_close (k : nat) : d x (u (close_index k)) < / INR (S k).
    Proof. destruct k; exact (snd (next_near _ _).2). Qed.

    Theorem cluster_subseq : is_lim (fun k => u (close_index k)) eventually x.
    Proof.
      apply (snd (is_lim_sequence_metric_iff d _ x)). intros e p.
      refine (Trunc_functor (-1) _ (Rinv_INR_lt e p)). intros [N h].
      exists N. intros n hn. exact (Rlt_trans _ _ _ (close_index_close n) (h n hn)).
    Qed.

  End ClusterSubseq.

  (** * 3. Compact subsets are sequentially compact *)

  Theorem compact_cluster `{ExcludedMiddle} (K : X -> HProp) (cK : IsCompact K)
    (u : nat -> X) (hu : forall n, K (u n))
    : merely {x : X & (K x * is_cluster u x)%type}.
  Proof.
    destruct (LEM (merely {x : X & (K x * is_cluster u x)%type}) _) as [h | nh]; [exact h |].
    apply Empty_rec.
    pose (J := {x : X & {e : R & {N : nat & ((0 < e)
                                         * forall n, (N <= n)%nat -> ~ (d x (u n) < e))%type}}}).
    assert (cov : covers (fun j : J => ball d j.1 j.2.1) K).
    { intros x k.
      destruct (LEM (merely {e : R & {N : nat & ((0 < e)
                                * forall n, (N <= n)%nat -> ~ (d x (u n) < e))%type}}) _)
        as [a | na].
      - refine (Trunc_functor (-1) _ a). intros [e [N [p f]]].
        exact ((x; (e; (N; (p, f)))); ball_center d x e p).
      - refine (Empty_rec (nh (tr (x; (k, fun e N p => _))))).
        destruct (LEM (merely {n : nat & ((N <= n)%nat * (d x (u n) < e))%type}) _)
          as [b | nb]; [exact b |].
        exact (Empty_rec (na (tr (e; (N; (p, fun n hn g => nb (tr (n; (hn, g))))))))). }
    pose proof (cK J _ (fun j => open_ball d _ _) cov) as a. strip_truncations.
    destruct a as [l a].
    pose (M := list_max (list_map (fun j : J => j.2.2.1) l)).
    pose proof (a (u M) (hu M)) as b. strip_truncations. destruct b as [j [h v]].
    exact (snd j.2.2.2 M (inlist_le_max _ _ (inlist_map _ l j h)) v).
  Qed.

  Theorem compact_seq_compact `{ExcludedMiddle} (K : X -> HProp) (cK : IsCompact K)
    : IsSeqCompact K.
  Proof.
    intros u hu. refine (Trunc_functor (-1) _ (compact_cluster K cK u hu)).
    intros [x [k c]].
    exact (close_index u x c; (close_index_increasing u x c, (x; (k, cluster_subseq u x c)))).
  Qed.

  (** * 4. Compact metric spaces are complete *)

  (** Beyond the Cauchy index for [e / 2], each term is within [e / 2]
      of a term of the subsequence that is within [e / 2] of [x]. *)
  Lemma cauchy_subseq_lim (u : nat -> X) (cu : IsCauchy d u) (φ : nat -> nat)
    (hφ : increasing_index φ) (x : X) (l : is_lim (fun k => u (φ k)) eventually x)
    : is_lim u eventually x.
  Proof.
    apply (snd (is_lim_sequence_metric_iff d u x)). intros e p.
    pose proof (cu (e / 2) (Rhalf_pos e p)) as h1.
    pose proof (fst (is_lim_sequence_metric_iff d _ x) l (e / 2) (Rhalf_pos e p)) as h2.
    strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
    refine (tr (N1; fun n hn => _)).
    pose proof (h2 (nat_max N1 N2) (leq_nat_max_r _ _)) as a.
    pose proof (h1 _ n (leq_trans (leq_nat_max_l N1 N2) (increasing_index_ge φ hφ _)) hn) as b.
    pose proof (dist_tri x (u (φ (nat_max N1 N2))) (u n)). cbn in a. linarith.
  Qed.

  Theorem compact_complete `{ExcludedMiddle} (cX : IsCompact (⊤ : X -> HProp))
    : IsComplete d.
  Proof.
    intros u cu. refine (Trunc_functor (-1) _ (compact_seq_compact ⊤ cX u (fun _ => tt))).
    intros [φ [hφ [x [_ l]]]]. exact (x; cauchy_subseq_lim u cu φ hφ x l).
  Qed.

End SeqCompact.

(** * 5. Examples *)

Example isseqcompact_at {X : Type} (d : X -> X -> R) `{!IsMetric d} (K : X -> HProp)
  : IsSeqCompact d K
    = forall u : nat -> X, (forall n, K (u n))
      -> merely {φ : nat -> nat & (increasing_index φ
                                   * {x : X & (K x * @is_lim nat X (open_metric d)
                                                       (fun k => u (φ k)) eventually x)})%type}
  := idpath.

(** A constant sequence clusters at its value. *)
Example is_cluster_const {X : Type} (d : X -> X -> R) `{!IsMetric d} (x : X)
  : is_cluster d (fun _ => x) x.
Proof.
  intros e N p. refine (tr (N; (leq_refl N, _))). exact (Rlt_rewrite_l (dist_self x)^ p).
Qed.

(** The indices of a subsequence at a constant sequence: the search
    finds the first index at once. *)
Example close_index_const {X : Type} (d : X -> X -> R) `{!IsMetric d} (x : X)
  : close_index d (fun _ => x) x (is_cluster_const d x) 0
    = (next_near d (fun _ => x) x (is_cluster_const d x) 0 0).1
  := idpath.
