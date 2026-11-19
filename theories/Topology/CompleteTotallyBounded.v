(** Compact subsets of a complete metric space. In a complete metric
    space, a closed and totally bounded subset [K] is sequentially
    compact ([totally_bounded_seq_compact]), and so a subset is compact
    exactly when it is closed and totally bounded
    ([compact_iff_closed_totally_bounded]).

    For a sequence [u] in [K], nets of [K] at the radii [1 / (k + 1)]
    are chosen once, by [HasTrChoice 0 nat]. Stage [0] holds every
    index; stage [k + 1] keeps the indices of stage [k] whose terms lie
    within [1 / (k + 1)] of the first point of the [k]-th net that has
    infinitely many of them (Combinatorics/InfinitelyOften's
    [first_infinite], a pigeonhole that takes [ExcludedMiddle] to say
    which point is first). These points, the
    centers, are a Cauchy sequence of points of [K]; their limit is in
    [K] because [K] is closed, and it is a cluster point of [u]
    ([totally_bounded_cluster]), from which [Topology/SeqCompact]'s
    search builds the subsequence. No diagonal subsequence is chosen.
    The converse direction takes no choice over lists: the net is given,
    and [compact_of_seq_compact_totally_bounded] needs only the Lebesgue
    number.

    Total boundedness is [Topology/CompactMetric]'s, with the points of
    each net in [K]; Lebl's exercise lets them range over the whole
    space, which makes its converse direction slightly stronger.

    Original, following Lebl, Basic Analysis I, version 6.3, Exercise
    7.4.12 (p. 286), for the statement; the stages are the usual
    argument that a totally bounded space has Cauchy subsequences,
    rearranged to produce a cluster point.

    Contents:
    1. Stages and their centers
    2. Closed and totally bounded subsets of a complete space
    3. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List ListPaths Notations Projective.
From Quince.Reals Require Import Axioms Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import InfinitelyOften.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit
  Compact MetricCompact CompleteMetric ClosedLimit CompactMetric SeqCompact SeqCompactCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Stages and their centers *)

Section Stages.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.
  Context (K : X -> HProp) (u : nat -> X) (hu : forall n, K (u n)) (net : nat -> list X)
    (net_in : forall k y, InList y (net k) -> K y).

  #[local] Instance open_stages : Open X := open_metric d.

  Definition stage_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (k : nat) (T : {T : nat -> Type & infinitely T})
    : {y : X & (InList y (net k)
                * infinitely (fun n => (T.1 n * (d y (u n) < / INR (S k)))%type))%type}
    := first_infinite (fun y n => d y (u n) < / INR (S k)) (net k) T.1 T.2
         (fun n _ => net_cov k (u n) (hu n)).

  Fixpoint stage `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (k : nat) : {T : nat -> Type & infinitely T}.
  Proof.
    destruct k as [| k].
    - exists (fun _ => Unit). exact (fun M => tr (M; (leq_refl M, tt))).
    - pose (s := stage_step net_cov k (stage lem ua net_cov k)).
      exact ((fun n => ((stage lem ua net_cov k).1 n * (d s.1 (u n) < / INR (S k)))%type); snd s.2).
  Defined. (* computes: stage [k + 1] from stage [k] and its step *)

  Definition center `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (k : nat) : X := (stage_step net_cov k (stage net_cov k)).1.

  Lemma center_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (k : nat) : K (center net_cov k).
  Proof. exact (net_in k _ (fst (stage_step net_cov k (stage net_cov k)).2)). Qed.

  Lemma stage_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (j k : nat) (p : (j <= k)%nat) (n : nat) : (stage net_cov k).1 n -> (stage net_cov j).1 n.
  Proof.
    induction p as [| k p IH].
    - exact idmap.
    - intros t. exact (IH (fst t)).
  Qed.

  (** A late index of stage [k + 1] is within the radii of both
      centers. *)
  Lemma center_close `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (j k : nat) (p : (j <= k)%nat)
    : d (center net_cov j) (center net_cov k) < / INR (S j) + / INR (S k).
  Proof.
    pose proof ((stage net_cov (S k)).2 0%nat) as h. strip_truncations. destruct h as [n [_ t]].
    pose proof (snd (stage_mono net_cov (S j) (S k) (leq_succ p) n t)) as a.
    pose proof (snd t) as b.
    pose proof (dist_tri (center net_cov j) (u n) (center net_cov k)).
    pose proof (dist_sym (u n) (center net_cov k)). cbn in *. unfold center in *. linarith.
  Qed.

  Lemma center_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      : IsCauchy d (center net_cov).
  Proof.
    intros e p.
    refine (Trunc_functor (-1) _ (Rinv_INR_lt (e / 2 / 2) (Rhalf_pos _ (Rhalf_pos e p)))).
    intros [N h]. exists N. intros m n hm hn.
    pose proof (center_close net_cov N m hm). pose proof (center_close net_cov N n hn).
    pose proof (h N (leq_refl N)). pose proof (h m hm). pose proof (h n hn).
    pose proof (dist_tri (center net_cov m) (center net_cov N) (center net_cov n)).
    pose proof (dist_sym (center net_cov m) (center net_cov N)). linarith.
  Qed.

  (** A limit of the centers is a cluster point of [u]: beyond any
      index, stage [j + 1] has a term within the [j]-th radius of the
      [j]-th center. *)
  Theorem center_cluster `{lem : ExcludedMiddle} `{ua : Univalence}
      (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
      (x : X) (l : is_lim (center net_cov) eventually x) : is_cluster d u x.
  Proof.
    intros e N p.
    pose proof (fst (is_lim_sequence_metric_iff d _ x) l (e / 2) (Rhalf_pos e p)) as a1.
    pose proof (Rinv_INR_lt (e / 2) (Rhalf_pos e p)) as a2.
    strip_truncations. destruct a1 as [N1 a1], a2 as [N2 a2].
    pose (j := nat_max N1 N2).
    refine (Trunc_functor (-1) _ ((stage net_cov (S j)).2 N)). intros [n [hn t]].
    refine (n; (hn, _)).
    pose proof (a1 j (leq_nat_max_l _ _)). pose proof (a2 j (leq_nat_max_r _ _)).
    pose proof (snd t). pose proof (dist_tri x (center net_cov j) (u n)).
    cbn in *. unfold center in *. linarith.
  Qed.

End Stages.

(** * 2. Closed and totally bounded subsets of a complete space *)

Section CompleteTotallyBounded.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  Theorem totally_bounded_cluster `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} `{!IsComplete d} (K : X -> HProp)
    (kK : closed K) (tK : IsTotallyBounded d K) (u : nat -> X) (hu : forall n, K (u n))
    : merely {x : X & (K x * is_cluster d u x)%type}.
  Proof.
    pose (B := fun k : nat => {l : list X & ((forall y, InList y l -> K y)
               * (forall x, K x -> merely {y : X & (InList y l * (d y x < / INR (S k)))%type}))%type}).
    pose proof (ishset_metric d).
    assert (hB : forall k, IsHSet (B k)) by (intros k; exact _).
    refine (Trunc_rec (fun g : forall k, B k => _)
              (hasochoice B hB (fun k => tK _ (Rinv_INR_S_pos k)))).
    pose (c := center d K u hu (fun k => (g k).1) (fun k => snd (g k).2)).
    refine (Trunc_functor (-1) _
              (complete d c (center_cauchy d K u hu (fun k => (g k).1) (fun k => snd (g k).2)))).
    intros [x l].
    refine (x; (closed_lim d K kK c _ x l,
                center_cluster d K u hu (fun k => (g k).1) (fun k => snd (g k).2) x l)).
    exact (center_in d K u hu (fun k => (g k).1) (fun k => fst (g k).2) (fun k => snd (g k).2)).
  Qed.

  Theorem totally_bounded_seq_compact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} `{!IsComplete d} (K : X -> HProp)
    (kK : closed K) (tK : IsTotallyBounded d K) : IsSeqCompact d K.
  Proof.
    intros u hu. refine (Trunc_functor (-1) _ (totally_bounded_cluster K kK tK u hu)).
    intros [x [k c]].
    exact (close_index d u x c; (close_index_increasing d u x c, (x; (k, cluster_subseq d u x c)))).
  Qed.

  (** Lebl's Exercise 7.4.12, with the nets' points in [K]. *)
  Theorem compact_iff_closed_totally_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} `{!IsComplete d}
    (K : X -> HProp)
    : IsCompact K <-> (closed K * IsTotallyBounded d K).
  Proof.
    split.
    - intros cK. exact (compact_closed d K cK, compact_totally_bounded d K cK).
    - intros [kK tK].
      exact (compact_of_seq_compact_totally_bounded d K (totally_bounded_seq_compact K kK tK) tK).
  Qed.

End CompleteTotallyBounded.

(** * 3. Examples *)

(** Stage [0] holds every index. *)
Example stage_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (K : X -> HProp) (u : nat -> X) (hu : forall n, K (u n)) (net : nat -> list X)
  (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
  (n : nat)
  : (stage d K u hu net net_cov 0).1 n = Unit := idpath.

(** Stage [1] keeps the indices within [1] of the first center. *)
Example stage_one `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (K : X -> HProp) (u : nat -> X) (hu : forall n, K (u n)) (net : nat -> list X)
  (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
  (n : nat)
  : (stage d K u hu net net_cov 1).1 n
    = (Unit * (d (center d K u hu net net_cov 0) (u n) < / INR 1))%type
  := idpath.
