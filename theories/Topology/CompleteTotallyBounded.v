(** Compact subsets of a complete metric space. In a complete metric
    space, a closed and totally bounded subset [K] is sequentially
    compact ([totally_bounded_seq_compact]), and so a subset is compact
    exactly when it is closed and totally bounded
    ([compact_iff_closed_totally_bounded]).

    For a sequence [u] in [K], nets of [K] at the radii [1 / (k + 1)]
    are chosen once, by [HasTrChoice 0 nat]. Stage [0] holds every
    index; stage [k + 1] keeps the indices of stage [k] whose terms lie
    within [1 / (k + 1)] of the first point of the [k]-th net that has
    infinitely many of them ([first_infinite], a pigeonhole that takes
    [ExcludedMiddle] to say which point is first). These points, the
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
    1. Infinitely many indices and the pigeonhole
    2. Stages and their centers
    3. Closed and totally bounded subsets of a complete space
    4. Examples

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit, Metric,
    MetricLimit, Compact, MetricCompact, CompleteMetric, ClosedLimit,
    CompactMetric, SeqCompact, SeqCompactCompact; Analysis Sequences;
    Numbers Linarith;
    Reals Axioms, Derived, Order, Inequalities, Archimedean; Hierarchy
    List, ListTheory, ListPaths, Operations, Notations, Orders, HPropLattice,
    Subsets, Projective; HoTT Basics, Types, Truncations,
    Spaces.Nat.Core, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory ListPaths Operations Notations Orders
  HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric MetricLimit
  Compact MetricCompact CompleteMetric ClosedLimit CompactMetric SeqCompact SeqCompactCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Infinitely many indices and the pigeonhole *)

(** Beyond every index there is an index in [T]. *)
Definition infinitely (T : nat -> Type) : Type
  := forall M : nat, merely {n : nat & ((M <= n)%nat * T n)%type}.

Section Pigeonhole.

  Context `{Funext} `{ExcludedMiddle}.

  (** If infinitely many indices of [T] are each covered by an entry of
      [l], the first entry of [l] that covers infinitely many of them.
      Past an entry that covers only finitely many, the indices of [T]
      it does not cover are still infinitely many. *)
  Definition first_infinite {A : Type} (P : A -> nat -> Type) (l : list A)
    : forall (T : nat -> Type), infinitely T
      -> (forall n, T n -> merely {a : A & (InList a l * P a n)%type})
      -> {a : A & (InList a l * infinitely (fun n => (T n * P a n)%type))%type}.
  Proof.
    induction l as [| a l IH]; intros T hT cov.
    - apply Empty_rec. pose proof (hT 0%nat) as h. strip_truncations. destruct h as [n [_ t]].
      pose proof (cov n t) as c. strip_truncations. exact (fst c.2).
    - destruct (LEM (infinitely (fun n => (T n * P a n)%type)) _) as [i | ni].
      + exact (a; (inl idpath, i)).
      + assert (hT' : infinitely (fun n => (T n * ~ P a n)%type)).
        { assert (b : merely {M0 : nat & forall n, (M0 <= n)%nat -> T n -> ~ P a n}).
          { destruct (LEM (merely {M0 : nat & forall n, (M0 <= n)%nat -> T n -> ~ P a n}) _)
              as [b | nb]; [exact b |].
            elim ni. intros M.
            destruct (LEM (merely {n : nat & ((M <= n)%nat * (T n * P a n))%type}) _)
              as [c | nc]; [exact c |].
            elim nb. exact (tr (M; fun n hn t q => nc (tr (n; (hn, (t, q)))))). }
          intros M. strip_truncations. destruct b as [M0 b].
          refine (Trunc_functor (-1) _ (hT (nat_max M M0))). intros [n [hn t]].
          exact (n; (leq_trans (leq_nat_max_l M M0) hn,
                     (t, b n (leq_trans (leq_nat_max_r M M0) hn) t))). }
        assert (cov' : forall n, (T n * ~ P a n)%type
                                 -> merely {a' : A & (InList a' l * P a' n)%type}).
        { intros n [t np]. refine (Trunc_functor (-1) _ (cov n t)).
          intros [a' [[q | h] p]].
          - destruct q. exact (Empty_rec (np p)).
          - exact (a'; (h, p)). }
        destruct (IH _ hT' cov') as [a' [h i]].
        refine (a'; (inr h, fun M => Trunc_functor (-1) _ (i M))).
        intros [n [hn [[t _] p]]]. exact (n; (hn, (t, p))).
  Defined. (* computes: a search along the list, each test decided by [LEM] *)

End Pigeonhole.

(** * 2. Stages and their centers *)

Section Stages.

  Context `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R) `{!IsMetric d}.
  Context (K : X -> HProp) (u : nat -> X) (hu : forall n, K (u n)) (net : nat -> list X)
    (net_in : forall k y, InList y (net k) -> K y)
    (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type}).

  #[local] Instance open_stages : Open X := open_metric d.

  Definition stage_step (k : nat) (T : {T : nat -> Type & infinitely T})
    : {y : X & (InList y (net k)
                * infinitely (fun n => (T.1 n * (d y (u n) < / INR (S k)))%type))%type}
    := first_infinite (fun y n => d y (u n) < / INR (S k)) (net k) T.1 T.2
         (fun n _ => net_cov k (u n) (hu n)).

  Fixpoint stage (k : nat) : {T : nat -> Type & infinitely T}.
  Proof.
    destruct k as [| k].
    - exists (fun _ => Unit). exact (fun M => tr (M; (leq_refl M, tt))).
    - pose (s := stage_step k (stage k)).
      exact ((fun n => ((stage k).1 n * (d s.1 (u n) < / INR (S k)))%type); snd s.2).
  Defined. (* computes: stage [k + 1] from stage [k] and its step *)

  Definition center (k : nat) : X := (stage_step k (stage k)).1.

  Lemma center_in (k : nat) : K (center k).
  Proof. exact (net_in k _ (fst (stage_step k (stage k)).2)). Qed.

  Lemma stage_mono (j k : nat) (p : (j <= k)%nat) (n : nat) : (stage k).1 n -> (stage j).1 n.
  Proof.
    induction p as [| k p IH].
    - exact idmap.
    - intros t. exact (IH (fst t)).
  Qed.

  (** A late index of stage [k + 1] is within the radii of both
      centers. *)
  Lemma center_close (j k : nat) (p : (j <= k)%nat)
    : d (center j) (center k) < / INR (S j) + / INR (S k).
  Proof.
    pose proof ((stage (S k)).2 0%nat) as h. strip_truncations. destruct h as [n [_ t]].
    pose proof (snd (stage_mono (S j) (S k) (leq_succ p) n t)) as a.
    pose proof (snd t) as b.
    pose proof (dist_tri (center j) (u n) (center k)).
    pose proof (dist_sym (u n) (center k)). cbn in *. unfold center in *. linarith.
  Qed.

  Lemma center_cauchy : IsCauchy d center.
  Proof.
    intros e p.
    refine (Trunc_functor (-1) _ (Rinv_INR_lt (e / 2 / 2) (Rhalf_pos _ (Rhalf_pos e p)))).
    intros [N h]. exists N. intros m n hm hn.
    pose proof (center_close N m hm). pose proof (center_close N n hn).
    pose proof (h N (leq_refl N)). pose proof (h m hm). pose proof (h n hn).
    pose proof (dist_tri (center m) (center N) (center n)).
    pose proof (dist_sym (center m) (center N)). linarith.
  Qed.

  (** A limit of the centers is a cluster point of [u]: beyond any
      index, stage [j + 1] has a term within the [j]-th radius of the
      [j]-th center. *)
  Theorem center_cluster (x : X) (l : is_lim center eventually x) : is_cluster d u x.
  Proof.
    intros e N p.
    pose proof (fst (is_lim_sequence_metric_iff d _ x) l (e / 2) (Rhalf_pos e p)) as a1.
    pose proof (Rinv_INR_lt (e / 2) (Rhalf_pos e p)) as a2.
    strip_truncations. destruct a1 as [N1 a1], a2 as [N2 a2].
    pose (j := nat_max N1 N2).
    refine (Trunc_functor (-1) _ ((stage (S j)).2 N)). intros [n [hn t]].
    refine (n; (hn, _)).
    pose proof (a1 j (leq_nat_max_l _ _)). pose proof (a2 j (leq_nat_max_r _ _)).
    pose proof (snd t). pose proof (dist_tri x (center j) (u n)).
    cbn in *. unfold center in *. linarith.
  Qed.

End Stages.

(** * 3. Closed and totally bounded subsets of a complete space *)

Section CompleteTotallyBounded.

  Context `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  Theorem totally_bounded_cluster `{HasTrChoice 0 nat} `{!IsComplete d} (K : X -> HProp)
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

  Theorem totally_bounded_seq_compact `{HasTrChoice 0 nat} `{!IsComplete d} (K : X -> HProp)
    (kK : closed K) (tK : IsTotallyBounded d K) : IsSeqCompact d K.
  Proof.
    intros u hu. refine (Trunc_functor (-1) _ (totally_bounded_cluster K kK tK u hu)).
    intros [x [k c]].
    exact (close_index d u x c; (close_index_increasing d u x c, (x; (k, cluster_subseq d u x c)))).
  Qed.

  (** Lebl's Exercise 7.4.12. *)
  Theorem compact_iff_closed_totally_bounded `{HasTrChoice 0 nat} `{!IsComplete d}
    (K : X -> HProp)
    : IsCompact K <-> (closed K * IsTotallyBounded d K).
  Proof.
    split.
    - intros cK. exact (compact_closed d K cK, compact_totally_bounded d K cK).
    - intros [kK tK].
      exact (compact_of_seq_compact_totally_bounded d K (totally_bounded_seq_compact K kK tK) tK).
  Qed.

End CompleteTotallyBounded.

(** * 4. Examples *)

(** Stage [0] holds every index. *)
Example stage_zero `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (K : X -> HProp) (u : nat -> X) (hu : forall n, K (u n)) (net : nat -> list X)
  (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
  (n : nat)
  : (stage d K u hu net net_cov 0).1 n = Unit := idpath.

(** Stage [1] keeps the indices within [1] of the first center. *)
Example stage_one `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (K : X -> HProp) (u : nat -> X) (hu : forall n, K (u n)) (net : nat -> list X)
  (net_cov : forall k x, K x -> merely {y : X & (InList y (net k) * (d y x < / INR (S k)))%type})
  (n : nat)
  : (stage d K u hu net net_cov 1).1 n
    = (Unit * (d (center d K u hu net net_cov 0) (u n) < / INR 1))%type
  := idpath.

Example infinitely_at (T : nat -> Type)
  : infinitely T = forall M : nat, merely {n : nat & ((M <= n)%nat * T n)%type} := idpath.
