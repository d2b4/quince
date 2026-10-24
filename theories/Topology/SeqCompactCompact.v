(** Sequentially compact subsets of a metric space are compact. Every
    open cover of a sequentially compact subset [K] has a Lebesgue
    number ([lebesgue_number_seq]); [K] is totally bounded
    ([seq_compact_totally_bounded]); and so finitely many members of the
    cover, one for each ball of a net at the Lebesgue radius, cover [K]
    ([compact_of_seq_compact_totally_bounded], which takes the net as a
    hypothesis and so needs no choice over lists, and
    [seq_compact_compact]). With [Topology/SeqCompact], a subset of a
    metric space is compact exactly when it is sequentially compact
    ([compact_iff_seq_compact]).

    The Lebesgue number is Lebl's argument by contradiction: were there
    none, a point of [K] for each [1 / (n + 1)] whose ball lies in no
    member, chosen by [HasTrChoice 0 nat], would have a subsequence
    converging in [K], and the member about its limit holds the balls
    of the late terms. Total boundedness is the greedy sequence: were
    there no [e]-net, each finite list of points of [K] would have a
    point of [K] at least [e] from all of them; one choice of such a
    point for every list ([HasTrChoice 0 (list X)], since each step
    depends on all earlier ones) gives a sequence whose terms are
    pairwise at least [e] apart, which has no convergent subsequence.
    Both arguments pass from a negated universal statement to a point,
    which takes [ExcludedMiddle].

    Original, following Lebl, Basic Analysis I, version 6.3, Lemma
    7.4.10 and Theorem 7.4.11 (p. 282), the second half of its proof,
    for the statements; the greedy sequence is the usual proof that a
    sequentially compact space is totally bounded.

    Contents:
    1. Choice along a finite list
    2. The Lebesgue number of a sequentially compact subset
    3. The greedy sequence and total boundedness
    4. Sequentially compact subsets are compact
    5. Examples

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit, Metric,
    MetricLimit, Compact, CompleteMetric, ClosedLimit, CompactMetric,
    SeqCompact;
    Analysis Sequences, MonotoneSubsequence; Numbers Linarith; Reals
    Axioms, Derived, Order, Inequalities, Archimedean; Hierarchy List,
    ListTheory, Operations, Notations, Orders, HPropLattice, Subsets,
    Projective; HoTT Basics, Types, Truncations, Spaces.Nat.Core,
    Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory Operations Notations Orders
  HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences MonotoneSubsequence.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric MetricLimit
  Compact CompleteMetric ClosedLimit CompactMetric SeqCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Choice along a finite list *)

(** A merely given witness for each entry of a list gives merely a list
    of witnesses, one for each entry. *)
Lemma list_merely_choice {A I : Type} (Q : A -> I -> Type) (l : list A)
  (h : forall a, InList a l -> merely {i : I & Q a i})
  : merely {li : list I & forall a, InList a l -> merely {i : I & (InList i li * Q a i)%type}}.
Proof.
  induction l as [| a l IH].
  - exact (tr (nil; fun b hb => Empty_rec hb)).
  - pose proof (h a (inl idpath)) as ha. pose proof (IH (fun b hb => h b (inr hb))) as hl.
    strip_truncations. destruct ha as [i q], hl as [li c].
    refine (tr (i :: li; fun b hb => _)). destruct hb as [p | hb].
    + destruct p. exact (tr (i; (inl idpath, q))).
    + refine (Trunc_functor (-1) _ (c b hb)). intros [j [hj qj]]. exact (j; (inr hj, qj)).
Qed.

Section SeqCompactCompact.

  Context `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 2. The Lebesgue number of a sequentially compact subset *)

  Theorem lebesgue_number_seq `{HasTrChoice 0 nat} (K : X -> HProp) (sK : IsSeqCompact d K)
    {I : Type} (U : I -> X -> HProp) (oU : forall i, is_open (U i)) (c : covers U K)
    : merely {δ : R & ((0 < δ)
                       * forall x, K x -> merely {i : I & subset (ball d x δ) (U i)})%type}.
  Proof.
    destruct (LEM (merely {δ : R & ((0 < δ)
                   * forall x, K x -> merely {i : I & subset (ball d x δ) (U i)})%type}) _)
      as [h | nh]; [exact h |].
    apply Empty_rec.
    pose (B := fun n => {x : X & (K x
                                  * ~ merely {i : I & subset (ball d x (/ INR (S n))) (U i)})%type}).
    pose proof (ishset_metric d).
    assert (hB : forall n, IsHSet (B n)) by (intros n; exact _).
    assert (pick : forall n, merely (B n)).
    { intros n. destruct (LEM (merely (B n)) _) as [m | nm]; [exact m |].
      elim nh. refine (tr (/ INR (S n); (Rinv_INR_S_pos n, fun x k => _))).
      destruct (LEM (merely {i : I & subset (ball d x (/ INR (S n))) (U i)}) _)
        as [a | na]; [exact a |].
      exact (Empty_rec (nm (tr (x; (k, na))))). }
    refine (Trunc_rec (fun f : forall n, B n => _) (hasochoice B hB pick)).
    pose proof (sK (fun n => (f n).1) (fun n => fst (f n).2)) as s. strip_truncations.
    destruct s as [φ [hφ [x [k l]]]].
    pose proof (c x k) as ci. strip_truncations. destruct ci as [i ui].
    pose proof (fst (open_metric_iff d (U i)) (oU i) x ui) as r. strip_truncations.
    destruct r as [r [pr sr]].
    pose proof (fst (is_lim_sequence_metric_iff d _ x) l (r / 2) (Rhalf_pos r pr)) as a1.
    pose proof (Rinv_INR_lt (r / 2) (Rhalf_pos r pr)) as a2.
    strip_truncations. destruct a1 as [N1 a1], a2 as [N2 a2].
    pose (k0 := nat_max N1 N2).
    refine (snd (f (φ k0)).2 (tr (i; fun z bz => sr z _))).
    pose proof (a1 k0 (leq_nat_max_l _ _)).
    pose proof (a2 (φ k0) (leq_trans (leq_nat_max_r N1 N2) (increasing_index_ge φ hφ _))).
    pose proof (dist_tri x (f (φ k0)).1 z). cbn in *. linarith.
  Qed.

  (** * 3. The greedy sequence and total boundedness *)

  Section Greedy.

    Context (K : X -> HProp) (e : R)
      (f : forall l : list X, (forall y, InList y l -> K y)
                             -> {x : X & (K x * forall y, InList y l -> e ≤ d y x)%type}).

    (** The points chosen so far, each in [K]; each step adds the point
        [f] gives for the list before it. *)
    Fixpoint greedy (n : nat) : {l : list X & forall y, InList y l -> K y}.
    Proof.
      destruct n as [| n].
      - exact (nil; fun y h => Empty_rec h).
      - refine ((f (greedy n).1 (greedy n).2).1 :: (greedy n).1; _).
        intros y [q | h].
        + exact (transport K q (fst (f _ _).2)).
        + exact ((greedy n).2 y h).
    Defined. (* computes: a list of length n *)

    Definition greedy_pt (n : nat) : X := (f (greedy n).1 (greedy n).2).1.

    Lemma greedy_pt_in (n : nat) : K (greedy_pt n).
    Proof. exact (fst (f _ _).2). Qed.

    Lemma greedy_in (m n : nat) (p : (m < n)%nat) : InList (greedy_pt m) (greedy n).1.
    Proof.
      induction p as [| n p IH].
      - exact (inl idpath).
      - exact (inr IH).
    Qed.

    Lemma greedy_far (m n : nat) (p : (m < n)%nat) : e ≤ d (greedy_pt m) (greedy_pt n).
    Proof. exact (snd (f _ _).2 _ (greedy_in m n p)). Qed.

  End Greedy.

  Theorem seq_compact_totally_bounded `{HasTrChoice 0 (list X)} (K : X -> HProp)
    (sK : IsSeqCompact d K) : IsTotallyBounded d K.
  Proof.
    intros e p.
    destruct (LEM (merely {l : list X & ((forall y, InList y l -> K y)
               * (forall x, K x -> merely {y : X & (InList y l * (d y x < e))%type}))%type}) _)
      as [h | nh]; [exact h |].
    apply Empty_rec.
    pose (B := fun l : list X => (forall y, InList y l -> K y)
                                 -> {x : X & (K x * forall y, InList y l -> e ≤ d y x)%type}).
    pose proof (ishset_metric d).
    assert (hB : forall l, IsHSet (B l)) by (intros l; exact _).
    assert (pick : forall l, merely (B l)).
    { intros l. destruct (LEM (forall y, InList y l -> K y) _) as [kl | nkl].
      - destruct (LEM (merely {x : X & (K x * forall y, InList y l -> e ≤ d y x)%type}) _)
          as [m | nm].
        + exact (Trunc_functor (-1) (fun m _ => m) m).
        + elim nh. refine (tr (l; (kl, fun x k => _))).
          destruct (LEM (merely {y : X & (InList y l * (d y x < e))%type}) _)
            as [a | na]; [exact a |].
          elim nm. refine (tr (x; (k, fun y hy => _))).
          destruct (Rle_lt_dec e (d y x)) as [le | lt]; [exact le |].
          elim na. exact (tr (y; (hy, lt))).
      - exact (tr (fun kl => Empty_rec (nkl kl))). }
    refine (Trunc_rec (fun f : forall l, B l => _) (hasochoice B hB pick)).
    pose proof (sK (greedy_pt K e f) (greedy_pt_in K e f)) as s. strip_truncations.
    destruct s as [φ [hφ [x [_ l]]]].
    pose proof (fst (is_lim_sequence_metric_iff d _ x) l (e / 2) (Rhalf_pos e p)) as a.
    strip_truncations. destruct a as [N a].
    pose proof (a N (leq_refl N)). pose proof (a (S N) (leq_succ_r (leq_refl N))).
    pose proof (greedy_far K e f (φ N) (φ (S N)) (hφ N)).
    pose proof (dist_tri (greedy_pt K e f (φ N)) x (greedy_pt K e f (φ (S N)))).
    pose proof (dist_sym x (greedy_pt K e f (φ N))). cbn in *. linarith.
  Qed.

  (** * 4. Sequentially compact subsets are compact *)

  (** A net at the Lebesgue radius: each of its balls lies in a member
      of the cover, and these members cover [K]. *)
  Theorem compact_of_seq_compact_totally_bounded `{HasTrChoice 0 nat} (K : X -> HProp)
    (sK : IsSeqCompact d K) (tK : IsTotallyBounded d K) : IsCompact K.
  Proof.
    intros I U oU c.
    pose proof (lebesgue_number_seq K sK U oU c) as a. strip_truncations.
    destruct a as [δ [pδ a]].
    pose proof (tK δ pδ) as t. strip_truncations. destruct t as [l [kl t]].
    refine (Trunc_functor (-1) _ (list_merely_choice (fun y i => subset (ball d y δ) (U i)) l
                                     (fun y h => a y (kl y h)))).
    intros [li q]. refine (li; fun x k => _).
    pose proof (t x k) as b. strip_truncations. destruct b as [y [hy b]].
    refine (Trunc_functor (-1) _ (q y hy)). intros [i [hi s]]. exact (i; (hi, s x b)).
  Qed.

  Theorem seq_compact_compact `{HasTrChoice 0 nat} `{HasTrChoice 0 (list X)} (K : X -> HProp)
    (sK : IsSeqCompact d K) : IsCompact K.
  Proof.
    exact (compact_of_seq_compact_totally_bounded K sK (seq_compact_totally_bounded K sK)).
  Qed.

  Theorem compact_iff_seq_compact `{HasTrChoice 0 nat} `{HasTrChoice 0 (list X)}
    (K : X -> HProp)
    : IsCompact K <-> IsSeqCompact d K.
  Proof.
    split.
    - exact (compact_seq_compact d K).
    - exact (seq_compact_compact K).
  Qed.

End SeqCompactCompact.

(** * 5. Examples *)

(** The greedy list starts empty, and its first point is the one [f]
    gives for the empty list. *)
Example greedy_zero {X : Type} (d : X -> X -> R) (K : X -> HProp) (e : R)
  (f : forall l : list X, (forall y, InList y l -> K y)
                         -> {x : X & (K x * forall y, InList y l -> e ≤ d y x)%type})
  : (greedy d K e f 0).1 = nil := idpath.

Example greedy_one {X : Type} (d : X -> X -> R) (K : X -> HProp) (e : R)
  (f : forall l : list X, (forall y, InList y l -> K y)
                         -> {x : X & (K x * forall y, InList y l -> e ≤ d y x)%type})
  : (greedy d K e f 1).1 = greedy_pt d K e f 0 :: nil := idpath.
