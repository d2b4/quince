(** Expectations of products of an independent sequence. For an
    independent sequence [g] of integrable random variables and
    measurable [h k], [Π_{k<N} h k ∘ g k] is integrable with
    [E Π_{k<N} h k ∘ g k = Π_{k<N} E (h k ∘ g k)]. For non-negative
    factors this is IndependentSeqNonneg. For signed ones, by induction
    on [m], the statement holds when the factors from [m] on are
    non-negative: the factor [m] is [(h m)⁺ - (h m)⁻], each part
    non-negative, and the product is linear in it. With [h k] the
    exponentials [e^{λ y}] this is the product Hoeffding's inequality
    needs.

    The induction changes [h], not the sequence: each step takes the
    independence of [h k ∘ g k] from that of [g], at the same universes,
    and needs no countable choice.

    Original; Durrett, *Probability: Theory and Examples*, Theorem 2.1.12
    (expectations of products of independent variables), for the
    statement.

    Contents:
    1. Products of integrable variables
    2. Functions of an independent sequence

    Layer: Probability.
    Dependencies: IndependentSeqNonneg, IndependentProduct, Independence,
    LebesgueExpectation, ProbabilityMeasure; Measure IntegralLinear,
    Integrable, MeasurableReal, ExtendedReal, Borel, MeasurableMap,
    SigmaAlgebra; Analysis InfiniteProduct; Reals Axioms, Ring, Order,
    MinMax, Parts; Hierarchy Operations, Notations, Orders, OrderedRing,
    RangeSum; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order MinMax Parts.
From Quince.Analysis Require Import InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal MeasurableReal
  Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentProduct IndependentSeqNonneg.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Products of integrable variables *)

Section Signed.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (N : nat).

  Context (g : nat -> X -> R) (hm : forall k, IsMeasurableMap (g k)) (hi : IndependentRVSeq P g).

  (** The statement for [h k ∘ g k] when the factors from [m] on are
      non-negative. The induction changes [h], not [g]: each step takes
      the independence of [h k ∘ g k] from that of [g] afresh, at the
      same universes. *)
  Lemma expectation_prod_from (m : nat) (h : nat -> R -> R) (hh : forall k, IsMeasurableMap (h k))
    (hint : forall k, IsIntegrable (pmeasure P) (fun x => h k (g k x)))
    (hpos : forall k, (m <= k)%nat -> (k < N)%nat -> forall x, 0 ≤ h k (g k x))
    : IsIntegrable (pmeasure P) (fun x => prod_range (fun k => h k (g k x)) N)
      * (expectation P (fun x => prod_range (fun k => h k (g k x)) N)
         = prod_range (fun k => expectation P (fun x => h k (g k x))) N).
  Proof.
    revert h hh hint hpos. induction m as [| m IH]; intros h hh hint hpos.
    { exact (expectation_prod_nonneg P N (fun k x => h k (g k x)) (fun k => measurable_compose (g k) (h k))
               (independent_seq_compose P g hi h hh) hint (fun k lt => hpos k (leq_zero_l k) lt)). }
    destruct (dec (m < N)%nat) as [lm | lm].
    2: { refine (IH h hh hint (fun k l l' => _)). destruct (lm (leq_trans (leq_succ l) l')). }
    assert (lnl : forall k, (m <= k)%nat -> k <> m -> (m.+1 <= k)%nat).
    { intros k l ne. destruct (dec (m < k)%nat) as [q | q]; [exact q |].
      destruct (ne (leq_antisym (fst leq_iff_not_gt q) l)). }
    (* The factor [m] replaced by its positive and by its negative part. *)
    pose (hp := fun k => match dec (k = m) with inl _ => (fun y => Rmax (h k y) 0) | inr _ => h k end).
    pose (hn := fun k => match dec (k = m) with inl _ => (fun y => Rmax (- h k y) 0) | inr _ => h k end).
    assert (ep : hp m = fun y => Rmax (h m y) 0).
    { unfold hp. destruct (dec (m = m)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. }
    assert (en : hn m = fun y => Rmax (- h m y) 0).
    { unfold hn. destruct (dec (m = m)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. }
    assert (op : forall k, k <> m -> hp k = h k).
    { intros k ne. unfold hp. destruct (dec (k = m)) as [q | _]; [destruct (ne q) | reflexivity]. }
    assert (on : forall k, k <> m -> hn k = h k).
    { intros k ne. unfold hn. destruct (dec (k = m)) as [q | _]; [destruct (ne q) | reflexivity]. }
    assert (hhp : forall k, IsMeasurableMap (hp k)).
    { intros k. unfold hp. destruct (dec (k = m));
        [exact (measurable_real_max (h k) (fun _ => 0)) | exact (hh k)]. }
    assert (hhn : forall k, IsMeasurableMap (hn k)).
    { intros k. unfold hn. destruct (dec (k = m)); [| exact (hh k)].
      pose proof (measurable_real_opp (h k)). exact (measurable_real_max (fun y => - h k y) (fun _ => 0)). }
    assert (hintp : forall k, IsIntegrable (pmeasure P) (fun x => hp k (g k x))).
    { intros k. unfold hp. destruct (dec (k = m));
        [exact (integrable_part_pos P (fun x => h k (g k x))) | exact (hint k)]. }
    assert (hintn : forall k, IsIntegrable (pmeasure P) (fun x => hn k (g k x))).
    { intros k. unfold hn. destruct (dec (k = m));
        [exact (integrable_part_neg P (fun x => h k (g k x))) | exact (hint k)]. }
    assert (hposp : forall k, (m <= k)%nat -> (k < N)%nat -> forall x, 0 ≤ hp k (g k x)).
    { intros k l l' x. unfold hp. destruct (dec (k = m)) as [q | q];
        [exact (Rmax_r _ _) | exact (hpos k (lnl k l q) l' x)]. }
    assert (hposn : forall k, (m <= k)%nat -> (k < N)%nat -> forall x, 0 ≤ hn k (g k x)).
    { intros k l l' x. unfold hn. destruct (dec (k = m)) as [q | q];
        [exact (Rmax_r _ _) | exact (hpos k (lnl k l q) l' x)]. }
    destruct (IH hp hhp hintp hposp) as [ip epr]. destruct (IH hn hhn hintn hposn) as [inn enr].
    (* [- 1] is written [- (1 : R)]: a bare [-1] is read as a truncation index. *)
    assert (pw : forall x, prod_range (fun k => h k (g k x)) N
                           = 1 * prod_range (fun k => hp k (g k x)) N
                             + (- (1 : R)) * prod_range (fun k => hn k (g k x)) N).
    { intros x. refine (prod_range_linear _ _ _ 1 (- (1 : R)) m _ (fun k ne => ap10 (op k ne) _)
                          (fun k ne => ap10 (on k ne) _) N lm).
      rewrite ep, en.
      transitivity (Rmax (h m (g m x)) 0 - Rmax (- h m (g m x)) 0);
        [exact (pos_part_minus_neg_part _)^ | ring_paths]. }
    rewrite (path_forall _ _ pw).
    split; [exact _ |].
    rewrite (expectation_plus P (fun x => 1 * prod_range (fun k => hp k (g k x)) N)
               (fun x => (- (1 : R)) * prod_range (fun k => hn k (g k x)) N)),
      (expectation_scal P 1 (fun x => prod_range (fun k => hp k (g k x)) N)),
      (expectation_scal P (- (1 : R)) (fun x => prod_range (fun k => hn k (g k x)) N)), epr, enr.
    symmetry.
    refine (prod_range_linear _ _ _ 1 (- (1 : R)) m _
              (fun k ne => ap (fun q => expectation P (fun x => q (g k x))) (op k ne))
              (fun k ne => ap (fun q => expectation P (fun x => q (g k x))) (on k ne)) N lm).
    rewrite ep, en, (expectation_parts P (fun x => h m (g m x))). ring_paths.
  Qed.

End Signed.
(** * 2. Functions of an independent sequence *)

(** [Π_{k<n} h k ∘ f k]. *)
Definition block_prod {X : Type} (f : nat -> X -> R) (h : nat -> R -> R) (n : nat) (x : X) : R
  := prod_range (fun k => h k (f k x)) n.

Example block_prod_zero {X : Type} (f : nat -> X -> R) (h : nat -> R -> R) (x : X)
  : block_prod f h 0 x = 1 := idpath.

Section Block.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (h : nat -> R -> R) (hh : forall k, IsMeasurableMap (h k))
    (hint : forall k, IsIntegrable (pmeasure P) (fun x => h k (f k x))).

  Theorem expectation_block_prod (n : nat)
    : IsIntegrable (pmeasure P) (block_prod f h n)
      * (expectation P (block_prod f h n) = prod_range (fun k => expectation P (fun x => h k (f k x))) n).
  Proof.
    exact (expectation_prod_from P n f hm hi n h hh hint
             (fun k l l' => Empty_rec (lt_irrefl _ (leq_trans l' l)))).
  Qed.

End Block.
