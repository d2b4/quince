(** The Lebesgue outer measure is an outer measure. [lebesgue_outer] of
    section 13 is [0] on the empty subset and monotone; under
    [ExcludedMiddle] and countable choice for families of sets (the
    kernel's [HasTrChoice 0 nat], as [Topology/NearestExists] takes it)
    it is countably subadditive. If the partial sums of the outer
    measures [r k] of the [U k] stay below [T], then for every [eps]
    choose a cover of each [U k] of total length at most
    [r k + eps / 2^(k+1)]; listed along [diag_pair], the covers form one
    cover of the union, whose first [tri D] lengths sum to the rows of
    the covers, so at most [T + eps]. Without some choice the statement
    fails: in a model where [R] is a countable union of countable sets,
    each term has outer measure [0] and the union does not.

    Original; Folland, *Real Analysis*, proposition 1.10 and the
    construction of section 1.5, and Royden, *Real Analysis*, chapter 2,
    for the statements.

    Contents:
    1. Halving tolerances
    2. Finite values and outer bounds
    3. Countable subadditivity
    4. An outer measure

    Layer: Measure.
    Dependencies: Caratheodory, ExtendedSeries, ExtendedSup,
    ExtendedReal, OuterMeasure, IntervalLength; Numbers Linarith;
    Analysis Sequences; Reals Axioms, Ring, Order, Inequalities, Sum;
    Hierarchy Operations, Notations, Orders, Ring, OrderedRing, Monoid,
    RangeSum, DiagonalSum, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle,
    Projective, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Projective Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing Monoid RangeSum
  DiagonalSum HPropLattice CompleteLattice Subsets OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Sum.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import IntervalLength OuterMeasure ExtendedReal ExtendedSup
  ExtendedSeries Caratheodory.

Local Open Scope hierarchy_scope.

#[local] Instance iscommutativemonoid_plus_lebesgue : IsCommutativeMonoid (A := R) plus zero
  := semiring_plus_monoid (IsSemiRing := issemiring_isring (A := R)).

(** * 1. Halving tolerances *)

(** [eps / 2], [eps / 4], [eps / 8], ... *)
Fixpoint halves (eps : R) (k : nat) : R
  := match k with O => eps / 2 | S k => halves eps k / 2 end.

Example halves_one (eps : R) : halves eps 1 = eps / 2 / 2 := idpath.

Lemma halves_pos (eps : R) (pe : 0 < eps) (k : nat) : 0 < halves eps k.
Proof. induction k as [| k IH]; [exact (Rhalf_pos _ pe) | exact (Rhalf_pos _ IH)]. Qed.

Lemma sum_halves (eps : R) (n : nat)
  : sum_range (halves eps) n + (halves eps n + halves eps n) = eps.
Proof.
  induction n as [| n IH].
  - refine (_ @ Rhalf_sum eps). change (0 + (eps / 2 + eps / 2) = eps / 2 + eps / 2). ring_paths.
  - refine (_ @ IH). change (sum_range (halves eps) n + halves eps n
                              + (halves eps n / 2 + halves eps n / 2)
                             = sum_range (halves eps) n + (halves eps n + halves eps n)).
    rewrite (Rhalf_sum (halves eps n)). ring_paths.
Qed.

Lemma sum_halves_le (eps : R) (pe : 0 < eps) (n : nat) : sum_range (halves eps) n ≤ eps.
Proof.
  pose proof (halves_pos eps pe n) as hp.
  refine (transport (fun w => sum_range (halves eps) n ≤ w) (sum_halves eps n) _).
  exact (Rle_plus_nonneg _ _ (Rlt_le_incl _ _ (Rplus_lt_0_compat _ _ hp hp))).
Qed.

Lemma sum_range_le_of_leq (g : nat -> R) (hg : forall n, 0 ≤ g n) (n m : nat)
  (p : (n <= m)%nat)
  : sum_range g n ≤ sum_range g m.
Proof.
  induction p as [| m p IH]; [exact (Rle_refl _) |].
  exact (Rle_trans _ _ _ IH (Rle_plus_nonneg _ _ (hg m))).
Qed.

(** * 2. Finite values and outer bounds *)

Definition ennreal_finite (a : ennreal) (y : R) (hy : 0 ≤ y) (p : a ≤ fin y hy)
  : {r : R & {hr : 0 ≤ r & a = fin r hr}}
  := match a as a' return a' ≤ fin y hy -> {r : R & {hr : 0 ≤ r & a' = fin r hr}} with
     | inl x => fun _ => (x.1; (x.2; idpath))
     | inr _ => fun p => Empty_rec p
     end p.

Example ennreal_finite_at (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : x ≤ y)
  : (ennreal_finite (fin x hx) y hy p).1 = x := idpath.

Section Subadditive.

  Context `{Funext} `{ExcludedMiddle}.

  Lemma lebesgue_outer_le_fin (A : R -> HProp) (T : R) (hT : 0 ≤ T)
    (h : forall eps, 0 < eps -> outer_bound A (T + eps))
    : lebesgue_outer A ≤ fin T hT.
  Proof.
    pose (a := lebesgue_outer A). assert (ea : lebesgue_outer A = a) by reflexivity.
    clearbody a. rewrite ea. destruct a as [[m hm] | []].
    - pose proof (snd (lebesgue_outer_iff A m hm) ea) as om. change (m ≤ T).
      apply Rle_of_le_plus. intros eps pe. exact (fst om _ (h eps pe)).
    - elim (fst (lebesgue_outer_infty A) ea (tr (T + 1; h 1 Rlt_0_1))).
  Qed.

  (** * 3. Countable subadditivity *)

  Context `{HasTrChoice 0 nat}.

  Theorem lebesgue_outer_sigma_subadditive (U : nat -> R -> HProp) (t : ennreal)
    (h : forall n, sum_range (fun k => lebesgue_outer (U k)) n ≤ t)
    : lebesgue_outer (sup U) ≤ t.
  Proof.
    destruct t as [[T hT] | []]; [| apply le_infty].
    assert (term : forall k, lebesgue_outer (U k) ≤ fin T hT).
    { intro k. refine (transitivity _ (h (S k))).
      exact (transport (fun w => _ ≤ w) (ennreal_plus_comm _ _) (ennreal_le_plus_r _ _)). }
    pose (v := fun k => ennreal_finite _ T hT (term k)).
    pose (r := fun k => (v k).1).
    pose (hr := fun k => (v k).2.1).
    assert (om : forall k, is_outer_measure (U k) (r k)).
    { intro k. exact (snd (lebesgue_outer_iff (U k) (r k) (hr k)) (v k).2.2). }
    assert (sr : forall n, sum_range r n ≤ T).
    { intro n. pose proof (h n) as hn.
      assert (e : (fun k => lebesgue_outer (U k)) = (fun k => of_real (r k))).
      { apply path_forall. intro k. exact ((v k).2.2 @ (of_real_fin (r k) (hr k))^). }
      rewrite e, (sum_range_of_real r hr n),
        (of_real_fin _ (sum_range_nonneg r n (fun i _ => hr i))) in hn.
      exact hn. }
    apply lebesgue_outer_le_fin. intros eps pe.
    pose (B := fun k => {I : nat -> R * R & prod (IsIntervalCover (U k) I)
                  (forall N, sum_f_R0 (interval_length I) N ≤ r k + halves eps k)}).
    assert (hB : forall k, IsHSet (B k)) by (intro k; exact _).
    refine (Trunc_rec (fun C : forall k, B k => _)
              (hasochoice B hB (fun k => snd (om k) _ (halves_pos eps pe k)))).
    pose (J := fun m => (C (fst (diag_pair m))).1 (snd (diag_pair m))).
    assert (ok : forall m, fst (J m) ≤ snd (J m)).
    { intro m. exact (fst (fst (C (fst (diag_pair m))).2) (snd (diag_pair m))). }
    assert (row : forall k n, sum_range (interval_length (C k).1) n ≤ r k + halves eps k).
    { intros k [| n].
      - exact (Rplus_le_0_compat _ _ (hr k) (Rlt_le_incl _ _ (halves_pos eps pe k))).
      - exact (snd (C k).2 n). }
    refine (tr (J; ((ok, _), _))).
    - intros x w. strip_truncations. destruct w as [k u].
      pose proof (snd (fst (C k).2) x u) as c. strip_truncations. destruct c as [j oj].
      refine (tr ((k + tri (k + j))%nat; _)). unfold J. rewrite (diag_pair_surjective k j).
      exact oj.
    - intro N.
      assert (lenJ : forall m, 0 ≤ interval_length J m).
      { intro m. exact (sub_nonneg_of_le _ _ (ok m)). }
      refine (Rle_trans _ _ _ (sum_range_le_of_leq _ lenJ (S N) (tri (S N))
                                 (leq_add_r (S N) (tri N))) _).
      refine (transport (fun w => w ≤ _)
                (fold_range_diag (fun k j => interval_length (C k).1 j) (S N))^ _).
      refine (Rle_trans _ (sum_range (fun k => r k + halves eps k) (S N)) _
                (sum_range_le _ _ (S N) (fun k _ => row k _)) _).
      refine (transport (fun w => w ≤ _) (fold_range_op r (halves eps) (S N))^ _).
      exact (Rplus_le_compat _ _ _ _ (sr (S N)) (sum_halves_le eps pe (S N))).
  Qed.

  (** * 4. An outer measure *)

  Global Instance isoutermeasure_lebesgue : IsOuterMeasure lebesgue_outer.
  Proof.
    snapply Build_IsOuterMeasure.
    - apply le_zero_eq. refine (transitivity (lebesgue_outer_mono ⊥ _ _) _).
      + intros x e. destruct e.
      + exact (transport (fun w => w ≤ 0) (lebesgue_outer_point 0)^ (reflexivity _)).
    - exact lebesgue_outer_mono.
    - exact lebesgue_outer_sigma_subadditive.
  Qed.

End Subadditive.
