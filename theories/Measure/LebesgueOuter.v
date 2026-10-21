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

  Lemma term_le_sum_range (a : nat -> ennreal) (k : nat) : a k ≤ sum_range a (S k).
  Proof. exact (transport (fun w => _ ≤ w) (ennreal_plus_comm _ _) (ennreal_le_plus_r _ _)). Qed.

  (** Partial sums of outer measures below [T] make each outer measure
      a finite [r k], with the partial sums of the [r k] below [T]. *)
  Lemma outer_terms_finite (U : nat -> R -> HProp) (T : R) (hT : 0 ≤ T)
    (h : forall n, sum_range (fun k => lebesgue_outer (U k)) n ≤ fin T hT)
    : {r : nat -> R & {hr : forall k, 0 ≤ r k &
        prod (forall k, is_outer_measure (U k) (r k)) (forall n, sum_range r n ≤ T)}}.
  Proof.
    pose (v := fun k => ennreal_finite _ T hT (transitivity (term_le_sum_range _ k) (h (S k)))).
    refine ((fun k => (v k).1); ((fun k => (v k).2.1);
              (fun k => snd (lebesgue_outer_iff (U k) _ _) (v k).2.2, fun n => _))).
    pose proof (h n) as hn.
    assert (e : (fun k => lebesgue_outer (U k)) = (fun k => of_real ((v k).1))).
    { apply path_forall. intro k. exact ((v k).2.2 @ (of_real_fin _ _)^). }
    rewrite e, (sum_range_of_real _ (fun k => (v k).2.1) n),
      (of_real_fin _ (sum_range_nonneg _ n (fun i _ => (v i).2.1))) in hn.
    exact hn.
  Qed.

  (** * 3. Countable subadditivity *)

  (** Covers [I k] of the [U k], listed along [diag_pair], cover the
      union; their first [tri (S N)] lengths sum to rows of the [I k]. *)
  Lemma diag_cover (U : nat -> R -> HProp) (I : nat -> nat -> R * R)
    (cI : forall k, IsIntervalCover (U k) (I k))
    : IsIntervalCover (sup U) (fun m => I (fst (diag_pair m)) (snd (diag_pair m))).
  Proof.
    refine (fun m => fst (cI (fst (diag_pair m))) (snd (diag_pair m)), _).
    intros x w. strip_truncations. destruct w as [k u].
    pose proof (snd (cI k) x u) as c. strip_truncations. destruct c as [j oj].
    refine (tr ((k + tri (k + j))%nat; _)). rewrite (diag_pair_surjective k j). exact oj.
  Qed.

  Lemma diag_cover_length (I : nat -> nat -> R * R) (le : forall k n, fst (I k n) ≤ snd (I k n))
    (b : nat -> R) (row : forall k n, sum_range (interval_length (I k)) n ≤ b k) (N : nat)
    : sum_f_R0 (interval_length (fun m => I (fst (diag_pair m)) (snd (diag_pair m)))) N
      ≤ sum_range b (S N).
  Proof.
    refine (Rle_trans _ _ _ (sum_range_le_length _ (fun m => sub_nonneg_of_le _ _ (le _ _))
                               (S N) (tri (S N)) (leq_add_r (S N) (tri N))) _).
    refine (transport (fun w => w ≤ _)
              (fold_range_diag (fun k j => interval_length (I k) j) (S N))^ _).
    exact (sum_range_le _ _ (S N) (fun k _ => row k _)).
  Qed.

  Context `{HasTrChoice 0 nat}.

  Theorem lebesgue_outer_sigma_subadditive (U : nat -> R -> HProp) (t : ennreal)
    (h : forall n, sum_range (fun k => lebesgue_outer (U k)) n ≤ t)
    : lebesgue_outer (sup U) ≤ t.
  Proof.
    destruct t as [[T hT] | []]; [| apply le_infty].
    destruct (outer_terms_finite U T hT h) as [r [hr [om sr]]].
    apply lebesgue_outer_le_fin. intros eps pe.
    pose (B := fun k => {I : nat -> R * R & prod (IsIntervalCover (U k) I)
                  (forall N, sum_f_R0 (interval_length I) N ≤ r k + halves eps k)}).
    assert (hB : forall k, IsHSet (B k)) by (intro k; exact _).
    refine (Trunc_rec (fun C : forall k, B k => _)
              (hasochoice B hB (fun k => snd (om k) _ (halves_pos eps pe k)))).
    assert (row : forall k n, sum_range (interval_length (C k).1) n ≤ r k + halves eps k).
    { intros k [| n]; [| exact (snd (C k).2 n)].
      exact (Rplus_le_0_compat _ _ (hr k) (Rlt_le_incl _ _ (halves_pos eps pe k))). }
    refine (tr (_; (diag_cover U (fun k => (C k).1) (fun k => fst (C k).2), fun N => _))).
    refine (Rle_trans _ _ _ (diag_cover_length _ (fun k => fst (fst (C k).2)) _ row N) _).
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
