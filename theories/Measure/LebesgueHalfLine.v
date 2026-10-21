(** Half-lines are Lebesgue measurable. For a real [t], the half-line
    [t < x] splits every subset [A] of [R] additively under
    [lebesgue_outer], so it is Carathéodory measurable; under
    Univalence, [ExcludedMiddle] and countable choice, which
    [LebesgueOuter] needs to make [lebesgue_outer] an outer measure.
    Given a cover of [A] within [eps] of its outer measure, cutting each
    interval at [t] gives a cover of the part of [A] above [t] and,
    with one more interval of length [eps] around [t], a cover of the
    rest; the two pieces of an interval have its length between them.
    The complementary half-line [x ≤ t] follows.

    Original; Folland, *Real Analysis*, section 1.5, and Royden, *Real
    Analysis*, chapter 2 (the measurability of intervals), for the
    statements.

    Contents:
    1. Lengths in [[0, ∞]]
    2. Cutting a cover at a point
    3. Half-lines measurable

    Layer: Measure.
    Dependencies: LebesgueOuter, Caratheodory, ExtendedSeries,
    ExtendedSup, ExtendedReal, OuterMeasure, IntervalLength; Numbers
    Linarith; Analysis Sequences; Reals Axioms, Ring, Order,
    Inequalities, MinMax, Sum; Hierarchy Operations, Notations, Orders,
    OrderedRing, RangeSum, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle,
    Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Projective.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum
  HPropLattice CompleteLattice Subsets OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Sum.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import IntervalLength OuterMeasure ExtendedReal ExtendedSup
  ExtendedSeries Caratheodory LebesgueOuter.

Local Open Scope hierarchy_scope.

(** * 1. Lengths in [[0, ∞]] *)

Lemma Rmin_plus_Rmax (x y : R) : Rmin x y + Rmax x y = x + y.
Proof.
  destruct (Rle_lt_dec x y) as [p | p].
  - rewrite (Rmin_left _ _ p), (Rmax_right _ _ p). reflexivity.
  - pose proof (Rlt_le_incl _ _ p) as q.
    rewrite (Rmin_right _ _ q), (Rmax_left _ _ q). ring_paths.
Qed.

(** What is below [a] plus every positive real is below [a]. *)
Lemma ennreal_le_of_le_plus (x : ennreal) (a : R) (ha : 0 ≤ a)
  (h : forall eps, 0 < eps -> x ≤ of_real (a + eps + eps))
  : x ≤ fin a ha.
Proof.
  assert (pos : forall eps, 0 < eps -> 0 ≤ a + eps + eps).
  { intros eps pe. pose proof (Rlt_le_incl _ _ pe). linarith. }
  destruct x as [[y hy] | []].
  - change (y ≤ a). apply Rle_of_le_plus. intros eps pe.
    pose proof (h (eps / 2) (Rhalf_pos _ pe)) as hl.
    rewrite (of_real_fin _ (pos _ (Rhalf_pos _ pe))) in hl.
    change (y ≤ a + eps / 2 + eps / 2) in hl.
    refine (transport (fun w => y ≤ w) _ hl).
    refine (_ @ ap (plus a) (Rhalf_sum eps)). ring_paths.
  - pose proof (h 1 Rlt_0_1) as hl. rewrite (of_real_fin _ (pos _ Rlt_0_1)) in hl. destruct hl.
Qed.

Section HalfLine.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma lebesgue_outer_interval (c d : R) (p : c ≤ d)
    : lebesgue_outer (open_interval c d) ≤ of_real (d - c).
  Proof.
    rewrite (of_real_fin _ (sub_nonneg_of_le _ _ p)).
    apply lebesgue_outer_le_fin. intros eps pe.
    pose (I := fun n : nat => match n with O => (c, d) | S _ => (c, c) end).
    assert (sI : forall N, sum_f_R0 (interval_length I) N = d - c).
    { intro N. induction N as [| N IH].
      - change (0 + (d - c) = d - c). ring_paths.
      - refine (tech5 _ N @ _). rewrite IH. change (d - c + (c - c) = d - c). ring_paths. }
    refine (tr (I; ((fun n => _, fun x w => tr (0%nat; w)), fun N => _))).
    - destruct n; [exact p | exact (Rle_refl c)].
    - rewrite sI. exact (Rle_plus_nonneg _ _ (Rlt_le_incl _ _ pe)).
  Qed.

  (** * 2. Cutting a cover at a point *)

  (** The sum of the lengths of the intervals of a sequence covering a
      subset bounds its outer measure. *)
  Lemma lebesgue_outer_le_esum (A : R -> HProp) (I : nat -> R * R)
    (le : forall n, fst (I n) ≤ snd (I n))
    (cv : forall x, A x -> merely {n : nat & open_interval (fst (I n)) (snd (I n)) x})
    : lebesgue_outer A ≤ esum (fun n => of_real (interval_length I n)).
  Proof.
    refine (transitivity (lebesgue_outer_mono _ (sup (fun n => open_interval (fst (I n)) (snd (I n))))
                            (fun x a => cv x a)) _).
    apply outer_sigma_subadditive. intro n.
    exact (transitivity (sum_range_mono _ _ (fun k => lebesgue_outer_interval _ _ (le k)) n)
             (le_esum _ n)).
  Qed.

  Definition cut_below (t : R) (I : nat -> R * R) (n : nat) : R * R
    := (Rmin (fst (I n)) t, Rmin (snd (I n)) t).

  Definition cut_above (t : R) (I : nat -> R * R) (n : nat) : R * R
    := (Rmax (fst (I n)) t, Rmax (snd (I n)) t).

  Example cut_above_at (t : R) (I : nat -> R * R) (n : nat)
    : cut_above t I n = (Rmax (fst (I n)) t, Rmax (snd (I n)) t) := idpath.

  Lemma Rmin_le_compat_r (x y t : R) (p : x ≤ y) : Rmin x t ≤ Rmin y t.
  Proof. exact (Rmin_glb _ _ _ (Rle_trans _ _ _ (Rmin_l _ _) p) (Rmin_r _ _)). Qed.

  Lemma Rmax_le_compat_r (x y t : R) (p : x ≤ y) : Rmax x t ≤ Rmax y t.
  Proof. exact (Rmax_lub _ _ _ (Rle_trans _ _ _ p (Rmax_l _ _)) (Rmax_r _ _)). Qed.

  Lemma cut_lengths (t : R) (I : nat -> R * R) (le : forall n, fst (I n) ≤ snd (I n)) (n : nat)
    : of_real (interval_length (cut_below t I) n) + of_real (interval_length (cut_above t I) n)
      = of_real (interval_length I n).
  Proof.
    refine ((of_real_plus _ _ (sub_nonneg_of_le _ _ (Rmin_le_compat_r _ _ t (le n)))
               (sub_nonneg_of_le _ _ (Rmax_le_compat_r _ _ t (le n))))^ @ ap of_real _).
    unfold interval_length, cut_below, cut_above. cbn.
    pose proof (Rmin_plus_Rmax (fst (I n)) t) as e1.
    pose proof (Rmin_plus_Rmax (snd (I n)) t) as e2.
    refine (_ @ ap011 (fun u v => u - v) e2 e1 @ _); ring_paths.
  Qed.

  (** * 3. Half-lines measurable *)

  Definition half_line_gt (t : R) : R -> HProp := fun x => Build_HProp (t < x).

  Example half_line_gt_at (t x : R) : half_line_gt t x = Build_HProp (t < x) := idpath.

  (** A cover of [A] cut at [t]: the parts above [t] cover the part of
      [A] above [t]; the parts below, with an interval of length [eps]
      around [t], cover the rest. *)
  Lemma outer_above_le (A : R -> HProp) (t : R) (I : nat -> R * R) (cI : IsIntervalCover A I)
    : lebesgue_outer (A ⊓ half_line_gt t)
      ≤ esum (fun n => of_real (interval_length (cut_above t I) n)).
  Proof.
    apply (lebesgue_outer_le_esum _ (cut_above t I) (fun n => Rmax_le_compat_r _ _ t (fst cI n))).
    intros x [ax tx]. pose proof (snd cI x ax) as c. strip_truncations. destruct c as [n [l r]].
    exact (tr (n; (Rmax_lub_lt _ _ _ l tx, Rlt_le_trans _ _ _ r (Rmax_l _ _)))).
  Qed.

  Lemma outer_below_le (A : R -> HProp) (t eps : R) (pe : 0 < eps) (I : nat -> R * R)
    (cI : IsIntervalCover A I)
    : lebesgue_outer (A ⊓ complement (half_line_gt t))
      ≤ of_real eps + esum (fun n => of_real (interval_length (cut_below t I) n)).
  Proof.
    refine (transitivity (outer_le_join lebesgue_outer _ (open_interval (t - eps / 2) (t + eps / 2))
                            (sup (fun n => open_interval (fst (cut_below t I n))
                                                         (snd (cut_below t I n)))) _) _).
    - intros x [ax nt]. destruct (Rle_lt_dec t x) as [p | p].
      + destruct (Rle_lt_dec x t) as [q | q]; [| destruct (nt q)].
        destruct (Rle_antisym _ _ p q). pose proof (Rhalf_pos _ pe).
        refine (tr (inl (_, _))); linarith.
      + pose proof (snd cI x ax) as c. strip_truncations. destruct c as [n [l r]].
        exact (tr (inr (tr (n; (Rle_lt_trans _ _ _ (Rmin_l _ _) l, Rmin_glb_lt _ _ _ r p))))).
    - refine (ennreal_plus_le_compat _ _ _ _ _ _).
      + refine (transitivity (lebesgue_outer_interval _ _ _) (of_real_le _ _ _)).
        * pose proof (Rhalf_pos _ pe). linarith.
        * refine (Rle_rewrite_r _ (Rle_refl _)). refine (_ @ Rhalf_sum eps). ring_paths.
      + exact (transitivity (lebesgue_outer_mono _ _ (fun x w => w))
                 (lebesgue_outer_le_esum _ (cut_below t I) (fun n => Rmin_le_compat_r _ _ t (fst cI n))
                    (fun x w => w))).
  Qed.

  Lemma esum_lengths_le (I : nat -> R * R) (le : forall n, fst (I n) ≤ snd (I n)) (c : R)
    (bs : forall N, sum_f_R0 (interval_length I) N ≤ c)
    : esum (fun n => of_real (interval_length I n)) ≤ of_real c.
  Proof.
    apply esum_le. intros [| n]; [exact (zero_le _) |].
    rewrite (sum_range_of_real _ (fun k => sub_nonneg_of_le _ _ (le k))).
    exact (of_real_le _ _ (bs n)).
  Qed.

  Theorem caratheodory_half_line (t : R) : caratheodory lebesgue_outer (half_line_gt t).
  Proof.
    apply (caratheodory_of_ge lebesgue_outer). intro A.
    pose (a := lebesgue_outer A). assert (ea : lebesgue_outer A = a) by reflexivity.
    clearbody a. rewrite ea. destruct a as [[a ha] | []]; [| apply le_infty].
    pose proof (snd (lebesgue_outer_iff A a ha) ea) as om.
    apply ennreal_le_of_le_plus. intros eps pe.
    pose proof (snd om eps pe) as b. strip_truncations. destruct b as [I [cI bs]].
    refine (transitivity (ennreal_plus_le_compat _ _ _ _ (outer_above_le A t I cI)
                            (outer_below_le A t eps pe I cI)) _).
    rewrite ennreal_plus_comm, <- ennreal_plus_assoc, <- esum_plus.
    rewrite (path_forall _ _ (cut_lengths t I (fst cI))).
    refine (transitivity (ennreal_plus_le_compat _ _ _ _ (reflexivity _)
                            (esum_lengths_le I (fst cI) _ bs)) _).
    pose proof (Rlt_le_incl _ _ pe) as h2.
    rewrite <- (of_real_plus _ _ h2 (Rplus_le_0_compat _ _ ha h2)). apply of_real_le.
    refine (Rle_rewrite_r _ (Rle_refl _)). ring_paths.
  Qed.

  Definition half_line_le (t : R) : R -> HProp := fun x => Build_HProp (x ≤ t).

  Example half_line_le_at (t x : R) : half_line_le t x = Build_HProp (x ≤ t) := idpath.

  Corollary caratheodory_half_line_le (t : R) : caratheodory lebesgue_outer (half_line_le t).
  Proof.
    refine (caratheodory_complement_of lebesgue_outer _ _ (caratheodory_half_line t) (fun x => (_, _))).
    - intros p q. exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ q p)).
    - intro n. destruct (Rle_lt_dec x t) as [p | p]; [exact p | destruct (n p)].
  Qed.

End HalfLine.
