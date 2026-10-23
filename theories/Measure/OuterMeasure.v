(** Lebesgue outer measure on the reals. A cover of a subset [A] of the
    reals by intervals is a sequence of pairs [(c n, d n)] with
    [c n ≤ d n] whose open intervals cover [A]; [s] is an outer bound
    of [A] when some cover has all its partial sums of lengths at most
    [s]. The outer measure of [A] is [r] when [r] is the greatest lower
    bound of the outer bounds of [A], stated as a relation:
    [is_outer_measure A r]. A subset with no outer bound has outer
    measure [∞], and no [r]; this stands in for the [[0, ∞]]-valued
    outer measure, which would need the extended reals. The relation
    is functional, non-negative and monotone, and under
    [ExcludedMiddle] every subset with an outer bound has an outer
    measure, by the completeness axiom. A point has outer measure [0].

    Original; Folland, *Real Analysis*, section 1.5 (the outer measure
    built from intervals), and Royden, *Real Analysis*, chapter 2, for
    the statements.

    Contents:
    1. Interval covers and outer bounds
    2. The outer measure as a relation
    3. Existence, under excluded middle
    4. Points

    Layer: Measure.
    Dependencies: IntervalLength; Analysis Sequences; Reals Axioms, Derived,
    Ring, Inequalities, Sum, Completeness; Hierarchy Operations,
    Notations, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Sum Completeness.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import IntervalLength.

Local Open Scope hierarchy_scope.

(** * 1. Interval covers and outer bounds *)

Definition interval_length (I : nat -> R * R) (n : nat) : R := snd (I n) - fst (I n).

Example interval_length_at (I : nat -> R * R) (n : nat)
  : interval_length I n = snd (I n) - fst (I n) := idpath.

Definition IsIntervalCover (A : R -> HProp) (I : nat -> R * R) : Type
  := (forall n, fst (I n) ≤ snd (I n))
     * (forall x, A x -> merely {n : nat & open_interval (fst (I n)) (snd (I n)) x}).

Example isintervalcover_at (A : R -> HProp) (I : nat -> R * R)
  : IsIntervalCover A I
    = ((forall n, fst (I n) ≤ snd (I n))
       * (forall x, A x -> merely {n : nat & open_interval (fst (I n)) (snd (I n)) x}))%type
  := idpath.

Definition outer_bound (A : R -> HProp) (s : R) : HProp
  := Build_HProp (merely {I : nat -> R * R &
       (IsIntervalCover A I * forall N, sum_f_R0 (interval_length I) N ≤ s)%type}).

Example outer_bound_at (A : R -> HProp) (s : R)
  : outer_bound A s = Build_HProp (merely {I : nat -> R * R &
      (IsIntervalCover A I * forall N, sum_f_R0 (interval_length I) N ≤ s)%type})
  := idpath.

Lemma outer_bound_nonneg (A : R -> HProp) (s : R) (b : outer_bound A s) : 0 ≤ s.
Proof.
  strip_truncations. destruct b as [I [[le _] bs]].
  refine (Rle_trans _ _ _ (cond_pos_sum _ 0 _) (bs 0%nat)).
  intro n. exact (sub_nonneg_of_le _ _ (le n)).
Qed.

Lemma outer_bound_le (A : R -> HProp) (s s' : R) (p : s ≤ s') (b : outer_bound A s)
  : outer_bound A s'.
Proof.
  strip_truncations. destruct b as [I [cI bs]].
  exact (tr (I; (cI, fun N => Rle_trans _ _ _ (bs N) p))).
Qed.

Lemma outer_bound_subset (A B : R -> HProp) (p : subset A B) (s : R) (b : outer_bound B s)
  : outer_bound A s.
Proof.
  strip_truncations. destruct b as [I [[le cv] bs]].
  exact (tr (I; ((le, fun x a => cv x (p x a)), bs))).
Qed.

(** * 2. The outer measure as a relation *)

Definition is_outer_measure (A : R -> HProp) (r : R) : Type
  := (forall s, outer_bound A s -> r ≤ s) * (forall eps, 0 < eps -> outer_bound A (r + eps)).

Example is_outer_measure_at (A : R -> HProp) (r : R)
  : is_outer_measure A r
    = ((forall s, outer_bound A s -> r ≤ s) * (forall eps, 0 < eps -> outer_bound A (r + eps)))
  := idpath.

Lemma Rle_of_le_plus (r s : R) (h : forall eps, 0 < eps -> r ≤ s + eps) : r ≤ s.
Proof.
  assert (d : r - s ≤ 0).
  { apply Rle_0_epsilon. intros eps pe.
    refine (Rle_lt_trans _ (eps / 2) _ _ _).
    - refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (- s)
                (h (eps / 2) (Rhalf_pos eps pe))))); ring_paths.
    - refine (Rlt_rewrite_r (Rhalf_sum eps) (Rlt_plus_pos _ _ (Rhalf_pos eps pe))). }
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ s d))); ring_paths.
Qed.

Section Relation.

  Context (A : R -> HProp).

  Lemma outer_measure_nonneg (r : R) (m : is_outer_measure A r) : 0 ≤ r.
  Proof.
    apply Rle_of_le_plus. intros eps pe.
    exact (outer_bound_nonneg A _ (snd m eps pe)).
  Qed.

  Theorem outer_measure_unique (r r' : R) (m : is_outer_measure A r)
    (m' : is_outer_measure A r')
    : r = r'.
  Proof.
    apply Rle_antisym; apply Rle_of_le_plus; intros eps pe.
    - exact (fst m _ (snd m' eps pe)).
    - exact (fst m' _ (snd m eps pe)).
  Qed.

  Theorem outer_measure_mono (B : R -> HProp) (p : subset A B) (r s : R)
    (m : is_outer_measure A r) (n : is_outer_measure B s)
    : r ≤ s.
  Proof.
    apply Rle_of_le_plus. intros eps pe.
    exact (fst m _ (outer_bound_subset A B p _ (snd n eps pe))).
  Qed.

  (** * 3. Existence, under excluded middle *)

  Theorem outer_measure_exists `{ExcludedMiddle} (b : merely {s : R & outer_bound A s})
    : {r : R & is_outer_measure A r}.
  Proof.
    pose (E := fun x => outer_bound A (- x)).
    assert (inh : merely {x : R & E x}).
    { strip_truncations. destruct b as [s bs]. refine (tr (- s; _)).
      exact (transport (outer_bound A) (Ropp_involutive s)^ bs). }
    assert (ub : bound E).
    { refine (tr (0; fun x ex => _)).
      pose proof (Ropp_le_contravar _ _ (outer_bound_nonneg A _ ex)) as q.
      exact (Rle_rewrite_l (Ropp_involutive x) (Rle_rewrite_r Ropp_0 q)). }
    destruct (completeness E ub inh) as [m [mub mleast]].
    exists (- m). split.
    - intros s bs.
      pose proof (mub (- s) (transport (outer_bound A) (Ropp_involutive s)^ bs)) as q.
      exact (Rle_rewrite_r (Ropp_involutive s) (Ropp_le_contravar _ _ q)).
    - intros eps pe. destruct (LEM (outer_bound A (- m + eps)) _) as [y | n]; [exact y |].
      apply Empty_rec.
      refine (Rlt_not_le (m - eps) m _ (mleast (m - eps) _)).
      + refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_l m _ _ (Ropp_lt_contravar _ _ pe))));
          ring_paths.
      + intros x ex. destruct (Rle_lt_dec x (m - eps)) as [le | lt]; [exact le |].
        apply Empty_rec, n. refine (outer_bound_le A _ _ (Rlt_le_incl _ _ _) ex).
        refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Ropp_lt_contravar _ _ lt))); ring_paths.
  Qed.

End Relation.

(** * 4. Points *)

Definition point_cover (x e : R) (n : nat) : R * R
  := match n with O => (x - e, x + e) | S _ => (x, x) end.

Example point_cover_one (x e : R) : point_cover x e 1 = (x, x) := idpath.

Lemma sum_point_cover (x e : R) (N : nat)
  : sum_f_R0 (interval_length (point_cover x e)) N = e + e.
Proof.
  induction N as [| N IH].
  - change (0 + ((x + e) - (x - e)) = e + e). ring_paths.
  - refine (tech5 _ N @ ap (fun w => w + _) IH @ _).
    change (e + e + (x - x) = e + e). ring_paths.
Qed.

Theorem outer_measure_point (x : R) : is_outer_measure (fun y => Build_HProp (y = x)) 0.
Proof.
  split.
  - exact (outer_bound_nonneg _).
  - intros eps pe. pose (e := eps / 2). pose proof (Rhalf_pos eps pe) as pe2.
    assert (hi : x < x + e) by exact (Rlt_plus_pos x e pe2).
    assert (lo : x - e < x).
    { refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (- e) hi))); ring_paths. }
    refine (tr (point_cover x e; ((_, _), _))).
    + intros [| n]; cbn.
      * exact (Rlt_le_incl _ _ (Rlt_trans _ x _ lo hi)).
      * exact (Rle_refl x).
    + intros y q. refine (tr (0%nat; _)). cbn. destruct q^. exact (lo, hi).
    + intro N. right. refine (sum_point_cover x e N @ _ @ (Rplus_0_l eps)^).
      exact (Rhalf_sum eps).
Qed.
