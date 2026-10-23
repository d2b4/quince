(** The Heine-Borel theorem for the Euclidean metric. Section 9's
    vectors [fvec n] over the reals carry two metrics: Hilbert's
    Euclidean [inner_dist dot] and SupMetric's [sup_dist]. Each
    coordinate distance is at most the Euclidean distance, and the
    Euclidean distance at most the sum of the coordinate distances, so

      [sup_dist u v ≤ inner_dist dot u v ≤ n · sup_dist u v],

    and the two metrics have the same open sets ([open_sup_iff_inner]):
    a ball of either radius [r] holds the ball of the other of radius
    [r / (n + 1)]. A topology with fewer open sets keeps every compact
    subset compact ([compact_of_coarser]), so the two have the same
    compact and closed subsets, and CompactBox's Heine-Borel theorem
    holds for the Euclidean metric ([heine_borel_euclid]): a subset of
    [R]ⁿ is compact exactly when it is closed and bounded.

    Original over CompactBox, Hilbert and SupMetric; Lebl, Basic
    Analysis I, version 6.3, Theorem 7.4.14 (page 284) for the
    statement, there for the Euclidean metric.

    Contents:
    1. The two metrics compared
    2. The same open sets
    3. Compact and closed subsets
    4. Heine-Borel for the Euclidean metric
    5. Examples

    Layer: Topology.
    Dependencies: Space, Metric, InnerNorm, Hilbert, SupMetric,
    Compact, MetricCompact, CompactBox; LinearAlgebra DotProduct,
    EuclideanNorm, InnerProduct; Algebra FreeModule; Combinatorics ListSum,
    FiniteSumRing; Reals Axioms, Derived, Ring, Order, Inequalities; Numbers
    Linarith; Hierarchy Operations, Notations, Orders,
    OrderedRing, OrderedField, DecField, HPropLattice, Subsets; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.Fin
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField
 DecField HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Topology Require Import Space Metric InnerNorm Hilbert SupMetric Compact
  MetricCompact CompactBox.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. The two metrics compared *)

Section Compare.

  Context `{Funext} {n : nat}.

  Lemma sup_le_inner_dist (u v : fvec (R := R) n) : sup_dist u v ≤ inner_dist dot u v.
  Proof.
    apply sup_dist_le; [exact (inner_norm_nonneg dot _) |].
    intro i. exact (coord_le_norm (u - v) i).
  Qed.

  Lemma inner_dist_le_sup (u v : fvec (R := R) n)
    : inner_dist dot u v ≤ of_nat n * sup_dist u v.
  Proof.
    refine (Rle_trans _ _ _ (norm_le_sum_coord (u - v)) _).
    refine (Rle_rewrite_r (sum_fin_const (sup_dist u v) n) _).
    apply sum_fin_le. intro i. exact (coord_le_sup_dist u v i).
  Qed.

  Lemma inner_ball_in_sup_ball (x : fvec (R := R) n) (r : R)
    : subset (ball (inner_dist dot) x r) (ball sup_dist x r).
  Proof. intros y h. exact (Rle_lt_trans _ _ _ (sup_le_inner_dist x y) h). Qed.

  Lemma sup_ball_in_inner_ball (x : fvec (R := R) n) (r : R)
    : subset (ball sup_dist x (r / (of_nat n + 1))) (ball (inner_dist dot) x r).
  Proof.
    intros y h. cbn in h |- *.
    pose proof (of_nat_nonneg (A := R) n) as hn.
    pose proof (inner_dist_le_sup x y) as he.
    pose proof (sup_dist_nonneg x y) as h0.
    set (s := r / (of_nat n + 1)) in *.
    assert (hs : (of_nat n + 1) * s = r).
    { apply (decfield_div_cancel _). intro p.
      assert (q : 0 < of_nat n + (1 : R)) by linarith.
      rewrite p in q. exact (Rlt_irrefl _ q). }
    assert (hs2 : of_nat n * s + s = r) by (rewrite <- hs; ring_paths).
    pose proof (Rmult_le_compat_l _ _ _ hn (Rlt_le_incl _ _ h)).
    rewrite <- hs2. linarith.
  Qed.

  (** * 2. The same open sets *)

  Theorem open_sup_iff_inner (U : fvec (R := R) n -> HProp)
    : @is_open _ (open_metric sup_dist) U <-> @is_open _ (open_metric (inner_dist dot)) U.
  Proof.
    split; intro oU.
    - apply (snd (open_metric_iff (inner_dist dot) U)). intros x u.
      refine (Trunc_functor (-1) _ (fst (open_metric_iff sup_dist U) oU x u)).
      intros [e [pe se]]. exact (e; (pe, subset_trans _ _ _ (inner_ball_in_sup_ball x e) se)).
    - apply (snd (open_metric_iff sup_dist U)). intros x u.
      refine (Trunc_functor (-1) _ (fst (open_metric_iff (inner_dist dot) U) oU x u)).
      intros [e [pe se]].
      refine (e / (of_nat n + 1); (_, subset_trans _ _ _ (sup_ball_in_inner_ball x e) se)).
      refine (Rdiv_pos _ _ pe _). pose proof (of_nat_nonneg (A := R) n). linarith.
  Qed.

End Compare.

(** * 3. Compact and closed subsets *)

Lemma compact_of_coarser {X : Type} (O1 O2 : Open X)
  (h : forall U, @is_open X O2 U -> @is_open X O1 U) (K : X -> HProp)
  (cK : @IsCompact X O1 K)
  : @IsCompact X O2 K.
Proof. intros I U oU c. exact (cK I U (fun i => h _ (oU i)) c). Qed.

(** * 4. Heine-Borel for the Euclidean metric *)

Theorem heine_borel_euclid `{Funext} `{ExcludedMiddle} (n : nat) (K : fvec (R := R) n -> HProp)
  : @IsCompact _ (open_metric (inner_dist dot)) K
    <-> @closed _ _ (open_metric (inner_dist dot)) K
        * merely {M : R & subset K (ball (inner_dist dot) (fun _ => 0) M)}.
Proof.
  split.
  - intro cK. exact (compact_closed (inner_dist dot) K cK,
                     compact_bounded (inner_dist dot) K cK _).
  - intros [cl bd]. apply (compact_of_coarser (open_metric sup_dist)).
    + intro U. exact (snd (open_sup_iff_inner U)).
    + apply (snd (heine_borel n K)). split.
      * exact (snd (open_sup_iff_inner _) cl).
      * refine (Trunc_functor (-1) _ bd). intros [M sM].
        exact (M; subset_trans _ _ _ sM (inner_ball_in_sup_ball _ M)).
Qed.

(** * 5. Examples *)

Example open_sup_ball `{Funext} (n : nat) (x : fvec (R := R) n) (r : R)
  : @is_open _ (open_metric (inner_dist dot)) (ball sup_dist x r)
  := fst (open_sup_iff_inner _) (open_ball sup_dist x r).
