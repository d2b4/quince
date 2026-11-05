(** The Heine-Borel theorem for the Euclidean metric. Section 9's
    vectors [fvec n] over the reals carry two metrics: Hilbert's
    Euclidean [inner_dist dot] and SupMetric's [sup_dist]. Each
    coordinate distance is at most the Euclidean distance, and the
    Euclidean distance at most the sum of the coordinate distances, so

      [sup_dist u v ≤ inner_dist dot u v ≤ n · sup_dist u v],

    and the two metrics have the same open sets ([open_sup_iff_inner]):
    a ball of either radius [r] holds the ball of the other of radius
    [r / (n + 1)]. They are also Analysis/OpenVec's open sets,
    given by squared balls [dot k k < r] ([isopenvec_iff_open]), and a
    cylinder over an open subset of [R] is open ([isopenvec_cylinder]). A
    topology with fewer open sets keeps every compact subset compact
    ([compact_of_coarser]), so the two have the same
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
    Dependencies: Space, Metric, RealMetric, InnerNorm, Hilbert, SupMetric, Compact,
    MetricCompact, CompactBox; Analysis OpenVec; LinearAlgebra
    DotProduct, EuclideanNorm, InnerProduct; Algebra FreeModule;
    Combinatorics ListSum, FiniteSumRing, FiniteTypes; Reals Axioms,
    Derived, Ring, Order, Inequalities, MinMax, Dist; Numbers Linarith; Hierarchy Operations, Notations,
    Orders, OrderedRing, OrderedField, DecField, HPropLattice, Subsets,
    FinSets; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  OrderedRing OrderedField DecField HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import OpenVec.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Topology Require Import Space Metric RealMetric InnerNorm Hilbert SupMetric
  Compact MetricCompact CompactBox.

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

  Lemma lt_of_mult_self_lt (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b.
  Proof.
    destruct (Rle_lt_dec b a) as [k | k]; [| exact k].
    pose proof (Rmult_le_compat_l _ _ _ hb k) as k1.
    pose proof (Rmult_le_compat_r _ _ _ ha k) as k2. linarith.
  Qed.

  (** Analysis/OpenVec's open sets, around each point a ball
      [dot k k < r], are the Euclidean metric's: a ball of radius [e]
      holds the squared ball of radius [e * e], and a squared ball of
      radius [r] holds the ball of radius [min 1 r]. *)
  Theorem isopenvec_iff_open (U : fvec (R := R) n -> HProp)
    : IsOpenVec U <-> @is_open _ (open_metric (inner_dist dot)) U.
  Proof.
    split; intro oU.
    - apply (snd (open_metric_iff (inner_dist dot) U)). intros x u.
      refine (Trunc_functor (-1) _ (oU x u)). intros [r [pr h]].
      exists (Rmin 1 r). refine (Rmin_pos _ _ Rlt_0_1 pr, _).
      intros y b. cbn in b.
      assert (e : x + (y - x) = y).
      { apply path_forall; intro i. change (x i + (y i - x i) = y i). ring_paths. }
      refine (transport (fun z => U z) e (h (y - x) _)).
      assert (eN : inner_norm dot (y - x) = inner_dist dot x y).
      { unfold inner_dist. rewrite <- (minus_sym dot y x). exact (inner_norm_neg dot (x - y)). }
      pose proof (inner_norm_square dot (y - x)) as sq.
      pose proof (inner_norm_nonneg dot (y - x)) as N0.
      rewrite eN in sq, N0. rewrite <- sq.
      set (N := inner_dist dot x y) in *.
      pose proof (Rlt_le_trans _ _ _ b (Rmin_l _ _)) as b1.
      pose proof (Rlt_le_trans _ _ _ b (Rmin_r _ _)) as b2.
      pose proof (Rmult_le_compat_l _ _ _ N0 (Rlt_le_incl _ _ b1)) as b3.
      rewrite Rmult_1_r in b3. exact (Rle_lt_trans _ _ _ b3 b2).
    - intros x u.
      refine (Trunc_functor (-1) _ (fst (open_metric_iff (inner_dist dot) U) oU x u)).
      intros [e [pe se]]. exists (e * e). refine (Rmult_lt_0_compat _ _ pe pe, _).
      intros k hk. apply se. cbn.
      assert (ek : x - (x + k) = - k).
      { apply path_forall; intro i. change (x i - (x i + k i) = - k i). ring_paths. }
      unfold inner_dist. rewrite ek, (inner_norm_neg dot k).
      refine (lt_of_mult_self_lt _ _ (inner_norm_nonneg dot k) (Rlt_le_incl _ _ pe) _).
      rewrite (inner_norm_square dot k). exact hk.
  Qed.

  (** A cylinder [{z | O (z i)}] over an open subset [O] of [R] is
      open. *)
  Lemma isopenvec_cylinder (i : Fin n) (O : R -> HProp) (oO : @is_open R open_R O)
    : IsOpenVec (fun z : fvec (R := R) n => O (z i)).
  Proof.
    apply (snd (isopenvec_iff_open _)). apply (fst (open_sup_iff_inner _)).
    apply (snd (open_metric_iff sup_dist _)). intros y oy.
    refine (Trunc_functor (-1) _ (fst (open_metric_iff Rdist O) oO (y i) oy)).
    intros [e [pe se]]. refine (e; (pe, _)). intros z hz. apply se.
    exact (Rle_lt_trans _ _ _ (coord_le_sup_dist y z i) hz).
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
