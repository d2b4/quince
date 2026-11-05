(** The closed ball [|y - c|² ≤ r²] of [Rⁿ] is compact for
    Analysis/OpenVec's open sets ([vec_closed_ball_compact]). Its
    complement is open ([isopenvec_closed_ball_compl]): it is the
    preimage of the half-line [r² < s] under [y ↦ |y - c|²], which is
    smooth (Differential/SmoothBump), so continuous. The ball lies in
    the box [c ± (1 + r²)], since [a ≤ 1 + a²]; a closed part of a
    compact box is compact (Topology/CompactBox), for the sup metric,
    whose open sets are OpenVec's (Topology/EuclideanCompact). Example:
    membership in the ball unfolds to its inequality.

    Original, for Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4),
    whose [εDⁿ] is this ball read through a chart.

    Contents:
    1. The ball
    2. Its complement is open
    3. It is compact

    Layer: Differential.
    Dependencies: CkOn, CkOnCompose, SmoothOn, SmoothBump, Chart;
    Topology Space, Metric, RealMetric, SupMetric, Compact, CompactBox,
    EuclideanCompact; Analysis OpenVec, OpenSubsets, VectorBounds;
    LinearAlgebra DotProduct; Algebra FreeModule; Combinatorics
    FiniteTypes; Reals Axioms, Derived,
    Ring, Order, Inequalities, Dist; Numbers Linarith; Hierarchy
    FinSets, Operations, Notations, Orders; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets VectorBounds.
From Quince.Topology Require Import Space Metric RealMetric SupMetric Compact CompactBox
  EuclideanCompact.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn SmoothBump Chart.

Local Open Scope hierarchy_scope.

(** * 1. The ball *)

Definition vec_closed_ball {n : nat} (c : fvec (R := R) n) (r : R) : fvec (R := R) n -> HProp
  := fun y => Build_HProp (dot (y - c) (y - c) ≤ r * r).

Example vec_closed_ball_at {n : nat} (c y : fvec (R := R) n) (r : R)
  : vec_closed_ball c r y = Build_HProp (dot (y - c) (y - c) ≤ r * r)
  := idpath.

Section ClosedBall.

  Context `{ExcludedMiddle} `{Funext}.

  (** * 2. Its complement is open *)

  Lemma open_half_line (a : R) : @is_open R open_R (fun s => Build_HProp (a < s)).
  Proof.
    apply (snd (open_metric_iff Rdist _)). intros s hs.
    refine (tr (s - a; (_, _))); [change (a < s) in hs; linarith|].
    intros t ht. destruct (Rdist_lt_bounds _ _ _ ht) as [h1 h2]. change (a < t). linarith.
  Qed.

  Theorem isopenvec_closed_ball_compl {n : nat} (c : fvec (R := R) n) (r : R)
    : IsOpenVec (fun y => Build_HProp (~ vec_closed_ball c r y)).
  Proof.
    intros y hy.
    assert (lt : r * r < dot (y - c) (y - c)).
    { destruct (Rle_lt_dec (dot (y - c) (y - c)) (r * r)) as [h | h];
        [destruct (hy h) | exact h]. }
    pose proof (isopenvec_preimage (fun _ => Build_HProp Unit)
                  (fun t : fvec (R := R) 1 => Build_HProp (r * r < t fin_last))
                  (fun z (_ : Fin 1) => dot (z - c) (z - c)) isopenvec_full
                  (isopenvec_cylinder fin_last _ (open_half_line (r * r)))
                  (fun x _ => isckon_continuous _ isopenvec_full 0 _
                                (issmoothon_isckon _ _ (issmoothon_dot_sub c) 1) x tt)
                  y (tt, lt)) as h.
    strip_truncations. destruct h as [e [pe he]]. refine (tr (e; (pe, _))).
    intros k hk hb. exact (Rlt_not_le _ _ (snd (he k hk)) hb).
  Qed.

  (** * 3. It is compact *)

  Lemma abs_le_one_plus_sq (a : R) : (a ≤ 1 + a * a) * (- (1 + a * a) ≤ a).
  Proof.
    pose proof (Rle_0_sqr (a - 1)) as h1. pose proof (Rle_0_sqr (a + 1)) as h2.
    assert (e1 : (a - 1) * (a - 1) = a * a - 2 * a + 1) by ring_paths.
    assert (e2 : (a + 1) * (a + 1) = a * a + 2 * a + 1) by ring_paths.
    rewrite e1 in h1. rewrite e2 in h2. split; linarith.
  Qed.

  (** The ball lies in the box [c ± (1 + r²)]. *)
  Lemma vec_closed_ball_box {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n)
    (hx : vec_closed_ball c r x)
    : vec_box (fun i => c i - (1 + r * r)) (fun i => c i + (1 + r * r)) x.
  Proof.
    intro i. pose proof (coord_sq_le (x - c) i) as hi.
    change (dot (x - c) (x - c) ≤ r * r) in hx. change ((x - c) i) with (x i - c i) in hi.
    destruct (abs_le_one_plus_sq (x i - c i)) as [h1 h2]. split; linarith.
  Qed.

  Theorem vec_closed_ball_compact {n : nat} (c : fvec (R := R) n) (r : R)
    : @IsCompact _ (open_fvec n) (vec_closed_ball c r).
  Proof.
    apply (compact_of_coarser (open_metric sup_dist) (open_fvec n)).
    { intros U oU. exact (snd (open_sup_iff_inner U) (fst (isopenvec_iff_open U) oU)). }
    refine (compact_ext _ _ (compact_meet_closed _ (vec_closed_ball c r) (compact_box n _ _) _)
              (fun x k => snd k) (fun x k => (vec_closed_ball_box c r x k, k))).
    exact (snd (open_sup_iff_inner _)
             (fst (isopenvec_iff_open _) (isopenvec_closed_ball_compl c r))).
  Qed.

End ClosedBall.
