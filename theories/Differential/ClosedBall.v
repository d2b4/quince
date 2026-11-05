(** The closed ball [|y - c|² ≤ r²] of [Rⁿ] is compact for
    Analysis/OpenVec's open sets ([vec_closed_ball_compact]). Its
    complement is open ([isopenvec_closed_ball_compl]): it is the
    preimage of the half-line [r² < s] under [y ↦ |y - c|²], which is
    smooth (Differential/SmoothBump), so continuous. The ball lies in
    the box [c ± (1 + r²)], since [a ≤ 1 + a²]; a closed part of a
    compact box is compact (Topology/CompactBox), for the sup metric,
    whose open sets are OpenVec's (Topology/EuclideanCompact). The open
    ball [|y - c|² < r²] is open ([isopenvec_open_ball]), star-shaped
    about [c] ([isstarshaped_open_ball]), and an open set holds one
    around each of its points ([open_ball_inside]). Examples:
    membership in either ball unfolds to its inequality.

    Original, for Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4),
    whose [εDⁿ] is this ball read through a chart.

    Contents:
    1. The ball
    2. Its complement is open
    3. It is compact
    4. The open ball

    Layer: Differential.
    Dependencies: CkOn, CkOnCompose, SmoothOn, SmoothBump, Chart;
    Topology Space, Metric, RealMetric, SupMetric, Compact, CompactBox,
    EuclideanCompact; Analysis Sequences, OpenVec, OpenSubsets,
    VectorBounds, RadialIntegral; LinearAlgebra DotProduct,
    EuclideanNorm; Algebra Module, FreeModule; Combinatorics
    FiniteTypes; Reals Axioms, Derived, Ring, Order, Inequalities, Dist,
    MinMax; Numbers Linarith; Hierarchy FinSets, Operations, Notations,
    Orders, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences OpenVec OpenSubsets VectorBounds RadialIntegral.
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

(** * 4. The open ball *)

Definition vec_open_ball {n : nat} (c : fvec (R := R) n) (r : R) : fvec (R := R) n -> HProp
  := fun y => Build_HProp (dot (y - c) (y - c) < r * r).

Example vec_open_ball_at {n : nat} (c y : fvec (R := R) n) (r : R)
  : vec_open_ball c r y = Build_HProp (dot (y - c) (y - c) < r * r)
  := idpath.

Section OpenBall.

  Context `{ExcludedMiddle} `{Funext}.

  Lemma open_half_line_lt (a : R) : @is_open R open_R (fun s => Build_HProp (s < a)).
  Proof.
    apply (snd (open_metric_iff Rdist _)). intros s hs.
    refine (tr (a - s; (_, _))); [change (s < a) in hs; linarith|].
    intros t ht. destruct (Rdist_lt_bounds _ _ _ ht) as [h1 h2]. change (t < a). linarith.
  Qed.

  (** The preimage of the half-line [s < r²] under [y ↦ |y - c|²]. *)
  Theorem isopenvec_open_ball {n : nat} (c : fvec (R := R) n) (r : R)
    : IsOpenVec (vec_open_ball c r).
  Proof.
    intros y hy.
    pose proof (isopenvec_preimage (fun _ => Build_HProp Unit)
                  (fun t : fvec (R := R) 1 => Build_HProp (t fin_last < r * r))
                  (fun z (_ : Fin 1) => dot (z - c) (z - c)) isopenvec_full
                  (isopenvec_cylinder fin_last _ (open_half_line_lt (r * r)))
                  (fun x _ => isckon_continuous _ isopenvec_full 0 _
                                (issmoothon_isckon _ _ (issmoothon_dot_sub c) 1) x tt)
                  y (tt, hy)) as h.
    strip_truncations. destruct h as [e [pe he]]. refine (tr (e; (pe, _))).
    intros k hk. exact (snd (he k hk)).
  Qed.

  Theorem isstarshaped_open_ball {n : nat} (c : fvec (R := R) n) (r : R) (pr : 0 < r)
    : IsStarShaped (vec_open_ball c r) c.
  Proof.
    split.
    - assert (e : c - c = 0)
        by (apply path_forall; intro i; change (c i - c i = 0); ring_paths).
      change (dot (c - c) (c - c) < r * r). rewrite e, dot_zero_l.
      exact (Rmult_lt_0_compat _ _ pr pr).
    - intros y hy t h0 h1.
      assert (e : radial_point c y t - c = scalar t (y - c)).
      { apply path_forall; intro i.
        change (c i + t * (y i - c i) - c i = t * (y i - c i)). ring_paths. }
      change (dot (radial_point c y t - c) (radial_point c y t - c) < r * r).
      change (dot (y - c) (y - c) < r * r) in hy.
      rewrite e, dot_scalar_l, dot_scalar_r.
      pose proof (dot_self_nonneg (y - c)) as pk.
      assert (tt : t * t ≤ 1) by (pose proof (Rmult_le_compat_l t t 1 h0 h1); linarith).
      pose proof (Rmult_le_compat_r _ (t * t) 1 pk tt) as a.
      refine (Rle_lt_trans _ _ _ (Rle_rewrite_l _ (Rle_rewrite_r _ a)) hy); ring_paths.
  Qed.

  Lemma closed_ball_sub_open_ball {n : nat} (c : fvec (R := R) n) (r s : R) (h : r * r < s * s)
    : subset (vec_closed_ball c r) (vec_open_ball c s).
  Proof. intros y hy. exact (Rle_lt_trans _ _ _ hy h). Qed.

  (** An open set holds an open ball around each of its points. *)
  Lemma open_ball_inside {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (c : fvec (R := R) n) (uc : U c)
    : merely {r : R & prod (0 < r) (subset (vec_open_ball c r) U)}.
  Proof.
    refine (Trunc_functor (-1) _ (oU c uc)). intros [s [ps hs]].
    pose proof (Rhalf_pos _ ps) as p2.
    pose proof (Rmin_pos _ _ Rlt_0_1 p2) as pr.
    exists (Rmin 1 (s / 2)). refine (pr, fun y hy => _).
    assert (e : c + (y - c) = y)
      by (apply path_forall; intro i; change (c i + (y i - c i) = y i); ring_paths).
    rewrite <- e. apply hs. change (dot (y - c) (y - c) < Rmin 1 (s / 2) * Rmin 1 (s / 2)) in hy.
    pose proof (Rmin_l 1 (s / 2)). pose proof (Rmin_r 1 (s / 2)). pose proof (Rhalf_lt_self _ ps).
    pose proof (Rmult_le_compat_l (Rmin 1 (s / 2)) (Rmin 1 (s / 2)) 1 (Rlt_le_incl _ _ pr)
                  ltac:(linarith)) as a.
    linarith.
  Qed.

End OpenBall.
