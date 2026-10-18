(** The derivative of a uniform limit, under [ExcludedMiddle]. If each
    [f_n] has derivative [f_n'] on [[lo, hi]], the [f_n] tend to [f]
    pointwise there and the [f_n'] tend to [g] uniformly, then [f] has
    derivative [g x] at every interior [x]. By the mean value theorem a
    function whose derivative is bounded by [c] moves by at most
    [c |v - u|]; applied to [f_m - f_N], the difference quotients of
    the [f_m] stay uniformly close to those of [f_N], hence so do those
    of [f].

    Original; Rocq Stdlib's PSeries_reg.v ([derivable_pt_lim_CVU]) gave
    the statement list only; no continuity of the [f_n'] is assumed.

    Contents:
    1. A bounded derivative bounds the increments
    2. Difference quotients
    3. The theorem

    Layer: Analysis.
    Dependencies: UniformConvergence; Reals Axioms, Ring, Order,
    Inequalities, MinMax, Abs, AbsTriangle, Dist; Analysis Sequences,
    LimitAlgebra, LimitOrder, FunctionLimits, Continuity, Derivatives,
    ExtremeValue, Rolle, MeanValue, IntermediateValue; Hierarchy Operations, Notations;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder FunctionLimits Continuity
  Derivatives ExtremeValue Rolle MeanValue IntermediateValue UniformConvergence.
Local Open Scope hierarchy_scope.

Section UniformDerivative.

  Context `{ExcludedMiddle}.

  (** * 1. A bounded derivative bounds the increments *)

  Lemma Rplus_le_lt (x y z w : R) : x ≤ y -> z < w -> x + z < y + w.
  Proof.
    intros h1 h2. refine (Rlt_rewrite_l (Rplus_comm _ _) (Rlt_rewrite_r (Rplus_comm _ _) _)).
    exact (Rplus_lt_le_compat _ _ _ _ h2 h1).
  Qed.

  Lemma increment_bound_lt (p p' : R -> R) (u v c : R) (uv : u < v)
    (hd : forall y, u ≤ y -> y ≤ v -> derivable_pt_lim p y (p' y))
    (hb : forall y, u ≤ y -> y ≤ v -> Rabs (p' y) ≤ c)
    : Rabs (p v - p u) ≤ c * (v - u).
  Proof.
    pose proof (Rlt_minus_pos _ _ uv) as pvu.
    refine (Trunc_rec _ (MVT p u v uv (fun y h1 h2 => derivable_continuous_pt _ y _ (hd y h1 h2))
                          (fun y h1 h2 => (p' y; hd y (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2))))).
    intros [z [[uz zv] hz]].
    pose proof (uniqueness_limite _ _ _ _ hz (hd z (Rlt_le_incl _ _ uz) (Rlt_le_incl _ _ zv))) as e.
    assert (e' : p v - p u = p' z * (v - u)).
    { rewrite <- e. field_paths. exact (Rlt_Req_neq' _ pvu). }
    rewrite e', Rabs_mult, (Rabs_pos_eq (v - u) (Rlt_le_incl _ _ pvu)).
    exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pvu)
             (hb z (Rlt_le_incl _ _ uz) (Rlt_le_incl _ _ zv))).
  Qed.

  Lemma increment_bound (p p' : R -> R) (lo hi u v c : R)
    (hd : forall y, lo ≤ y -> y ≤ hi -> derivable_pt_lim p y (p' y))
    (hb : forall y, lo ≤ y -> y ≤ hi -> Rabs (p' y) ≤ c)
    (lu : lo ≤ u) (uh : u ≤ hi) (lv : lo ≤ v) (vh : v ≤ hi)
    : Rabs (p v - p u) ≤ c * Rabs (v - u).
  Proof.
    destruct (Rlt_trichotomy u v) as [[uv | e] | vu].
    - rewrite (Rabs_pos_eq (v - u) (Rlt_le_incl _ _ (Rlt_minus_pos _ _ uv))).
      refine (increment_bound_lt p p' u v c uv (fun y h1 h2 => hd y _ _)
                (fun y h1 h2 => hb y _ _)); solve [exact (Rle_trans _ _ _ lu h1)
                                                 | exact (Rle_trans _ _ _ h2 vh)].
    - destruct e. rewrite (Rplus_opp_r (p u)), (Rplus_opp_r u), Rabs_R0.
      right. ring_paths.
    - rewrite Rabs_minus_sym, (Rabs_minus_sym v u).
      rewrite (Rabs_pos_eq (u - v) (Rlt_le_incl _ _ (Rlt_minus_pos _ _ vu))).
      refine (increment_bound_lt p p' v u c vu (fun y h1 h2 => hd y _ _)
                (fun y h1 h2 => hb y _ _)); solve [exact (Rle_trans _ _ _ lv h1)
                                                 | exact (Rle_trans _ _ _ h2 uh)].
  Qed.

  (** * 2. Difference quotients *)

  Definition quotient (f : R -> R) (x h : R) : R := (f (x + h) - f x) / h.

  Lemma quotient_dist_le (f1 f2 : R -> R) (x h c : R) (hh : h <> 0)
    (b : Rabs ((f1 (x + h) - f2 (x + h)) - (f1 x - f2 x)) ≤ c * Rabs h)
    : Rdist (quotient f1 x h) (quotient f2 x h) ≤ c.
  Proof.
    pose proof (Rabs_pos_lt _ hh) as ph.
    apply (Rmult_le_reg_r _ _ _ ph). unfold Rdist.
    rewrite <- Rabs_mult.
    refine (Rle_rewrite_l (ap Rabs _) b).
    unfold quotient. field_paths. intro q. exact (Empty_False (hh (Req_paths _ _ q))).
  Qed.

  (** * 3. The theorem *)

  Context (fn fn' : nat -> R -> R) (f g : R -> R) (lo hi : R)
    (hd : forall n y, lo ≤ y -> y ≤ hi -> derivable_pt_lim (fn n) y (fn' n y))
    (hp : forall y, lo ≤ y -> y ≤ hi -> Un_cv (fun n => fn n y) (f y))
    (hu : cvu fn' g lo hi).

  Theorem derivable_pt_lim_cvu (x : R) (lx : lo < x) (xh : x < hi)
    : derivable_pt_lim f x (g x).
  Proof.
    intros eps he.
    pose proof (Rhalf_pos _ he) as he2. pose proof (Rhalf_pos _ he2) as he4.
    pose proof (Rhalf_pos _ he4) as he8.
    refine (Trunc_rec _ (hu _ he8)). intros [N hN].
    refine (Trunc_functor (-1) _ (hd N x (Rlt_le_incl _ _ lx) (Rlt_le_incl _ _ xh) _ he2)).
    intros [d [pd hdN]].
    exists (Rmin d (Rmin (x - lo) (hi - x))).
    refine (Rmin_pos _ _ pd (Rmin_pos _ _ (Rlt_minus_pos _ _ lx) (Rlt_minus_pos _ _ xh)), _).
    intros h hh hdist.
    assert (hin : prod (lo < x + h) (x + h < hi)).
    { apply (dist_interior lo hi x).
      exact (Rlt_rewrite_l (Rdist_shift x h)^ (Rlt_le_trans _ _ _ hdist (Rmin_r _ _))). }
    destruct hin as [l1 l2].
    (* the quotients of the [fn m], [m ≥ N], are within [eps / 4] of those of [fn N] *)
    assert (close : forall m, (N <= m)%nat -> Rdist (quotient (fn m) x h) (quotient (fn N) x h)
                                         ≤ eps / 2 / 2).
    { intros m hm. apply (quotient_dist_le _ _ _ _ _ hh).
      refine (Rle_rewrite_l (ap Rabs _) (Rle_rewrite_r (ap (fun w => eps / 2 / 2 * Rabs w) _)
               (increment_bound (fun y => fn m y - fn N y) (fun y => fn' m y - fn' N y)
                  lo hi x (x + h) (eps / 2 / 2)
                  (fun y h1 h2 => derivable_pt_lim_minus _ _ y _ _ (hd m y h1 h2) (hd N y h1 h2))
                  (fun y h1 h2 => _) (Rlt_le_incl _ _ lx) (Rlt_le_incl _ _ xh)
                  (Rlt_le_incl _ _ l1) (Rlt_le_incl _ _ l2)))).
      - ring_paths.
      - ring_paths.
      - refine (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (Rdist_tri _ _ (g y)) _)).
        refine (Rlt_rewrite_r (Rhalf_sum (eps / 2 / 2)) (Rplus_lt_compat _ _ _ _ _ _)).
        + exact (hN m y hm h1 h2).
        + rewrite Rdist_sym. exact (hN N y (leq_refl N) h1 h2). }
    pose proof (CV_scal (/ h) _ _ (CV_minus _ _ _ _
                  (hp (x + h) (Rlt_le_incl _ _ l1) (Rlt_le_incl _ _ l2))
                  (hp x (Rlt_le_incl _ _ lx) (Rlt_le_incl _ _ xh)))) as q1.
    pose proof (cv_cvabs _ _ (CV_minus _ _ _ _ q1 (Un_cv_const (quotient (fn N) x h)))) as q2.
    assert (q3 : Rabs (/ h * (f (x + h) - f x) - quotient (fn N) x h) ≤ eps / 2 / 2).
    { refine (Un_cv_le_const _ _ _ (Un_cv_shift _ _ N q2) (fun m => _)). cbn beta.
      refine (Rle_rewrite_l (ap Rabs _) (close (m + N)%nat (leq_add_l N m))).
      unfold quotient. ring_paths. }
    assert (lim : Rdist (quotient f x h) (quotient (fn N) x h) ≤ eps / 2 / 2).
    { refine (Rle_rewrite_l (ap Rabs _) q3). unfold quotient. ring_paths. }
    refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (quotient (fn N) x h)) _).
    refine (Rlt_rewrite_r (Rquarter_sum eps) (Rplus_le_lt _ _ _ _ lim _)).
    refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (fn' N x)) (Rplus_lt_compat _ _ _ _ _ _)).
    - exact (hdN h hh (Rlt_le_trans _ _ _ hdist (Rmin_l _ _))).
    - refine (Rlt_trans _ _ _ (hN N x (leq_refl N) (Rlt_le_incl _ _ lx) (Rlt_le_incl _ _ xh))
                (Rhalf_lt_self _ he4)).
  Qed.

End UniformDerivative.

Example quotient_unfold (f : R -> R) (x h : R) : quotient f x h = (f (x + h) - f x) / h
  := idpath.
