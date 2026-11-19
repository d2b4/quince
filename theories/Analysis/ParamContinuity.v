(** Uniform continuity on a rectangle and continuity under the
    integral sign, under [ExcludedMiddle]. A function [f t x] of two
    variables is jointly continuous at [(t0, x0)] when it is close to
    [f t0 x0] on a square around the point. If it is jointly continuous
    at every point of the segment [{t0} x [c, d]], the tube lemma gives
    one radius around [t0] on which [f t x] stays within [eps] of
    [f t0 x], for all [x] in [c, d]; a second use of the tube lemma, in
    [t], gives uniform continuity on [[a, b] x [c, d]]. Integrating the
    first bound over [c, d], the integral of [f t] is continuous in [t]
    at [t0].

    Original; Spivak, Calculus, the statements on integrals depending on
    a parameter, for the statement list.

    Contents:
    1. Joint continuity and closeness on a box
    2. Uniform closeness along a segment
    3. Uniform continuity on a rectangle
    4. Continuity under the integral sign

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity UniformContinuity
  IntermediateValue Integral IntegralLinear ParamCover.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Joint continuity and closeness on a box *)

Definition cont2_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R -> R) (t0 x0 : R) : Type
  := forall eps, 0 < eps -> merely {r : R & prod (0 < r)
       (forall t x, Rdist t t0 < r -> Rdist x x0 < r -> Rdist (f t x) (f t0 x0) < eps)}.

Example cont2_at_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (k t0 x0 : R) : cont2_at (fun _ _ => k) t0 x0.
Proof.
  intros eps he. apply tr. exists 1. refine (Rlt_0_1, fun _ _ _ _ => _).
  exact (Rlt_rewrite_l (Rdist_eq k)^ he).
Qed.

(** Any two points of the square of radius [rho] around [(t0, x0)]
    have values within [eps]. *)
Definition box_close `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R -> R) (eps t0 x0 rho : R) : Type
  := forall t x t' x', Rdist t t0 < rho -> Rdist x x0 < rho -> Rdist t' t0 < rho
     -> Rdist x' x0 < rho -> Rdist (f t x) (f t' x') < eps.

Example box_close_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (k eps t0 x0 rho : R) (he : 0 < eps)
  : box_close (fun _ _ => k) eps t0 x0 rho
  := fun _ _ _ _ _ _ _ _ => Rlt_rewrite_l (Rdist_eq k)^ he.

Lemma box_close_mono `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R -> R) (eps t0 : R)
  : forall x0 rho e, 0 < e -> e ≤ rho -> box_close f eps t0 x0 rho -> box_close f eps t0 x0 e.
Proof.
  intros x0 rho e _ h b t x t' x' h1 h2 h3 h4.
  exact (b t x t' x' (Rlt_le_trans _ _ _ h1 h) (Rlt_le_trans _ _ _ h2 h)
           (Rlt_le_trans _ _ _ h3 h) (Rlt_le_trans _ _ _ h4 h)).
Qed.

Section Param.

  (** * 2. Uniform closeness along a segment *)

  Lemma slice_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R -> R) (t0 c d : R) (cd : c ≤ d)
    (hc : forall x, c ≤ x -> x ≤ d -> cont2_at f t0 x) (eps : R) (he : 0 < eps)
    : merely {rho : R & prod (0 < rho) (forall x0, c ≤ x0 -> x0 ≤ d -> box_close f eps t0 x0 rho)}.
  Proof.
    refine (tube_cover (fun x0 rho => box_close f eps t0 x0 rho) (box_close_mono f eps t0) c d cd _).
    intros x1 h1 h2.
    refine (Trunc_functor (-1) _ (hc x1 h1 h2 (eps / 2) (Rhalf_pos _ he))). intros [r [pr hr]].
    pose proof (Rhalf_pos r pr) as pr2. pose proof (Rhalf_lt_self r pr) as rr.
    refine (r / 2; (pr2, (r / 2; (pr2, fun y hy t x t' x' k1 k2 k3 k4 => _)))).
    exact (Rdist_halves _ (f t0 x1) _ eps
             (hr t x (Rlt_trans _ _ _ k1 rr) (Rdist_halves x y x1 r k2 hy))
             (Rlt_rewrite_l (Rdist_sym _ _)
                (hr t' x' (Rlt_trans _ _ _ k3 rr) (Rdist_halves x' y x1 r k4 hy)))).
  Qed.

  (** * 3. Uniform continuity on a rectangle *)

  Definition uniform_continuity_rect `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R -> R) (a b c d : R) : Type
    := forall eps, 0 < eps -> merely {rho : R & prod (0 < rho)
         (forall t x t' x', a ≤ t -> t ≤ b -> c ≤ x -> x ≤ d -> a ≤ t' -> t' ≤ b -> c ≤ x'
          -> x' ≤ d -> Rdist t t' < rho -> Rdist x x' < rho -> Rdist (f t x) (f t' x') < eps)}.

  Example uniform_continuity_rect_const `{lem : ExcludedMiddle} `{ua : Univalence} (k a b c d : R)
    : uniform_continuity_rect (fun _ _ => k) a b c d.
  Proof.
    intros eps he. apply tr. exists 1.
    exact (Rlt_0_1, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Rlt_rewrite_l (Rdist_eq k)^ he).
  Qed.

  Theorem Heine_rect `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R -> R) (a b c d : R) (ab : a ≤ b) (cd : c ≤ d)
    (hc : forall t x, a ≤ t -> t ≤ b -> c ≤ x -> x ≤ d -> cont2_at f t x)
    : uniform_continuity_rect f a b c d.
  Proof.
    intros eps he.
    set (G := fun t1 rho => forall x0, c ≤ x0 -> x0 ≤ d -> box_close f eps t1 x0 rho).
    assert (Gmono : forall t1 rho e, 0 < e -> e ≤ rho -> G t1 rho -> G t1 e).
    { intros t1 rho e pe le g x0 h1 h2. exact (box_close_mono f eps t1 x0 rho e pe le (g x0 h1 h2)). }
    assert (local : forall t0, a ≤ t0 -> t0 ≤ b
              -> merely {r : R & prod (0 < r) {e : R & prod (0 < e) (forall y, Rdist y t0 < r -> G y e)}}).
    { intros t0 h1 h2.
      refine (Trunc_functor (-1) _ (slice_uniform f t0 c d cd (fun x k1 k2 => hc t0 x h1 h2 k1 k2)
                                      eps he)).
      intros [rho [prho hrho]].
      pose proof (Rhalf_pos _ prho) as p2. pose proof (Rhalf_lt_self _ prho) as rr.
      refine (rho / 2; (p2, (rho / 2; (p2, fun t1 ht1 x0 k1 k2 t x t' x' q1 q2 q3 q4 => _)))).
      exact (hrho x0 k1 k2 t x t' x' (Rdist_halves t t1 t0 rho q1 ht1) (Rlt_trans _ _ _ q2 rr)
               (Rdist_halves t' t1 t0 rho q3 ht1) (Rlt_trans _ _ _ q4 rr)). }
    refine (Trunc_functor (-1) _ (tube_cover G Gmono a b ab local)). intros [rho [prho h]].
    exists rho. refine (prho, fun t x t' x' h1 h2 h3 h4 _ _ _ _ k1 k2 => _).
    exact (h t h1 h2 x h3 h4 t x t' x' (Rlt_rewrite_l (Rdist_eq t)^ prho)
             (Rlt_rewrite_l (Rdist_eq x)^ prho) (Rlt_rewrite_l (Rdist_sym t t') k1)
             (Rlt_rewrite_l (Rdist_sym x x') k2)).
  Qed.

  (** * 4. Continuity under the integral sign *)

  Lemma Riemann_integrable_minus `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (a b : R) (pf : Riemann_integrable f a b)
    (pg : Riemann_integrable g a b) : Riemann_integrable (fun y => f y - g y) a b.
  Proof.
    exact (squeeze_integrable _ a b _ (squeezed_plus _ _ a b _ _ (integrable_squeezed f a b pf)
                                         (squeezed_opp g a b _ (integrable_squeezed g a b pg)))).
  Qed.

  Lemma RiemannInt_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R -> R) (a b M : R) (pr : Riemann_integrable p a b)
    (hM : forall y, a ≤ y -> y ≤ b -> Rabs (p y) ≤ M)
    : Rabs (RiemannInt p a b pr) ≤ M * (b - a).
  Proof.
    destruct (RiemannInt_bounds p a b (- M) M pr
                (fun y h1 h2 => Rle_trans _ _ _ (Ropp_le_contravar _ _ (hM y h1 h2)) (Rabs_opp_le _))
                (fun y h1 h2 => Rle_trans _ _ _ (Rle_abs _) (hM y h1 h2))) as [l u].
    apply Rabs_le; [| exact u]. refine (Rle_rewrite_l _ l). cring_paths.
  Qed.

  Lemma Rlength_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (c d : R) (cd : c ≤ d) : 0 < d - c + 1.
  Proof. linarith. Qed.

  Lemma length_scaled_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    (c d eps : R) (cd : c ≤ d) (he : 0 < eps)
    : eps / (d - c + 1) * (d - c) < eps.
  Proof.
    pose proof (Rlength_pos c d cd) as pk.
    refine (Rlt_rewrite_r _ (Rmult_lt_compat_l _ _ _ (Rdiv_pos _ _ he pk)
                               (Rlt_plus_pos (d - c) 1 Rlt_0_1))).
    cfield_paths. exact (Rlt_neq _ pk).
  Qed.

  Theorem param_continuity `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R -> R) (c d t0 : R) (cd : c ≤ d)
    (hc : forall x, c ≤ x -> x ≤ d -> cont2_at f t0 x)
    (pr : forall t, Riemann_integrable (f t) c d)
    : continuity_pt (fun t => RiemannInt (f t) c d (pr t)) t0.
  Proof.
    apply continuity_pt_of_full. intros eps he.
    pose proof (Rdiv_pos _ _ he (Rlength_pos c d cd)) as pe.
    refine (Trunc_functor (-1) _ (slice_uniform f t0 c d cd hc _ pe)). intros [rho [prho h]].
    exists rho. refine (prho, fun t ht => _).
    change (Rabs (RiemannInt (f t) c d (pr t) - RiemannInt (f t0) c d (pr t0)) < eps).
    rewrite <- (RiemannInt_minus (f t) (f t0) c d (pr t) (pr t0)
                  (Riemann_integrable_minus _ _ c d (pr t) (pr t0))).
    refine (Rle_lt_trans _ _ _ (RiemannInt_abs_bound _ c d _ _ (fun y h1 h2 => Rlt_le_incl _ _
              (h y h1 h2 t y t0 y ht (Rlt_rewrite_l (Rdist_eq y)^ prho)
                 (Rlt_rewrite_l (Rdist_eq t0)^ prho) (Rlt_rewrite_l (Rdist_eq y)^ prho))))
              (length_scaled_lt c d eps cd he)).
  Qed.

End Param.
