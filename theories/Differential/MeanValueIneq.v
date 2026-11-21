(** The mean value inequality in normed spaces. Along the segment from
    [x] to [y], a map [f : E -> F] whose derivatives are bounded by [M]
    satisfies [‖f y - f x‖ ≤ M ‖y - x‖] ([mean_value_ineq]): the segment
    [s ↦ f (x + s (y - x))] is a curve, differentiable by the chain rule
    ([fderiv_segment]), and MeanValueCurve bounds its increment. Balls are
    convex ([segment_ball]), so applied to [f - A] on a ball where the
    derivative of [f] stays within [k] of [A], this makes [f - A]
    [k]-Lipschitz there ([lipschitz_near]), the estimate the inverse
    function theorem's contraction needs.

    The results take [ExcludedMiddle] but no choice.

    Original; the statements are C.-L. Wang's, *Banach Calculus*, lecture
    notes, National Taiwan University (dated 2012-04-26), 2.2.3, p. 7, and
    J. Lebl's, *Basic Analysis II*, version 6.3, Proposition 8.4.2, p. 46
    (the [Rⁿ] case, on a convex open set), both read in the author's PDF on 2026-11-07 and in the
    text. Wang's 2.2.3 finds a point [c] of the segment with
    [‖f x - f y‖ ≤ ‖f' (c)‖ ‖x - y‖], for [f] on an open [U];
    [mean_value_ineq] is the weaker form with a bound [M] on every
    derivative along the segment, for [f] on all of [E]. Lebl's
    Proposition 8.4.2 is that form on a convex open set of [Rⁿ], which
    follows one segment at a time.

    Contents:
    1. Lines and segments
    2. The mean value inequality
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv FDerivChain MeanValueCurve.

Local Open Scope hierarchy_scope.

Section MeanValueIneq.

  (** * 1. Lines and segments *)

  Lemma isboundedlinear_line `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE}
      (v : E) : IsBoundedLinear (K := R) Rabs nE (fun s : R => scalar s v).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    - constructor.
      + intros s s'. exact (scalar_plus_l s s' v).
      + intros r s. exact (scalar_mult r s v).
    - refine (tr (nE v; (normed_nonneg (abs := Rabs) (nrm := nE) v, fun s => _))).
      rewrite (normed_scalar (abs := Rabs) (nrm := nE)), (Rmult_comm (nE v)).
      exact (Rle_refl _).
  Qed.

  Lemma fderiv_line `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE} (x v : E) (t : R)
    : HasFDerivAt Rabs nE (fun s => x + scalar s v) t (fun s => scalar s v).
  Proof.
    refine (isboundedlinear_line nE v, fsmall_of_vanishing Rabs nE _ _ _ (fun h => _)).
    unfold fremainder. rewrite (scalar_plus_l t h v), (sg_assoc (op := plus) x),
      (abgroup_comm (op := plus) (x + scalar t v)), (group_op_inv_cancel_r (op := plus)).
    exact (group_inv_r (op := plus) _).
  Qed.

  Lemma fderiv_segment `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} `{H3 : Plus F}
      `{H4 : Zero F} `{H5 : Neg F} `{H6 : Scalar R F} (nE : E -> R) (nF : F -> R)
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (x y : E) (t : R) (L : E -> F)
    (hf : HasFDerivAt nE nF f (x + scalar t (y - x)) L)
    : HasFDerivAt Rabs nF (fun s => f (x + scalar s (y - x))) t (fun s => L (scalar s (y - x))).
  Proof.
    exact (fderiv_compose Rabs nE nF (fun s => x + scalar s (y - x)) f t _ L
             (fderiv_line nE x (y - x) t) hf).
  Qed.

  (** A ball is convex: [w + t (u - w) - x₀ = (1 - t) (w - x₀) + t (u - x₀)]. *)
  Lemma segment_ball `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE}
      (x0 u w : E) (r t : R) (hu : nE (u - x0) < r) (hw : nE (w - x0) < r)
    (t0 : 0 ≤ t) (t1 : t ≤ 1)
    : nE (w + scalar t (u - w) - x0) < r.
  Proof.
    assert (e1 : u - w = (u - x0) - (w - x0)).
    { refine (_ @ (abgroup_minus_interchange (op := plus) u (- x0) w (- x0))^).
      rewrite (group_inv_r (op := plus) (- x0)). exact (monoid_unit_r (op := plus) _)^. }
    assert (e2 : w + scalar t (u - w) - x0 = (w - x0) + scalar t (u - w)).
    { rewrite <- (sg_assoc (op := plus) w), (abgroup_comm (op := plus) (scalar t (u - w))).
      exact (sg_assoc (op := plus) _ _ _). }
    rewrite e2, e1.
    set (a := w - x0) in *. set (b := u - x0) in *.
    assert (e3 : a + scalar t (b - a) = scalar (1 - t) a + scalar t b).
    { rewrite scalar_plus_r, scalar_neg_r, scalar_plus_l, scalar_one, scalar_neg_l.
      rewrite (abgroup_comm (op := plus) (scalar t b)). exact (sg_assoc (op := plus) _ _ _). }
    rewrite e3.
    pose proof (normed_triangle (abs := Rabs) (nrm := nE) (scalar (1 - t) a) (scalar t b)) as tri.
    rewrite !(normed_scalar (abs := Rabs) (nrm := nE)), (Rabs_pos_eq t t0),
      (Rabs_pos_eq (1 - t) ltac:(linarith)) in tri.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - t) (Rmax_l (nE a) (nE b))) as p1.
    pose proof (Rmult_le_compat_l _ _ _ t0 (Rmax_r (nE a) (nE b))) as p2.
    assert (m : Rmax (nE a) (nE b) < r) by (apply Rmax_lub_lt; assumption).
    assert (k : (1 - t) * Rmax (nE a) (nE b) + t * Rmax (nE a) (nE b) = Rmax (nE a) (nE b))
      by cring_paths.
    linarith.
  Qed.

  (** * 2. The mean value inequality *)

  Theorem mean_value_ineq `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} `{H3 : Plus F}
      `{H4 : Zero F} `{H5 : Neg F} `{H6 : Scalar R F} (nE : E -> R) (nF : F -> R)
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (L : E -> E -> F) (x y : E) (M : R)
    (hd : forall t, 0 ≤ t -> t ≤ 1
          -> HasFDerivAt nE nF f (x + scalar t (y - x)) (L (x + scalar t (y - x))))
    (hM : forall t v, 0 ≤ t -> t ≤ 1 -> nF (L (x + scalar t (y - x)) v) ≤ M * nE v)
    : nF (f y - f x) ≤ M * nE (y - x).
  Proof.
    assert (hb : forall t, 0 ≤ t -> t ≤ 1
               -> nF (L (x + scalar t (y - x)) (scalar 1 (y - x))) ≤ M * nE (y - x)).
    { intros t t0 t1. rewrite scalar_one. exact (hM t (y - x) t0 t1). }
    pose proof (mvi_curve nF (fun s => f (x + scalar s (y - x)))
                  (fun t s => L (x + scalar t (y - x)) (scalar s (y - x))) (M * nE (y - x))
                  hb
                  (fun t t0 t1 => (fderiv_segment nE nF) f x y t _ (hd t t0 t1)) 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl _)) as b.
    cbn beta in b. rewrite scalar_one, scalar_zero_l, (abgroup_op_inv_cancel (op := plus) x y),
      (monoid_unit_r (op := plus) x), Rmult_1_r in b.
    exact b.
  Qed.

  (** If the derivative of [f] stays within [k] of [A] on a ball, then [f - A]
      is [k]-Lipschitz there: its derivative [L z - A] is bounded by [k] along
      every segment of the ball ([segment_ball]). *)
  Corollary lipschitz_near `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} `{H3 : Plus F}
      `{H4 : Zero F} `{H5 : Neg F} `{H6 : Scalar R F} (nE : E -> R) (nF : F -> R)
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (L : E -> E -> F) (A : E -> F)
    `{!IsBoundedLinear (K := R) nE nF A} (x0 : E) (r k : R)
    (hd : forall z, nE (z - x0) < r -> HasFDerivAt nE nF f z (L z))
    (hk : forall z v, nE (z - x0) < r -> nF (L z v - A v) ≤ k * nE v)
    (u w : E) (hu : nE (u - x0) < r) (hw : nE (w - x0) < r)
    : nF ((f u - A u) - (f w - A w)) ≤ k * nE (u - w).
  Proof.
    pose proof (fun t t0 t1 => (segment_ball nE) x0 u w r t hu hw t0 t1) as seg.
    exact (mean_value_ineq nE nF (fun z => f z - A z) (fun z v => L z v - A v) w u k
             (fun t t0 t1 => fderiv_plus nE nF f (fun z => - A z) _ _ _ (hd _ (seg t t0 t1))
                (fderiv_bounded_linear nE nF (fun z => - A z) _))
             (fun t v t0 t1 => hk _ v (seg t t0 t1))).
  Qed.

End MeanValueIneq.

(** * 3. Examples *)

(** The line through [x] in direction [v], at [t]. *)
Example segment_line_at (x v t : R) : (fun s : R => x + scalar s v) t = x + t * v := idpath.

Example fderiv_line_R `{lem : ExcludedMiddle} `{ua : Univalence} (x v t : R)
  : HasFDerivAt Rabs Rabs (fun s : R => x + s * v) t (fun s => s * v)
  := fderiv_line Rabs x v t.

(** On [R], the identity is [1]-Lipschitz. *)
Example mean_value_ineq_id `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) : Rabs (y - x) ≤ 1 * Rabs (y - x)
  := mean_value_ineq Rabs Rabs (fun z : R => z) (fun _ v => v) x y 1
       (fun t _ _ => hasfderivat_id _)
       (fun t v _ _ => ltac:(rewrite Rmult_1_l; exact (Rle_refl _))).
