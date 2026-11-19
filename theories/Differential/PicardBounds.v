(** Teschl's estimates for the Picard map of Differential/PicardMap, and its fixed points.

    On the closed ball [‖x t - x₀‖ ≤ δ] ([InBall]), where [|f| ≤ M] and [f] is [L]-Lipschitz
    in its second argument, the Picard map [K] moves a point by at most [n M (t - a)] from
    [x₀] ([picard_bound]) and two points apart by at most [n L (t - a) ‖x - y‖]
    ([picard_lipschitz]), with [‖x - y‖] the sup norm of Functional/ContinuousMaps. The factor
    [n] comes from bounding the Euclidean norm by the sum of the coordinates, since section 5's
    integral is taken coordinatewise. So [K] maps the ball into itself when
    [n M (b - a) ≤ δ] ([picard_maps_ball]) and is [n L (b - a)]-Lipschitz on it in the sup norm
    ([picard_sup_lipschitz]).

    A fixed point [x] of [K] gives a solution of the initial value problem
    [X' = f (t, X)], [X a = x₀] on [[a, b]] ([picard_fixed_solves]): [X s = x₀ + ∫ₐˢ f (u, x u) du]
    is defined on all of [R], agrees with [x] on [[a, b]], and has the two-sided derivative
    [f (t, X t)] at each [t] of [[a, b]], ends included, by section 5's derivative of a
    primitive.

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.2, (2.11) and
    (2.15)–(2.20), pp. 36–37, for the estimates, there without the factor [n].

    Contents:
    1. Integrals of the integrand
    2. The a priori bound and the Lipschitz estimate
    3. Fixed points solve the initial value problem
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group
  OrderedRing OrderedField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives Integral IntegralLinear ParamContinuity
  Primitive.
From Quince.Topology Require Import RealMetric CompactInterval CompactSubspace
  ContinuousMap InnerNorm Hilbert.
From Quince.Functional Require Import Normed NormedInstances ContinuousMaps ContinuousMapsComplete.
From Quince.Differential Require Import PicardMap.

Local Open Scope hierarchy_scope.

Section PicardBounds.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).
  Local Notation I := {s : R & closed_interval a b s}.
  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI nV).

  #[local] Instance isnormed_V `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormed V nV := isnormed_inner dot.

  Local Notation nC := (sup_norm Rabs dI nV (compact_c_interval a b)).

  Context (f : R -> V -> V) (x0 : V).

  Local Notation G := (integrand a b hab f).
  Local Notation P cf := (picard_int a b hab f cf).
  Local Notation K cf := (picard a b hab f x0 cf).

  (** * 1. Integrals of the integrand *)

  Lemma picard_int_riemann `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (i : Fin n) (t : R) (ht : a ≤ t)
    (pr : Riemann_integrable (fun s => G x s i) a t)
    : (P cf) x t i = RiemannInt (fun s => G x s i) a t pr.
  Proof.
    rewrite <- (primitive_increment _ (integrand_coord_continuous a b hab f cf x i) a a t ht pr).
    refine ((Rplus_0_r _)^ @ ap (fun w => (P cf) x t i + w) _).
    refine (_ @ ap neg (primitive_a _ (integrand_coord_continuous a b hab f cf x i) a)^).
    exact Ropp_0^.
  Qed.

  Lemma picard_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (x y : C) (t : I) : (K cf) x t - (K cf) y t = (P cf) x t.1 - (P cf) y t.1.
  Proof.
    change ((x0 + (P cf) x t.1) - (x0 + (P cf) y t.1) = (P cf) x t.1 - (P cf) y t.1).
    rewrite (abgroup_minus_interchange (op := plus)), (group_inv_r (op := plus)).
    exact (monoid_unit_l (op := plus) _).
  Qed.

  (** * 2. The a priori bound and the Lipschitz estimate *)

  Context (delta M L : R) (M0 : 0 ≤ M) (L0 : 0 ≤ L).

  Definition InBall `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : C) : Type := forall t : I, nV (x t - x0) ≤ delta.

  (** Teschl's (2.15), with the factor [n]. *)
  Theorem picard_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hM : forall t y, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (f t y) ≤ M)
      (x : C) (hx : InBall x) (t : I)
    : nV ((K cf) x t - x0) ≤ of_nat n * (M * (t.1 - a)).
  Proof.
    destruct t as [t [t1 t2]].
    assert (e : (K cf) x (t; (t1, t2)) - x0 = (P cf) x t - (P cf) x a).
    { rewrite (picard_int_a a b hab f cf x). change (x0 + (P cf) x t - x0 = (P cf) x t - 0).
      apply path_forall. intro i. change (x0 i + (P cf) x t i + - x0 i = (P cf) x t i + - 0). cring_paths. }
    rewrite e.
    refine (Rle_trans _ _ _ (picard_int_norm_le a b hab f cf x M
              (fun s h1 h2 => hM s _ h1 h2 (hx _)) a t (Rle_refl a) hab t1 t2) _).
    rewrite (Rabs_pos_eq (t - a)) by linarith. exact (Rle_refl _).
  Qed.

  Lemma integrand_diff_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (z - x0) ≤ delta
          -> nV (f t y - f t z) ≤ L * nV (y - z))
      (x y : C) (hx : InBall x) (hy : InBall y) (s : R) (h1 : a ≤ s)
    (h2 : s ≤ b) (i : Fin n)
    : Rabs (G x s i - G y s i) ≤ L * nC (x - y).
  Proof.
    refine (Rle_trans _ _ _ (coord_le_norm (G x s - G y s) i) _).
    refine (Rle_trans _ _ _ (hL s _ _ h1 h2 (hx _) (hy _)) _).
    exact (Rmult_le_compat_l _ _ _ L0
             (sup_norm_ge Rabs dI nV (compact_c_interval a b) (x - y) (clamp_pt a b hab s))).
  Qed.

  (** Teschl's (2.19), with the factor [n]. *)
  Theorem picard_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (z - x0) ≤ delta
          -> nV (f t y - f t z) ≤ L * nV (y - z))
      (x y : C) (hx : InBall x) (hy : InBall y) (t : I)
    : nV ((K cf) x t - (K cf) y t) ≤ of_nat n * (L * nC (x - y) * (t.1 - a)).
  Proof.
    rewrite (picard_minus cf). destruct t as [t [t1 t2]]. cbn.
    refine (Rle_trans _ _ _ (norm_le_sum_coord _) _).
    rewrite <- (sum_fin_const (L * nC (x - y) * (t - a)) n).
    apply sum_fin_le. intro i.
    pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf x i) a t t1) as px.
    pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf y i) a t t1) as py.
    change (Rabs ((P cf) x t i - (P cf) y t i) ≤ L * nC (x - y) * (t - a)).
    rewrite (picard_int_riemann cf x i t t1 px), (picard_int_riemann cf y i t t1 py).
    rewrite <- (RiemannInt_minus _ _ a t px py (Riemann_integrable_minus _ _ a t px py)).
    apply RiemannInt_abs_bound. intros s h1 h2.
    exact (integrand_diff_le hL x y hx hy s h1 (Rle_trans _ _ _ h2 t2) i).
  Qed.

  Corollary picard_maps_ball `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hM : forall t y, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (f t y) ≤ M)
      (hT : of_nat n * (M * (b - a)) ≤ delta) (x : C) (hx : InBall x)
    : InBall ((K cf) x).
  Proof.
    intro t. refine (Rle_trans _ _ _ (picard_bound cf hM x hx t) (Rle_trans _ _ _ _ hT)).
    destruct t as [t [t1 t2]]. cbn.
    refine (Rmult_le_compat_l _ _ _ (of_nat_nonneg n) (Rmult_le_compat_l _ _ _ M0 _)).
    linarith.
  Qed.

  (** Teschl's (2.20), with the factor [n]. *)
  Corollary picard_sup_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (y - x0) ≤ delta -> nV (z - x0) ≤ delta
          -> nV (f t y - f t z) ≤ L * nV (y - z))
      (x y : C) (hx : InBall x) (hy : InBall y)
    : nC ((K cf) x - (K cf) y) ≤ of_nat n * (L * (b - a)) * nC (x - y).
  Proof.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nC) (x - y)) as S0.
    assert (c0 : 0 ≤ of_nat n * (L * (b - a)) * nC (x - y)).
    { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ (of_nat_nonneg n) (Rmult_le_pos _ _ L0 _)) S0).
      linarith. }
    apply (sup_norm_least Rabs dI nV (compact_c_interval a b)); [exact c0 | intro t].
    refine (Rle_trans _ _ _ (picard_lipschitz cf hL x y hx hy t) _).
    destruct t as [t [t1 t2]]. cbn.
    assert (q : forall N S : R, N * (L * S * (b - a)) = N * (L * (b - a)) * S)
      by (intros; cring_paths).
    rewrite <- q.
    refine (Rmult_le_compat_l _ _ _ (of_nat_nonneg n)
              (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ L0 S0) _)).
    linarith.
  Qed.

End PicardBounds.

(** * 3. Fixed points solve the initial value problem *)

(** [X' = f (t, X)] on [[a, b]], with two-sided derivatives, and [X a = x₀]. *)
Definition solves_ivp `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (f : R -> fvec (R := R) n -> fvec (R := R) n)
  (a b : R) (x0 : fvec (R := R) n) (X : R -> fvec (R := R) n) : Type
  := (X a = x0)
     * (forall (t : R) (i : Fin n), a ≤ t -> t ≤ b -> derivable_pt_lim (fun s => X s i) t (f t (X t) i)).

Section FixedPoint.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b) (f : R -> fvec (R := R) n -> fvec (R := R) n)
    (x0 : fvec (R := R) n).

  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI (inner_norm (dot (n := n)))).
  Local Notation P cf := (picard_int a b hab f cf).
  Local Notation K cf := (picard a b hab f x0 cf).

  Definition picard_sol `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (s : R) : fvec (R := R) n := x0 + (P cf) x s.

  Lemma picard_sol_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (hx : (K cf) x = x) (t : {s : R & closed_interval a b s})
    : picard_sol cf x t.1 = x t.
  Proof. exact (ap (fun z : C => z t) hx). Qed.

  Theorem picard_fixed_solves `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (x : C) (hx : (K cf) x = x) : solves_ivp f a b x0 (picard_sol cf x).
  Proof.
    split.
    - unfold picard_sol. rewrite (picard_int_a a b hab f cf x).
      exact (monoid_unit_r (op := plus) x0).
    - intros t i t1 t2.
      assert (e : f t (picard_sol cf x t) i = 0 + integrand a b hab f x t i).
      { rewrite (picard_sol_at cf x hx (t; (t1, t2))), <- (ext_at a b hab x (t; (t1, t2))).
        exact (Rplus_0_l _)^. }
      rewrite e.
      exact (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (x0 i) t)
               (derivable_pt_lim_primitive _ _ a t)).
  Qed.

End FixedPoint.

(** * 4. Examples *)

Example solves_ivp_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (f : R -> fvec (R := R) 1 -> fvec (R := R) 1) (x0 : fvec 1)
  (X : R -> fvec 1)
  : solves_ivp f 0 1 x0 X
    = ((X 0 = x0)
       * (forall (t : R) (i : Fin 1), 0 ≤ t -> t ≤ 1
          -> derivable_pt_lim (fun s => X s i) t (f t (X t) i)))%type
  := idpath.
