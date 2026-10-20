(** Local minima of maps [Rⁿ → R] and the second-order conditions. At
    a local minimum [x] the gradient vanishes, since each coordinate
    restriction [t ↦ f (x + t eⱼ)] has a minimum at [0]
    (Analysis/Rolle's [deriv_local_min]). If moreover [f] has the
    second-order data of Analysis/Taylor2 (partials [D] with gradients
    [H] near [x], the rows of [H] continuous at [x]), the Hessian [H x]
    is positive semidefinite: symmetric by Analysis/SecondPartials, and
    [hᵀ H(x) h ≥ 0] because Taylor's theorem along [t h] gives
    [t² (hᵀ H(x) h / 2 + ε |h|²) ≥ f (x + t h) - f x ≥ 0] for small
    [t > 0] and every [ε]. Conversely, at a point where the gradient
    vanishes and [hᵀ H(x) h ≥ c |h|²] with [c > 0], Taylor's theorem
    with [ε = c / 4] gives [f (x + h) ≥ f x + c |h|² / 4] near [x], so
    [x] is a strict local minimum.

    Original; Apostol, *Mathematical Analysis*, chapter 13 (theorems
    13.1 and 13.10), and Spivak, *Calculus on Manifolds*, chapter 2
    (problem 2-27), for the statements.

    Contents:
    1. Local minima
    2. The gradient vanishes at a local minimum
    3. The Hessian is positive semidefinite at a local minimum
    4. A positive definite Hessian gives a strict local minimum

    Layer: Analysis.
    Dependencies: Taylor2, SecondPartials, LineDerivative,
    ContinuousPartials, Gradient, DirectionalDerivative,
    FrechetDerivative, Rolle, Derivatives; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Combinatorics ListSum, FiniteSumRing; Algebra Module, FreeModule,
    Matrix, MatrixRing; LinearAlgebra DotProduct, EuclideanNorm, Symmetric,
    Semidefinite; Numbers Linarith; Hierarchy Operations, Notations,
    Orders, Monoid, Ring, Field, OrderedRing, OrderedField,
    OrderedSquares; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm Symmetric Semidefinite.
From Quince.Analysis Require Import Derivatives Rolle FrechetDerivative DirectionalDerivative
  Gradient ContinuousPartials LineDerivative SecondPartials Taylor2.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Local minima *)

(** [f] takes its least value near [x] at [x]. *)
Definition IsLocalMin {n : nat} (f : fvec (R := R) n -> R) (x : fvec n) : Type
  := merely {r : R & prod (0 < r) (forall k, dot k k < r -> f x ≤ f (x + k))}.

Example islocalmin_at {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
  : IsLocalMin f x = merely {r : R & prod (0 < r) (forall k, dot k k < r -> f x ≤ f (x + k))}
  := idpath.

(** Small facts in one variable, kept out of the large contexts below. *)
Lemma small_square (V m : R) (pV : 0 ≤ V) (pm : 0 < m)
  : {t : R & prod (0 < t) (t * (t * V) < m)}.
Proof.
  assert (pV1 : 0 < V + 1) by linarith.
  pose proof (Rdiv_pos _ _ pm pV1) as pa. set (a := m / (V + 1)) in *.
  pose proof (Rmin_pos _ _ Rlt_0_1 pa) as pb. set (b := Rmin 1 a) in *.
  exists (b / 2). assert (pt : 0 < b / 2) by linarith. refine (pt, _).
  assert (ht : Rabs (b / 2) < b).
  { rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)). linarith. }
  pose proof (sq_lt_of_abs_lt _ _ pa ht) as q.
  set (t := b / 2) in *.
  pose proof (Rmult_lt_compat_r _ _ _ pV1 q) as q1.
  assert (e : a * (V + 1) = m) by (unfold a; field_paths; exact (Rlt_Req_neq' _ pV1)).
  rewrite e in q1.
  pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr t)
                (Rle_rewrite_l (Rplus_0_r V)
                   (Rplus_le_compat _ _ _ _ (Rle_refl V) (Rlt_le_incl _ _ Rlt_0_1)))) as q2.
  refine (Rle_lt_trans _ _ _ (Rle_rewrite_l _ q2) q1). ring_paths.
Qed.

Lemma nonneg_of_approx (q V : R) (pV : 0 ≤ V) (h : forall eps, 0 < eps -> 0 ≤ q / 2 + eps * V)
  : 0 ≤ q.
Proof.
  destruct (Rle_lt_dec 0 q) as [p | p]. { exact p. }
  (* otherwise [ε = -q / (4 (V + 1))] gives [0 ≤ q / 2 - q / 4 < 0] *)
  assert (pV1 : 0 < V + 1) by linarith.
  assert (pq : 0 < - q / 4) by linarith.
  assert (wq : q / 2 + - q / 4 < 0) by linarith.
  set (w := - q / 4) in *. clearbody w.
  pose proof (Rdiv_pos _ _ pq pV1) as pe. set (e := w / (V + 1)) in *.
  pose proof (h e pe) as he.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe)
                (Rle_rewrite_l (Rplus_0_r V)
                   (Rplus_le_compat _ _ _ _ (Rle_refl V) (Rlt_le_incl _ _ Rlt_0_1)))) as k.
  assert (k1 : e * (V + 1) = w) by (unfold e; field_paths; exact (Rlt_Req_neq' _ pV1)).
  rewrite k1 in k. clear h k1. clearbody e. linarith.
Qed.

Lemma lower_of_remainder (a b q N c : R) (h1 : Rabs (a - b - 0 - q / 2) ≤ c / 4 * N)
  (h2 : c * N ≤ q)
  : b + c / 4 * N ≤ a.
Proof.
  pose proof (Rle_abs (- (a - b - 0 - q / 2))) as k. rewrite Rabs_Ropp in k.
  pose proof (Rle_trans _ _ _ k h1) as k'. clear k h1.
  assert (e : c / 4 * N = (c * N) / 4).
  { field_paths. apply Rlt_Req_neq'. exact (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2). }
  rewrite e in k' |- *. set (P := c * N) in *. clearbody P. linarith.
Qed.

Lemma min_step (a b t q e V : R) (pt : 0 < t)
  (h1 : Rabs (a - b - 0 - t * (t * q) / 2) ≤ e * (t * (t * V))) (h2 : b ≤ a)
  : 0 ≤ q / 2 + e * V.
Proof.
  pose proof (Rle_trans _ _ _ (Rle_abs _) h1) as k'. clear h1.
  pose proof (Rmult_lt_0_compat _ _ pt pt) as pT.
  refine (Rmult_le_reg_r _ _ (t * t) pT _).
  assert (e1 : (q / 2 + e * V) * (t * t) = t * (t * q) / 2 + e * (t * (t * V))).
  { field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
  assert (e0 : 0 * (t * t) = 0) by ring_paths.
  rewrite e1, e0. clear e1 e0 pT pt.
  set (P := t * (t * q) / 2) in *. set (Q := e * (t * (t * V))) in *.
  clearbody P Q. linarith.
Qed.

Section SecondOrder.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  Lemma dot_scalar_basis {n : nat} (t : R) (j : Fin n)
    : dot (scalar t (fbasis n j)) (scalar t (fbasis n j)) = t * t.
  Proof.
    rewrite dot_scalar_l, dot_scalar_r, dot_fbasis_r. unfold fbasis. rewrite kronecker_refl.
    ring_paths.
  Qed.

  Lemma quad_form_scalar {n : nat} (A : matrix (R := R) n n) (t : R) (v : fvec n)
    : quad_form A (scalar t v) = t * (t * quad_form A v).
  Proof.
    unfold quad_form.
    assert (e : matrix_apply A (scalar t v) = scalar t (matrix_apply A v)).
    { apply path_forall; intro i.
      change (sum_fin n (fun l => A i l * (t * v l)) = t * sum_fin n (fun l => A i l * v l)).
      rewrite sum_fin_mult_l. apply sum_fin_ext; intro l. ring_paths. }
    rewrite e, dot_scalar_l, dot_scalar_r. reflexivity.
  Qed.

  (** * 2. The gradient vanishes at a local minimum *)

  Theorem local_min_gradient {n : nat} (f : fvec (R := R) n -> R) (x g : fvec n)
    (hm : IsLocalMin f x) (hg : HasGradientAt f x g)
    : g = 0.
  Proof.
    apply path_forall; intro j. change (g j = 0).
    refine (Trunc_rec _ hm). intros [r [pr hr]].
    refine (deriv_local_min (fun t => f (x + scalar t (fbasis n j))) 0 (g j) (Rmin 1 r)
              (grad_partial f x g hg j) (Rmin_pos _ _ Rlt_0_1 pr) (fun y hy => _)).
    cbv beta. rewrite add_scalar_zero. apply hr. rewrite dot_scalar_basis.
    unfold Rdist in hy. assert (e : y - 0 = y) by ring_paths. rewrite e in hy.
    exact (sq_lt_of_abs_lt _ _ pr hy).
  Qed.

  (** * 3. The Hessian is positive semidefinite at a local minimum *)

  Theorem local_min_hessian {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> HasGradientAt f (x + k) (D (x + k)))
    (hH : forall k, dot k k < r -> forall j, HasGradientAt (fun y => D y j) (x + k) (H (x + k) j))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    (hm : IsLocalMin f x)
    : matrix_psd (H x).
  Proof.
    refine (hessian_symmetric f x D H r pr
              (fun k hk j => grad_partial f (x + k) _ (hD k hk) j)
              (fun k hk i j => grad_partial (fun y => D y j) (x + k) _ (hH k hk j) i) hc,
            fun v => _).
    (* the gradient vanishes at [x] *)
    assert (x0 : x + 0 = x).
    { apply path_forall; intro i. change (x i + 0 = x i). ring_paths. }
    assert (d0 : dot (0 : fvec n) 0 < r) by (rewrite dot_zero_l; exact pr).
    pose proof (local_min_gradient f x (D x) hm
                  (transport (fun w => HasGradientAt f w (D w)) x0 (hD 0 d0))) as g0.
    (* Taylor's theorem at [t v] for a small [t > 0] *)
    apply (nonneg_of_approx _ (dot v v) (dot_self_nonneg v)). intros eps pe.
    refine (Trunc_rec _ (taylor2 f x D H r pr hD hH hc eps pe)). intros [d [pd hd]].
    refine (Trunc_rec _ hm). intros [r0 [pr0 hr0]].
    destruct (small_square (dot v v) (Rmin d r0) (dot_self_nonneg v) (Rmin_pos _ _ pd pr0))
      as [t [pt ht]].
    assert (hh : dot (scalar t v) (scalar t v) = t * (t * dot v v))
      by (rewrite dot_scalar_l, dot_scalar_r; reflexivity).
    rewrite <- hh in ht.
    pose proof (hd (scalar t v) (Rlt_le_trans _ _ _ ht (Rmin_l _ _))) as k1.
    pose proof (hr0 (scalar t v) (Rlt_le_trans _ _ _ ht (Rmin_r _ _))) as k2.
    unfold taylor2_remainder in k1. rewrite g0, dot_zero_l, quad_form_scalar, hh in k1.
    exact (min_step _ _ t _ eps _ pt k1 k2).
  Qed.

  (** * 4. A positive definite Hessian gives a strict local minimum *)

  Theorem hessian_local_min {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> HasGradientAt f (x + k) (D (x + k)))
    (hH : forall k, dot k k < r -> forall j, HasGradientAt (fun y => D y j) (x + k) (H (x + k) j))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    (h0 : D x = 0) (c : R) (pc : 0 < c) (hq : forall v, c * dot v v ≤ quad_form (H x) v)
    : merely {d : R & prod (0 < d) (forall h, dot h h < d -> f x + c / 4 * dot h h ≤ f (x + h))}.
  Proof.
    refine (Trunc_functor (-1) _ (taylor2 f x D H r pr hD hH hc (c / 4) (quarter_pos c pc))).
    intros [d [pd hd]]. exists d. refine (pd, fun h hh => _).
    pose proof (hd h hh) as k1. unfold taylor2_remainder in k1. rewrite h0, dot_zero_l in k1.
    exact (lower_of_remainder _ _ _ _ _ k1 (hq h)).
  Qed.

  Corollary hessian_strict_min {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> HasGradientAt f (x + k) (D (x + k)))
    (hH : forall k, dot k k < r -> forall j, HasGradientAt (fun y => D y j) (x + k) (H (x + k) j))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    (h0 : D x = 0) (c : R) (pc : 0 < c) (hq : forall v, c * dot v v ≤ quad_form (H x) v)
    : merely {d : R & prod (0 < d) (forall h, 0 < dot h h -> dot h h < d -> f x < f (x + h))}.
  Proof.
    refine (Trunc_functor (-1) _ (hessian_local_min f x D H r pr hD hH hc h0 c pc hq)).
    intros [d [pd hd]]. exists d. refine (pd, fun h hp hh => _).
    pose proof (hd h hh) as k.
    pose proof (Rmult_lt_0_compat _ _ (quarter_pos c pc) hp) as p.
    set (P := c / 4 * dot h h) in *. clearbody P. clear hd. linarith.
  Qed.

End SecondOrder.
