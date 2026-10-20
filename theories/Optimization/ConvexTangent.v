(** The first-order condition for convexity on a subset of the reals.
    A slope function [g] supports [f] on [C] when
    [f x + g x * (y - x) ≤ f y] for [x] and [y] in [C]: the line
    through [(x, f x)] of slope [g x] lies below [f] on [C]. A function
    supported on a convex subset is convex there, by adding the two
    supporting inequalities at [t * x + (1 - t) * y] with weights [t]
    and [1 - t]. Conversely a convex function lies above its tangent at
    each point where it is derivable: the difference quotients of
    [t ↦ f (x + t * (y - x))] on [(0, 1]] are bounded by [f y - f x],
    and their limit at [0] is [f' x * (y - x)]. So a convex function
    has its minimum over [C] at a stationary point, and its derivative
    is monotone on [C].

    Original; Boyd and Vandenberghe, *Convex Optimization*, section
    3.1.3 (the first-order condition) and section 4.2.3 (the optimality
    criterion for differentiable convex functions), for the statements.

    Contents:
    1. Supporting lines give convexity
    2. A one-sided bound on a limit
    3. The tangent inequality
    4. Stationary points and monotone derivatives

    Layer: Optimization.
    Dependencies: ConvexSet, ConvexFunction; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Analysis Sequences,
    FunctionLimits, Derivatives, ChainRule; Algebra Module, Convex;
    Hierarchy Operations, Notations,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets OrderedRing OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Sequences FunctionLimits Derivatives ChainRule.
From Quince.Optimization Require Import ConvexSet ConvexFunction.

Local Open Scope hierarchy_scope.

(** * 1. Supporting lines give convexity *)

Definition IsSupportedOn (C : R -> HProp) (f g : R -> R) : Type
  := forall x y, C x -> C y -> f x + g x * (y - x) ≤ f y.

Example issupportedon_at (C : R -> HProp) (f g : R -> R)
  : IsSupportedOn C f g = forall x y, C x -> C y -> f x + g x * (y - x) ≤ f y
  := idpath.

Theorem convex_of_supported (C : R -> HProp) (hC : IsConvex R C) (f g : R -> R)
  (hs : IsSupportedOn C f g)
  : IsConvexOn C f.
Proof.
  intros x y t cx cy p q.
  pose proof (convex_real hC x y t cx cy p q) as cz.
  refine (Rle_rewrite_l _ (Rplus_le_compat _ _ _ _
            (Rmult_le_compat_l _ _ _ p (hs _ x cz cx))
            (Rmult_le_compat_l _ _ _ (sub_nonneg_of_le _ _ q) (hs _ y cz cy)))).
  ring_paths.
Qed.

(** The square is supported by its derivative [2 * x]. *)
Lemma supported_square : IsSupportedOn ⊤ (fun x => x * x) (fun x => 2 * x).
Proof.
  intros x y _ _.
  refine (Rle_rewrite_r _ (Rle_plus_nonneg _ ((y - x) * (y - x)) (Rle_0_sqr _))).
  ring_paths.
Qed.

(** * 2. A one-sided bound on a limit *)

(** A limit at [0] of a function bounded above by [M] on [(0, 1]] is at
    most [M]. *)
Lemma limit_le_right (h : R -> R) (L M : R) (hL : limit_pt h 0 L)
  (hM : forall t, 0 < t -> t ≤ 1 -> h t ≤ M)
  : L ≤ M.
Proof.
  destruct (Rle_lt_dec L M) as [le | lt]; [exact le |].
  refine (Trunc_rec _ (hL (L - M) (Rlt_minus_pos _ _ lt))). intros [d [pd H]].
  pose (t := Rmin 1 (d / 2)).
  assert (pt : 0 < t) by exact (Rmin_pos _ _ Rlt_0_1 (Rhalf_pos d pd)).
  assert (dt : Rdist t 0 < d).
  { rewrite Rdist_0_r, (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)).
    exact (Rle_lt_trans _ _ _ (Rmin_r _ _) (Rlt_rewrite_r (Rhalf_sum d) (Rlt_plus_pos _ _ (Rhalf_pos d pd)))). }
  destruct (Rdist_lt_bounds _ _ _ (H t (Rlt_neq _ pt) dt)) as [lo _].
  refine (Empty_rec (Rlt_not_le _ _ (Rlt_rewrite_l _ lo) (hM t pt (Rmin_l _ _)))).
  ring_paths.
Qed.

(** * 3. The tangent inequality *)

Lemma derivable_pt_lim_line (f : R -> R) (x d l : R) (hd : derivable_pt_lim f x l)
  : derivable_pt_lim (fun t => f (x + t * d)) 0 (l * d).
Proof.
  refine (derivable_pt_lim_comp (fun t => x + t * d) f 0 d l _ _).
  - refine (transport (derivable_pt_lim _ 0) _
              (derivable_pt_lim_plus _ _ 0 _ _ (derivable_pt_lim_const x 0)
                 (derivable_pt_lim_ext (fun t => d * t) _ 0 _ (fun t => Rmult_comm _ _)
                    (derivable_pt_lim_scal d _ 0 _ (derivable_pt_lim_id 0))))).
    ring_paths.
  - refine (transport (fun z => derivable_pt_lim f z l) _ hd). ring_paths.
Qed.

Theorem tangent_of_convex (C : R -> HProp) (f : R -> R) (hf : IsConvexOn C f)
  (x y l : R) (cx : C x) (cy : C y) (hd : derivable_pt_lim f x l)
  : f x + l * (y - x) ≤ f y.
Proof.
  pose proof (limit_le_right _ _ (f y - f x) (derivable_pt_lim_line f x (y - x) l hd)) as h.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_l (f x) _ _ (h _))));
    [ring_paths | ring_paths |].
  intros t pt t1.
  refine (Rmult_le_reg_r _ _ t pt (Rle_rewrite_l _ (Rle_rewrite_r _
            (Rplus_le_compat_r _ _ (- f x) (hf y x t cy cx (Rlt_le_incl _ _ pt) t1))))).
  - assert (e1 : x + (0 + t) * (y - x) = t * y + (1 - t) * x) by ring_paths.
    assert (e0 : x + 0 * (y - x) = x) by ring_paths.
    rewrite e1, e0. field_paths. exact (Rlt_Req_neq' _ pt).
  - ring_paths.
Qed.

Corollary supported_of_convex (C : R -> HProp) (f g : R -> R) (hf : IsConvexOn C f)
  (hd : forall x, C x -> derivable_pt_lim f x (g x))
  : IsSupportedOn C f g.
Proof. intros x y cx cy. exact (tangent_of_convex C f hf x y (g x) cx cy (hd x cx)). Qed.

(** * 4. Stationary points and monotone derivatives *)

Corollary convex_stationary_min (C : R -> HProp) (f : R -> R) (hf : IsConvexOn C f)
  (x : R) (cx : C x) (hd : derivable_pt_lim f x 0)
  : forall y, C y -> f x ≤ f y.
Proof.
  intros y cy. refine (Rle_rewrite_l _ (tangent_of_convex C f hf x y 0 cx cy hd)). ring_paths.
Qed.

Theorem deriv_monotone_of_supported (C : R -> HProp) (f g : R -> R)
  (hs : IsSupportedOn C f g)
  : forall x y, C x -> C y -> x ≤ y -> g x ≤ g y.
Proof.
  intros x y cx cy [lt | e]; [| destruct e; exact (Rle_refl _)].
  refine (Rmult_le_reg_r _ _ (y - x) (Rlt_minus_pos _ _ lt) _).
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (g y * (y - x) - f x - f y)
            (Rplus_le_compat _ _ _ _ (hs x y cx cy) (hs y x cy cx))))); ring_paths.
Qed.

Corollary deriv_monotone_of_convex (C : R -> HProp) (f g : R -> R) (hf : IsConvexOn C f)
  (hd : forall x, C x -> derivable_pt_lim f x (g x))
  : forall x y, C x -> C y -> x ≤ y -> g x ≤ g y.
Proof. exact (deriv_monotone_of_supported C f g (supported_of_convex C f g hf hd)). Qed.
