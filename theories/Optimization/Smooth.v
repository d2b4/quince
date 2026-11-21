(** Smooth functions on [R]ⁿ and the descent lemma. A map [g] on
    vectors is [L]-Lipschitz when [|g x - g y|² ≤ L² |x - y|²], on
    squared norms so that no square root is taken; [f] is [L]-smooth
    with gradient [g] when [g x] is its gradient at every [x] and [g] is
    [L]-Lipschitz. Young's inequality
    [2 c ⟨u, v⟩ ≤ |u|² + c² |v|²], from [|u - c v|² ≥ 0], bounds
    [⟨u, d⟩ ≤ k |d|²] whenever [|u|² ≤ k² |d|²] and [k ≥ 0], with no
    Cauchy-Schwarz. The descent lemma
    [f y ≤ f x + ⟨g x, y - x⟩ + L/2 |y - x|²] follows: along the
    segment from [x] to [y] the gap between [f] and the quadratic has a
    non-positive derivative, so it does not increase, by
    Analysis/IncrementBound's [increment_le_const], under
    [ExcludedMiddle].

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Lemma 2.25
    (p. 12), for the statements; Nesterov, *Lectures on Convex
    Optimization* (2018), Lemma 1.2.3, is cited for the same from a
    closed book that has not been read.

    Contents:
    1. Lipschitz gradients and smooth functions
    2. Young's inequality for the dot product
    3. The descent lemma
    4. Examples

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Orders.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import DirectionalDerivative.
From Quince.Analysis Require Import Gradient.
From Quince.Analysis Require Import LineDerivative.
From Quince.Analysis Require Import IncrementBound.
From Quince.Optimization Require Import ConvexVec.

Local Open Scope hierarchy_scope.

(** * 1. Lipschitz gradients and smooth functions *)

(** [|g x - g y|² ≤ L² |x - y|²]. *)
Definition IsLipschitzVec {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) : Type
  := forall x y, dot (g x - g y) (g x - g y) ≤ L * L * dot (x - y) (x - y).

Example islipschitzvec_at {n : nat} (L : R) (g : fvec (R := R) n -> fvec n)
  : IsLipschitzVec L g
    = forall x y, dot (g x - g y) (g x - g y) ≤ L * L * dot (x - y) (x - y)
  := idpath.

(** [f] has gradient [g x] at every [x], and [g] is [L]-Lipschitz. *)
Definition IsSmoothVec {n : nat} (L : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  : Type
  := (forall x, HasGradientAt f x (g x)) * IsLipschitzVec L g.

Example issmoothvec_at {n : nat} (L : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  : IsSmoothVec L f g = ((forall x, HasGradientAt f x (g x)) * IsLipschitzVec L g)
  := idpath.

(** A Lipschitz or smoothness constant may be raised. *)
Lemma islipschitzvec_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L L' : R) (g : fvec (R := R) n -> fvec n)
  (h0 : 0 ≤ L) (hL : L ≤ L') (hg : IsLipschitzVec L g) : IsLipschitzVec L' g.
Proof.
  intros x y. refine (Rle_trans _ _ _ (hg x y) _).
  apply Rmult_le_compat_r; [apply dot_self_nonneg|].
  refine (Rle_trans _ (L * L') _ (Rmult_le_compat_l _ _ _ h0 hL) (Rmult_le_compat_r _ _ _ _ hL)).
  exact (Rle_trans _ _ _ h0 hL).
Qed.

Lemma issmoothvec_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L L' : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  (h0 : 0 ≤ L) (hL : L ≤ L') (hf : IsSmoothVec L f g) : IsSmoothVec L' f g.
Proof. exact (fst hf, islipschitzvec_mono L L' g h0 hL (snd hf)). Qed.

Section Smooth.

  (** * 2. Young's inequality for the dot product *)

  Lemma dot_young `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : R) (u v : fvec (R := R) n)
    : (c + c) * dot u v ≤ dot u u + c * c * dot v v.
  Proof.
    pose proof (dot_self_nonneg (scalar 1 u + scalar (- c) v)) as h.
    rewrite dot_combination_self in h.
    assert (e : 1 * 1 * dot u u + (1 * - c + 1 * - c) * dot u v + - c * - c * dot v v
                = dot u u + c * c * dot v v - (c + c) * dot u v) by cring_paths.
    rewrite e in h. linarith.
  Qed.

  (** If [|u|² ≤ k² |d|²] with [k ≥ 0], then [⟨u, d⟩ ≤ k |d|²]: Young's
      inequality at [c = k] when [k > 0], and [u = 0] when [k = 0]. *)
  Lemma dot_le_of_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (k : R) (hk : 0 ≤ k) (u d : fvec (R := R) n)
    (h : dot u u ≤ k * k * dot d d)
    : dot u d ≤ k * dot d d.
  Proof.
    destruct hk as [p | e].
    - pose proof (dot_young k u d) as y. change (0 < k) in p.
      apply (Rmult_le_reg_r _ _ (k + k)). { linarith. }
      assert (e : k * dot d d * (k + k) = k * k * dot d d + k * k * dot d d) by cring_paths.
      rewrite e, (Rmult_comm (dot u d)). linarith.
    - destruct e. rewrite (dot_self_zero u).
      + rewrite dot_zero_l. exact (Rle_rewrite_r (ltac:(cring_paths) : 0 = 0 * dot d d) (Rle_refl 0)).
      + apply Rle_antisym.
        * refine (Rle_rewrite_r _ h). cring_paths.
        * exact (dot_self_nonneg u).
  Qed.

  (** * 3. The descent lemma *)

  Lemma line_point_sub `{ua : Univalence} {n : nat} (x d : fvec (R := R) n) (t : R)
    : line_point x d t - x = scalar t d.
  Proof. apply path_forall; intro i. change (x i + t * d i + - x i = t * d i). cring_paths. Qed.

  (** Along [x + t d], the gradient's change in the direction [d] is at
      most [L t |d|²]. *)
  Lemma gradient_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 ≤ L) (g : fvec (R := R) n -> fvec n)
    (hg : IsLipschitzVec L g) (x d : fvec n) (t : R) (ht : 0 ≤ t)
    : dot (g (line_point x d t)) d - dot (g x) d ≤ L * t * dot d d.
  Proof.
    assert (e : dot (g (line_point x d t)) d - dot (g x) d
                = dot (g (line_point x d t) - g x) d).
    { rewrite dot_plus_l, dot_neg_l. reflexivity. }
    rewrite e. apply dot_le_of_sq.
    - exact (Rmult_le_pos _ _ hL ht).
    - pose proof (hg (line_point x d t) x) as h.
      rewrite line_point_sub, dot_scalar_l, dot_scalar_r in h.
      refine (Rle_rewrite_r _ h). cring_paths.
  Qed.

  Theorem descent_lemma `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 ≤ L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (x y : fvec n)
    : f y ≤ f x + dot (g x) (y - x) + L / 2 * dot (y - x) (y - x).
  Proof.
    set (d := y - x). set (c1 := dot (g x) d). set (c2 := L / 2 * dot d d).
    pose proof (increment_le_const
      (fun t => f (line_point x d t) - (c1 * t + c2 * (t * t)))
      (fun t => dot (g (line_point x d t)) d - (c1 * 1 + c2 * (1 * t + t * 1))) 0 1 0
      (Rlt_le_incl _ _ Rlt_0_1)
      (fun t _ _ => derivable_pt_lim_minus _ _ t _ _ (line_deriv f x d _ t (fst hf _))
         (derivable_pt_lim_plus _ _ t _ _
            (derivable_pt_lim_scal c1 _ t _ (derivable_pt_lim_id t))
            (derivable_pt_lim_scal c2 _ t _
               (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_id t)
                  (derivable_pt_lim_id t)))))) as h.
    assert (hb : forall t, 0 ≤ t -> t ≤ 1
                 -> dot (g (line_point x d t)) d - (c1 * 1 + c2 * (1 * t + t * 1)) ≤ 0).
    { clear h. intros t h0 h1. pose proof (gradient_increment L hL g (snd hf) x d t h0) as hi.
      assert (e : c2 * (1 * t + t * 1) = L * t * dot d d).
      { unfold c2. cfield_paths. repeat split; positivity. }
      rewrite e. unfold c1. linarith. }
    specialize (h hb). cbn beta in h.
    change (line_point x d 0) with (x + scalar 0 d) in h. rewrite add_scalar_zero in h.
    unfold d in h. rewrite line_point_one in h. fold d in h. clear hb. linarith.
  Qed.

End Smooth.

(** * 4. Examples *)

(** The identity is [1]-Lipschitz. *)
Example islipschitzvec_id `{ua : Univalence} {n : nat} : IsLipschitzVec (n := n) 1 (fun x => x).
Proof.
  intros x y. exact (Rle_rewrite_r (ltac:(cring_paths) : dot (x - y) (x - y) = 1 * 1 * _)
                       (Rle_refl _)).
Qed.
