(** The first form of the fundamental theorem of calculus, locally: if
    near [x] every increment [F v - F u] of a function [F] is the
    integral of [f] over [[u, v]], and [f] is continuous at [x], then
    [F] has derivative [f x] at [x]. Within [d] of [x], [f] is within
    [eps / 2] of [f x], so the integral over a piece of length [|k|]
    is within [eps / 2 |k|] of [f x k], on either side of [x].

    Original. The statement is the local content of Rocq Stdlib's
    RiemannInt.v ([RiemannInt_P28], rocq-stdlib 9.1.0); nothing is
    copied.

    Contents:
    1. Bounds to absolute values
    2. Increments that are integrals

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Dist.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives.
From Quince.Analysis Require Import Integral IntegralLinear IntegralContinuous.
Local Open Scope hierarchy_scope.

(** * 1. Bounds to absolute values *)

Lemma bounds_to_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (D c e k : R) : (c - e) * k ≤ D -> D ≤ (c + e) * k
  -> Rabs (D - c * k) ≤ e * k.
Proof.
  intros h1 h2. apply Rabs_le.
  - refine (Rle_rewrite_l (x := (c - e) * k - c * k) _ (Rplus_le_compat_r _ _ _ h1)). cring_paths.
  - refine (Rle_rewrite_r (y := (c + e) * k - c * k) _ (Rplus_le_compat_r _ _ _ h2)). cring_paths.
Qed.

Lemma interval_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v x y : R) : u ≤ y -> y ≤ v -> u ≤ x -> x ≤ v -> Rdist y x ≤ v - u.
Proof.
  intros h1 h2 h3 h4. apply Rabs_le.
  - refine (Rle_rewrite_l (x := u + - v) _ (Rplus_le_compat _ _ _ _ h1 (Ropp_le_contravar _ _ h4))).
    cring_paths.
  - exact (Rplus_le_compat _ _ _ _ h2 (Ropp_le_contravar _ _ h3)).
Qed.

(** The integral over [[u, v]] of a function within [e] of [c]. *)
Lemma integral_near_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (u v c e : R) (pr : Riemann_integrable f u v)
  (h : forall y, u ≤ y -> y ≤ v -> Rdist (f y) c < e)
  : Rabs (RiemannInt f u v pr - c * (v - u)) ≤ e * (v - u).
Proof.
  destruct (RiemannInt_bounds f u v (c - e) (c + e) pr
              (fun y h1 h2 => Rlt_le_incl _ _ (fst (Rdist_lt_bounds _ _ _ (h y h1 h2))))
              (fun y h1 h2 => Rlt_le_incl _ _ (snd (Rdist_lt_bounds _ _ _ (h y h1 h2)))))
    as [b1 b2].
  exact (bounds_to_abs _ _ _ _ b1 b2).
Qed.

(** * 2. Increments that are integrals *)

Definition increments_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (F f : R -> R) (x r : R) : Type
  := forall u v, x - r < u -> u ≤ v -> v < x + r
     -> {pr : Riemann_integrable f u v & F v - F u = RiemannInt f u v pr}.

Lemma increment_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (F f : R -> R) (x r d e k : R) (hr : 0 < r)
  (hF : increments_integral F f x r)
  (hd : forall y, Rdist y x < d -> Rdist (f y) (f x) < e) (hk : Rabs k < Rmin r d)
  : Rabs (F (x + k) - F x - f x * k) ≤ e * Rabs k.
Proof.
  pose proof (Rlt_le_trans _ _ _ hk (Rmin_r _ _)) as kd.
  destruct (Rabs_def2 _ _ (Rlt_le_trans _ _ _ hk (Rmin_l _ _))) as [kr1 kr2].
  assert (xr : x - r < x).
  { refine (Rlt_rewrite_r (Rplus_0_r x) (Rplus_lt_compat_l x _ _ (Ropp_0_lt r hr))). }
  assert (rx : x < x + r) by exact (Rlt_plus_pos x r hr).
  destruct (Rle_lt_dec 0 k) as [k0 | k0].
  - destruct (hF x (x + k) xr (Rle_plus_nonneg _ _ k0) (Rplus_lt_compat_l x k r kr1)) as [pr p].
    assert (q : x + k - x = Rabs k) by (rewrite (Rabs_pos_eq k k0); cring_paths).
    pose proof (integral_near_const f x (x + k) (f x) e pr (fun y h1 h2 => hd y
                  (Rle_lt_trans _ _ _ (interval_dist _ _ x y h1 h2 (Rle_refl x) (Rle_plus_nonneg _ _ k0))
                     (Rlt_rewrite_l q^ kd)))) as h.
    rewrite q in h. rewrite p. refine (Rle_rewrite_l (ap Rabs _) h).
    rewrite <- q. cring_paths.
  - pose proof (Rlt_le_incl _ _ k0) as k0'.
    assert (xk : x + k ≤ x).
    { refine (Rle_rewrite_r (Rplus_0_r x) (Rplus_le_compat_l x _ _ k0')). }
    destruct (hF (x + k) x (Rplus_lt_compat_l x _ _ kr2) xk rx) as [pr p].
    assert (q : x - (x + k) = Rabs k) by (rewrite (Rabs_left k k0); cring_paths).
    pose proof (integral_near_const f (x + k) x (f x) e pr (fun y h1 h2 => hd y
                  (Rle_lt_trans _ _ _ (interval_dist _ _ x y h1 h2 xk (Rle_refl x))
                     (Rlt_rewrite_l q^ kd)))) as h.
    rewrite q in h.
    assert (r' : F (x + k) - F x - f x * k = - (RiemannInt f (x + k) x pr - f x * Rabs k)).
    { rewrite <- q, <- p. cring_paths. }
    rewrite r', Rabs_Ropp. exact h.
Qed.

Theorem derivable_pt_lim_of_increments `{lem : ExcludedMiddle} `{ua : Univalence}
  (F f : R -> R) (x r : R) (hr : 0 < r)
  (hF : increments_integral F f x r) (hc : continuity_pt f x)
  : derivable_pt_lim F x (f x).
Proof.
  intros eps he.
  refine (Trunc_rec _ (continuity_pt_full f x hc (eps / 2) (Rhalf_pos eps he))).
  intros [d [hd0 hd]].
  apply tr. exists (Rmin r d). refine (Rmin_pos _ _ hr hd0, fun k n hk => _).
  pose proof (Rlt_rewrite_l (Rdist_0_r k) hk) as hk'.
  assert (Hq : Rabs ((F (x + k) - F x) / k - f x) ≤ eps / 2).
  { refine (Rmult_le_reg_r _ _ _ (Rabs_pos_lt k n) _).
    refine (Rle_rewrite_l (quotient_error F x (f x) k n)^ _).
    exact (increment_bound F f x r d _ k hr hF hd hk'). }
  exact (Rle_lt_trans _ _ _ Hq
           (Rlt_rewrite_r (Rhalf_sum eps) (Rlt_plus_pos _ _ (Rhalf_pos eps he)))).
Qed.

Example increments_integral_const `{lem : ExcludedMiddle} `{ua : Univalence} (c x : R)
  : increments_integral (fun y => c * y) (fun _ => c) x 1.
Proof.
  intros u v _ uv _. exists (Riemann_integrable_const c u v uv).
  refine (_ @ (RiemannInt_const c u v _)^). cring_paths.
Qed.
