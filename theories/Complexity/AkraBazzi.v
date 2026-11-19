(** The bound and the integral of the Akra–Bazzi theorem over the
    reals. For [g ≥ 0] and a real [p], [ab_integrand g p u] is
    [g(u) / u^(p+1)] and [ab_bound p G x] is [x^p (1 + G x)], where [G]
    is any function equal to [G x = ∫₁ˣ g(u) / u^(p+1) du]: [G] is
    nonnegative and increasing, splits as [G x = G y + ∫_y^x], and
    [ab_bound] lies between positive constants on any [[1, x₀]].
    [below_some_level] places every [x] below some [x₀ + n], the
    induction over levels that Leighton's proofs use, and
    [ab_sum_scale] sums [a i b i^p Q] to [Q] when [Σ a i b i^p = 1].

    Leighton's Theorem 1 itself, [T = Θ(x^p (1 + G x))] for
    [T x = Σ a i T (b i x) + g x], is [Complexity/AkraBazziTheorem1],
    the case [h i = 0], [φ = 0] of [Complexity/AkraBazziPerturbed].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Theorem 1,
    page 2, and its proof, page 4, read in the rendered pages. Here the
    integrability of [g(u) / u^(p+1)] on each [[1, x]] is a hypothesis,
    which the notes take for granted.

    Contents:
    1. The bound
    2. The integral [G]
    3. Levels and sums

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower Integral IntegralLinear IntegralAdditive.
From Quince.Complexity Require Import AkraBazziExponent.

Local Open Scope hierarchy_scope.

(** * 1. The bound *)

(** The integrand [g(u) / u^(p+1)]. *)
Definition ab_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (p u : R) : R := g u / Rpower u (p + 1).

Example ab_integrand_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (p u : R)
  : ab_integrand g p u = g u * / exp ((p + 1) * ln u) := idpath.

(** [x^p (1 + G x)]. *)
Definition ab_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (G : R -> R) (x : R) : R := Rpower x p * (1 + G x).

Example ab_bound_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (G : R -> R) : ab_bound p G 1 = 1 + G 1.
Proof. unfold ab_bound. rewrite Rpower_base_1. cring_paths. Qed.

(** For [1 ≤ x ≤ y], [x^q] lies between [min (1, y^q)] and [max (1, y^q)]. *)
Lemma Rpower_between `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y q : R) (h1 : 1 ≤ x) (h2 : x ≤ y)
  : prod (Rmin 1 (Rpower y q) ≤ Rpower x q) (Rpower x q ≤ Rmax 1 (Rpower y q)).
Proof.
  assert (hx : 0 < x) by linarith.
  pose proof (ln_le _ _ Rlt_0_1 h1) as l1. rewrite ln_1 in l1.
  pose proof (ln_le _ _ hx h2) as l2.
  rewrite !Rpower_unfold.
  destruct (Rle_lt_dec 0 q) as [hq | hq].
  - pose proof (Rmult_le_compat_l _ _ _ hq l1) as k1.
    pose proof (Rmult_le_compat_l _ _ _ hq l2) as k2.
    split.
    + refine (Rle_trans _ _ _ (Rmin_l _ _) _). rewrite <- exp_0. refine (exp_le _ _ _). linarith.
    + exact (Rle_trans _ _ _ (exp_le _ _ k2) (Rmax_r _ _)).
  - assert (hq' : 0 ≤ - q) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hq' l1) as k1.
    pose proof (Rmult_le_compat_l _ _ _ hq' l2) as k2.
    split.
    + refine (Rle_trans _ _ _ (Rmin_r _ _) _). refine (exp_le _ _ _). linarith.
    + refine (Rle_trans _ _ _ _ (Rmax_l _ _)). rewrite <- exp_0. refine (exp_le _ _ _). linarith.
Qed.

(** * 2. The integral [G] *)

Section Integral.
  Context (p : R) (g G : R -> R) (hg0 : forall x, 1 ≤ x -> 0 ≤ g x).

  Local Notation F := (ab_integrand g p).

  Lemma ab_integral_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) (h : Riemann_integrable F x y) (hx : 1 ≤ x)
    : 0 ≤ RiemannInt F x y h.
  Proof.
    pose proof (integrable_le _ _ _ h) as hxy.
    pose proof (RiemannInt_le _ _ _ _ (Riemann_integrable_const 0 x y hxy) h
      (fun u hl _ => Rmult_le_pos _ _ (hg0 u ltac:(linarith))
                       (Rlt_le_incl _ _ (Rinv_pos _ (Rpower_pos _ _))))) as e.
    rewrite RiemannInt_const in e. linarith.
  Qed.

  Lemma ab_G_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (x : R) (hx : 1 ≤ x) : 0 ≤ G x.
  Proof. rewrite (hG x (hint x hx)). exact (ab_integral_nonneg 1 x _ (Rle_refl 1)). Qed.

  (** [G x = G y + ∫_y^x] for [1 ≤ y ≤ x]. *)
  Lemma ab_G_split `{lem : ExcludedMiddle} `{ua : Univalence}
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (x y : R) (hy : 1 ≤ y) (hyx : y ≤ x) (h : Riemann_integrable F y x)
    : G x = G y + RiemannInt F y x h.
  Proof.
    assert (hx : 1 ≤ x) by linarith.
    rewrite (hG x (hint x hx)), (hG y (hint y hy)).
    exact (RiemannInt_Chasles F 1 y x _ _ _)^.
  Qed.

  Lemma ab_G_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (x y : R) (hy : 1 ≤ y) (hyx : y ≤ x) : G y ≤ G x.
  Proof.
    assert (hx : 1 ≤ x) by linarith.
    pose proof (Riemann_integrable_sub_r F 1 x y hy hyx (hint x hx)) as h.
    rewrite (ab_G_split hint hG x y hy hyx h). pose proof (ab_integral_nonneg y x h hy). linarith.
  Qed.

  Lemma ab_bound_base `{lem : ExcludedMiddle} `{ua : Univalence}
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (x0 x : R) (h1 : 1 ≤ x) (h2 : x ≤ x0)
    : prod (Rmin 1 (Rpower x0 p) ≤ ab_bound p G x)
        (ab_bound p G x ≤ Rmax 1 (Rpower x0 p) * (1 + G x0)).
  Proof.
    destruct (Rpower_between x x0 p h1 h2) as [l u].
    pose proof (Rpower_pos x p) as hP.
    pose proof (ab_G_nonneg hint hG x h1) as g1. pose proof (ab_G_le hint hG x0 x h1 h2) as g2.
    unfold ab_bound. split.
    - refine (Rle_trans _ _ _ l _).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) (ltac:(linarith) : 1 ≤ 1 + G x)).
      rewrite Rmult_1_r in X. exact X.
    - refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP)
               (ltac:(linarith) : 1 + G x ≤ 1 + G x0)) _).
      exact (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + G x0) u).
  Qed.

End Integral.

(** * 3. Levels and sums *)

(** Every [x] lies below [x₀ + n] for some [n]; a bound that is a
    proposition may take that [n]. *)
Lemma below_some_level `{lem : ExcludedMiddle} `{ua : Univalence}
    (l x0 : R) (P : R -> Type) (hP : forall x, IsHProp (P x))
  (h : forall n x, l ≤ x -> x ≤ x0 + INR n -> P x) (x : R) (hx : l ≤ x) : P x.
Proof.
  refine (Trunc_rec _ (archimedes (x - x0))). intros [n hn].
  exact (h n x hx ltac:(linarith)).
Qed.

(** The sum [Σ a i b i^p Q] is [Q]. *)
Lemma ab_sum_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (k : nat) (a b : nat -> R) (p : R) (hp : ab_sum k a b p = 1) (Q : R)
  : sum_range (fun i => a i * Rpower (b i) p * Q) k = Q.
Proof.
  rewrite <- sum_range_mult_r. change (ab_sum k a b p * Q = Q). rewrite hp. exact (Rmult_1_l Q).
Qed.
