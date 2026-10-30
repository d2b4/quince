(** The Akra–Bazzi theorem over the reals, Leighton's Theorem 1. Take
    [k] terms with [a i > 0] and [0 < b i < 1], the exponent [p] with
    [Σ_{i<k} a i b i^p = 1], and [g ≥ 0] of polynomial growth for
    every [b i]. Let [T] lie between positive constants on [[1, x₀]],
    where [x₀ ≥ 1], [b i x₀ ≥ 1] and [(1 - b i) x₀ ≥ 1], and satisfy
    [T x = Σ_{i<k} a i T (b i x) + g x] for [x > x₀]. With
    [G x = ∫₁ˣ g(u) / u^(p+1) du], there are [c₅, c₆ > 0] with
    [c₅ x^p (1 + G x) ≤ T x ≤ c₆ x^p (1 + G x)] for every [x ≥ 1], and
    so [T (n) = Θ(n^p (1 + G n))] along the naturals.

    The proof is Leighton's induction over the intervals
    [(x₀ + j - 1, x₀ + j]], here an induction on [n] for the [x] with
    [x ≤ x₀ + n]: for [x > x₀] every [b i x] lies in [[1, x - 1]].
    The step writes [(b i x)^p (1 + G (b i x))] as
    [b i^p (x^p (1 + G x) - x^p ∫_{b i x}^x)], bounds the last integral
    by Lemma 1 ([Complexity/LeightonLemma]), and sums with
    [Σ a i b i^p = 1]; [c₅ ≤ 1 / c₄] and [c₆ ≥ 1 / c₃] absorb [g x].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Theorem 1,
    page 2, and its proof, page 4, read in the rendered pages. Here the
    indices run over [0, ..., k-1]; the integrability of
    [g(u) / u^(p+1)] on each [[1, x]] is a hypothesis, which the notes
    take for granted; [G] is any function equal to that integral; and
    [T]'s base case "[Θ(1)] on [[1, x₀]]" is the pair of constants
    [0 < m₀ ≤ T x ≤ M₀]. [p] is any real with [ab_sum k a b p = 1],
    which [Complexity/AkraBazziExponent] shows exists and is unique.

    Contents:
    1. The bound
    2. The integral [G]
    3. One step of the induction
    4. The induction
    5. The theorem

    Layer: Complexity.
    Dependencies: Complexity Asymptotic, AkraBazziExponent,
    LeightonLemma; Analysis Exp, Ln, Rpower, Integral, IntegralLinear,
    IntegralAdditive; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, MinMax, Archimedean, Abs; Hierarchy
    Operations, Notations, Monoid, Group, Ring, OrderedRing, RangeSum;
    HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core; Stdlib
    Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From Stdlib Require Import Setoid Morphisms Ring Field.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower Integral IntegralLinear IntegralAdditive.
From Quince.Complexity Require Import Asymptotic AkraBazziExponent LeightonLemma.

Local Open Scope hierarchy_scope.

(** * 1. The bound *)

(** The integrand [g(u) / u^(p+1)]. *)
Definition ab_integrand (g : R -> R) (p u : R) : R := g u / Rpower u (p + 1).

Example ab_integrand_unfold (g : R -> R) (p u : R)
  : ab_integrand g p u = g u * / exp ((p + 1) * ln u) := idpath.

(** [x^p (1 + G x)]. *)
Definition ab_bound (p : R) (G : R -> R) (x : R) : R := Rpower x p * (1 + G x).

Example ab_bound_one (p : R) (G : R -> R) : ab_bound p G 1 = 1 + G 1.
Proof. unfold ab_bound. rewrite Rpower_base_1. ring_paths. Qed.

(** For [1 ≤ x ≤ y], [x^q] lies between [min (1, y^q)] and [max (1, y^q)]. *)
Lemma Rpower_between (x y q : R) (h1 : 1 ≤ x) (h2 : x ≤ y)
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
  Context (p : R) (g G : R -> R) (hg0 : forall x, 1 ≤ x -> 0 ≤ g x)
    (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
    (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h).

  Local Notation F := (ab_integrand g p).

  Lemma ab_integral_nonneg (x y : R) (h : Riemann_integrable F x y) (hx : 1 ≤ x)
    : 0 ≤ RiemannInt F x y h.
  Proof.
    pose proof (integrable_le _ _ _ h) as hxy.
    pose proof (RiemannInt_le _ _ _ _ (Riemann_integrable_const 0 x y hxy) h
      (fun u hl _ => Rmult_le_pos _ _ (hg0 u ltac:(linarith))
                       (Rlt_le_incl _ _ (Rinv_pos _ (Rpower_pos _ _))))) as e.
    rewrite RiemannInt_const in e. linarith.
  Qed.

  Lemma ab_G_nonneg (x : R) (hx : 1 ≤ x) : 0 ≤ G x.
  Proof. rewrite (hG x (hint x hx)). exact (ab_integral_nonneg 1 x _ (Rle_refl 1)). Qed.

  (** [G x = G y + ∫_y^x] for [1 ≤ y ≤ x]. *)
  Lemma ab_G_split (x y : R) (hy : 1 ≤ y) (hyx : y ≤ x) (h : Riemann_integrable F y x)
    : G x = G y + RiemannInt F y x h.
  Proof.
    assert (hx : 1 ≤ x) by linarith.
    rewrite (hG x (hint x hx)), (hG y (hint y hy)).
    exact (RiemannInt_Chasles F 1 y x _ _ _)^.
  Qed.

  Lemma ab_G_le (x y : R) (hy : 1 ≤ y) (hyx : y ≤ x) : G y ≤ G x.
  Proof.
    assert (hx : 1 ≤ x) by linarith.
    pose proof (Riemann_integrable_sub_r F 1 x y hy hyx (hint x hx)) as h.
    rewrite (ab_G_split x y hy hyx h). pose proof (ab_integral_nonneg y x h hy). linarith.
  Qed.

  Lemma ab_bound_base (x0 x : R) (h1 : 1 ≤ x) (h2 : x ≤ x0)
    : prod (Rmin 1 (Rpower x0 p) ≤ ab_bound p G x)
        (ab_bound p G x ≤ Rmax 1 (Rpower x0 p) * (1 + G x0)).
  Proof.
    destruct (Rpower_between x x0 p h1 h2) as [l u].
    pose proof (Rpower_pos x p) as hP.
    pose proof (ab_G_nonneg x h1) as g1. pose proof (ab_G_le x0 x h1 h2) as g2.
    unfold ab_bound. split.
    - refine (Rle_trans _ _ _ l _).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) (ltac:(linarith) : 1 ≤ 1 + G x)).
      rewrite Rmult_1_r in X. exact X.
    - refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP)
               (ltac:(linarith) : 1 + G x ≤ 1 + G x0)) _).
      exact (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + G x0) u).
  Qed.

End Integral.

(** Every [x] lies below [x₀ + n] for some [n]; a bound that is a
    proposition may take that [n]. *)
Lemma below_some_level (l x0 : R) (P : R -> Type) (hP : forall x, IsHProp (P x))
  (h : forall n x, l ≤ x -> x ≤ x0 + INR n -> P x) (x : R) (hx : l ≤ x) : P x.
Proof.
  refine (Trunc_rec _ (archimedes (x - x0))). intros [n hn].
  exact (h n x hx ltac:(linarith)).
Qed.

Section AkraBazzi.
  Context (k : nat) (a b : nat -> R) (p : R) (g T G : R -> R) (x0 c1 c2 m0 M0 : R)
    (ha : forall i, (i < k)%nat -> 0 < a i)
    (hb0 : forall i, (i < k)%nat -> 0 < b i) (hb1 : forall i, (i < k)%nat -> b i < 1)
    (hp : ab_sum k a b p = 1)
    (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g)
    (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
    (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
    (hx0 : 1 ≤ x0) (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
    (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0)
    (hm0 : 0 < m0) (hbase : forall x, 1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
    (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x)) k + g x).

  Local Notation F := (ab_integrand g p).

  (** * 3. One step of the induction *)

  (** For [x > x₀], [b i x] lies in [[1, x - 1]]. *)
  Lemma step_range (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    : prod (1 ≤ b i * x) (b i * x ≤ x - 1).
  Proof.
    pose proof (hx0b i hi). pose proof (hx01 i hi).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (hb0 i hi)) (Rlt_le_incl _ _ hx)).
    assert (h1b : 0 ≤ 1 - b i) by (pose proof (hb1 i hi); linarith).
    pose proof (Rmult_le_compat_l _ _ _ h1b (Rlt_le_incl _ _ hx)).
    assert (e : (1 - b i) * x = x - b i * x) by ring_paths.
    split; linarith.
  Qed.

  (** [(b i x)^p (1 + G (b i x)) = b i^p (x^p (1 + G x) - x^p ∫_{b i x}^x)]. *)
  Lemma ab_bound_shift (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    (h : Riemann_integrable F (b i * x) x)
    : ab_bound p G (b i * x)
      = Rpower (b i) p * (ab_bound p G x - Rpower x p * RiemannInt F (b i * x) x h).
  Proof.
    destruct (step_range x hx i hi) as [r1 r2].
    unfold ab_bound.
    rewrite (Rpower_mult_base (b i) x p (hb0 i hi) ltac:(linarith)),
      (ab_G_split p g G hint hG x (b i * x) r1 ltac:(linarith) h).
    ring_paths.
  Qed.

  (** The sum [Σ a i b i^p Q] is [Q]. *)
  Lemma ab_sum_scale (Q : R) : sum_range (fun i => a i * Rpower (b i) p * Q) k = Q.
  Proof.
    rewrite <- sum_range_mult_r. change (ab_sum k a b p * Q = Q). rewrite hp. exact (Rmult_1_l Q).
  Qed.

  (** The upper half of Lemma 1, with [c₅ c₄ ≤ 1], carries the lower
      bound from every [b i x] to [x]. *)
  Lemma lower_step (c4 : R)
    (hL : forall i x (hi : (i < k)%nat) (hx : 1 ≤ x) (pr : Riemann_integrable F (b i * x) x),
      Rpower x p * RiemannInt _ _ _ pr ≤ c4 * g x)
    (c5 : R) (h5 : 0 ≤ c5) (h54 : c5 * c4 ≤ 1) (x : R) (hx : x0 < x)
    (IH : forall i, (i < k)%nat -> c5 * ab_bound p G (b i * x) ≤ T (b i * x))
    : c5 * ab_bound p G x ≤ T x.
  Proof.
    assert (hx1 : 1 ≤ x) by linarith.
    pose proof (hg0 x hx1) as hgx.
    rewrite (hrec x hx).
    assert (term : forall i, (i < k)%nat
      -> a i * Rpower (b i) p * (c5 * ab_bound p G x - g x) ≤ a i * T (b i * x)).
    { intros i hi. destruct (step_range x hx i hi) as [r1 r2].
      pose proof (Riemann_integrable_sub_r F 1 x (b i * x) r1 ltac:(linarith) (hint x hx1)) as pr.
      pose proof (hL i x hi hx1 pr) as up.
      pose proof (IH i hi) as ih. rewrite (ab_bound_shift x hx i hi pr) in ih.
      pose proof (Rmult_le_compat_l _ _ _ h5 up) as f1.
      pose proof (Rmult_le_compat_r _ _ _ hgx h54) as f2.
      assert (e : c5 * (c4 * g x) = c5 * c4 * g x) by ring_paths.
      assert (q : c5 * ab_bound p G x - g x
                  ≤ c5 * (ab_bound p G x - Rpower x p * RiemannInt F (b i * x) x pr)).
      { assert (e2 : c5 * (ab_bound p G x - Rpower x p * RiemannInt F (b i * x) x pr)
                    = c5 * ab_bound p G x - c5 * (Rpower x p * RiemannInt F (b i * x) x pr))
          by ring_paths.
        rewrite Rmult_1_l in f2. linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (b i) p)) q) as f3.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) f3) as f4.
      refine (Rle_trans _ _ _ (Rle_trans _ _ _ (Rle_of_eq _ _ _) f4) _).
      - ring_paths.
      - refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) (Rle_trans _ _ _ (Rle_of_eq _ _ _) ih)).
        ring_paths. }
    pose proof (sum_range_le _ _ k term) as s. rewrite ab_sum_scale in s.
    linarith.
  Qed.

  (** The lower half of Lemma 1, with [c₆ c₃ ≥ 1], carries the upper
      bound. *)
  Lemma upper_step (c3 : R)
    (hL : forall i x (hi : (i < k)%nat) (hx : 1 ≤ x) (pr : Riemann_integrable F (b i * x) x),
      c3 * g x ≤ Rpower x p * RiemannInt _ _ _ pr)
    (c6 : R) (h6 : 0 ≤ c6) (h63 : 1 ≤ c6 * c3) (x : R) (hx : x0 < x)
    (IH : forall i, (i < k)%nat -> T (b i * x) ≤ c6 * ab_bound p G (b i * x))
    : T x ≤ c6 * ab_bound p G x.
  Proof.
    assert (hx1 : 1 ≤ x) by linarith.
    pose proof (hg0 x hx1) as hgx.
    rewrite (hrec x hx).
    assert (term : forall i, (i < k)%nat
      -> a i * T (b i * x) ≤ a i * Rpower (b i) p * (c6 * ab_bound p G x - g x)).
    { intros i hi. destruct (step_range x hx i hi) as [r1 r2].
      pose proof (Riemann_integrable_sub_r F 1 x (b i * x) r1 ltac:(linarith) (hint x hx1)) as pr.
      pose proof (hL i x hi hx1 pr) as lo.
      pose proof (IH i hi) as ih. rewrite (ab_bound_shift x hx i hi pr) in ih.
      pose proof (Rmult_le_compat_l _ _ _ h6 lo) as f1.
      pose proof (Rmult_le_compat_r _ _ _ hgx h63) as f2.
      assert (e : c6 * (c3 * g x) = c6 * c3 * g x) by ring_paths.
      assert (q : c6 * (ab_bound p G x - Rpower x p * RiemannInt F (b i * x) x pr)
                  ≤ c6 * ab_bound p G x - g x).
      { assert (e2 : c6 * (ab_bound p G x - Rpower x p * RiemannInt F (b i * x) x pr)
                    = c6 * ab_bound p G x - c6 * (Rpower x p * RiemannInt F (b i * x) x pr))
          by ring_paths.
        rewrite Rmult_1_l in f2. linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (b i) p)) q) as f3.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) f3) as f4.
      refine (Rle_trans _ _ _ _ (Rle_trans _ _ _ f4 (Rle_of_eq _ _ _))).
      - refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) (Rle_trans _ _ _ ih (Rle_of_eq _ _ _))).
        ring_paths.
      - ring_paths. }
    pose proof (sum_range_le _ _ k term) as s. rewrite ab_sum_scale in s.
    linarith.
  Qed.

  (** * 4. The induction *)

  Lemma lower_all (c4 : R)
    (hL : forall i x (hi : (i < k)%nat) (hx : 1 ≤ x) (pr : Riemann_integrable F (b i * x) x),
      Rpower x p * RiemannInt _ _ _ pr ≤ c4 * g x)
    (c5 : R) (h5 : 0 ≤ c5) (h54 : c5 * c4 ≤ 1)
    (hb : forall x, 1 ≤ x -> x ≤ x0 -> c5 * ab_bound p G x ≤ T x)
    (x : R) (hx : 1 ≤ x) : c5 * ab_bound p G x ≤ T x.
  Proof.
    refine (below_some_level 1 x0 (fun y => c5 * ab_bound p G y ≤ T y) _ _ x hx). clear x hx.
    intro n; induction n as [|n IH]; intros x h1 h2;
      (destruct (Rle_lt_dec x x0) as [l | l]; [exact (hb x h1 l) |]).
    - cbn [INR] in h2. linarith.
    - refine (lower_step c4 hL c5 h5 h54 x l (fun i hi => _)).
      destruct (step_range x l i hi) as [r1 r2].
      refine (IH _ r1 _). cbn [INR] in h2. linarith.
  Qed.

  Lemma upper_all (c3 : R)
    (hL : forall i x (hi : (i < k)%nat) (hx : 1 ≤ x) (pr : Riemann_integrable F (b i * x) x),
      c3 * g x ≤ Rpower x p * RiemannInt _ _ _ pr)
    (c6 : R) (h6 : 0 ≤ c6) (h63 : 1 ≤ c6 * c3)
    (hb : forall x, 1 ≤ x -> x ≤ x0 -> T x ≤ c6 * ab_bound p G x)
    (x : R) (hx : 1 ≤ x) : T x ≤ c6 * ab_bound p G x.
  Proof.
    refine (below_some_level 1 x0 (fun y => T y ≤ c6 * ab_bound p G y) _ _ x hx). clear x hx.
    intro n; induction n as [|n IH]; intros x h1 h2;
      (destruct (Rle_lt_dec x x0) as [l | l]; [exact (hb x h1 l) |]).
    - cbn [INR] in h2. linarith.
    - refine (upper_step c3 hL c6 h6 h63 x l (fun i hi => _)).
      destruct (step_range x l i hi) as [r1 r2].
      refine (IH _ r1 _). cbn [INR] in h2. linarith.
  Qed.

  (** * 5. The theorem *)

  (** Leighton's Theorem 1: [T x] between positive multiples of
      [x^p (1 + G x)] for every [x ≥ 1]. *)
  Theorem akra_bazzi_bounds
    : {c5 : R & {c6 : R & prod (prod (0 < c5) (0 < c6))
        (forall x, 1 ≤ x -> prod (c5 * ab_bound p G x ≤ T x) (T x ≤ c6 * ab_bound p G x))}}.
  Proof.
    destruct (leighton_lemma1_uniform k b p c1 c2 g hb0 hb1 hc1 hc2 hg0 hg)
      as [c3 [c4 [[hc3 hc4] hL]]].
    pose proof (ab_G_nonneg p g G hg0 hint hG x0 hx0) as hG0.
    assert (hBu : 0 < Rmax 1 (Rpower x0 p) * (1 + G x0))
      by exact (Rmult_lt_0_compat _ _ (Rmax_1_Rpower_pos _ _) (ltac:(linarith) : 0 < 1 + G x0)).
    pose proof (Rmin_1_Rpower_pos x0 p) as hBl.
    pose proof (hbase x0 hx0 (Rle_refl _)) as [t1 t2].
    pose (c5 := Rmin (/ c4) (m0 / (Rmax 1 (Rpower x0 p) * (1 + G x0)))).
    pose (c6 := Rmax (/ c3) (M0 / Rmin 1 (Rpower x0 p))).
    assert (h5 : 0 < c5)
      by exact (Rmin_case (fun t => 0 < t) _ _ (Rinv_pos _ hc4) (Rdiv_pos _ _ hm0 hBu)).
    assert (h6 : 0 < c6) by exact (Rlt_le_trans _ _ _ (Rinv_pos _ hc3) (Rmax_l _ _)).
    assert (h54 : c5 * c4 ≤ 1).
    { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc4) (Rmin_l _ _))
               (Rle_of_eq _ _ _)).
      field_lra. }
    assert (h63 : 1 ≤ c6 * c3).
    { refine (Rle_trans _ _ _ (Rle_of_eq _ _ _)
               (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc3) (Rmax_l _ _))).
      field_lra. }
    exists c5, c6. refine ((h5, h6), fun x hx => (_, _)).
    - refine (lower_all c4 (fun i y hi hy pr => snd (hL i y hi hy pr)) c5
               (Rlt_le_incl _ _ h5) h54 (fun y h1 h2 => _) x hx).
      destruct (ab_bound_base p g G hg0 hint hG x0 y h1 h2) as [_ u].
      destruct (hbase y h1 h2) as [l _].
      refine (Rle_trans _ _ _ _ l).
      refine (Rle_trans _ ((m0 / (Rmax 1 (Rpower x0 p) * (1 + G x0)))
                          * (Rmax 1 (Rpower x0 p) * (1 + G x0))) _ _ (Rle_of_eq _ _ _)).
      + refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ (Rmin_r _ _)) _).
        * pose proof (Rpower_pos y p). pose proof (ab_G_nonneg p g G hg0 hint hG y h1).
          unfold ab_bound.
          exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ Rpower y p) (ltac:(linarith) : 0 ≤ 1 + G y)).
        * exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hm0 hBu)) u).
      + field_paths. split; apply Rlt_Req_neq'; [exact (ltac:(linarith) : 0 < 1 + G x0) | exact (Rmax_1_Rpower_pos _ _)].
    - refine (upper_all c3 (fun i y hi hy pr => fst (hL i y hi hy pr)) c6
               (Rlt_le_incl _ _ h6) h63 (fun y h1 h2 => _) x hx).
      destruct (ab_bound_base p g G hg0 hint hG x0 y h1 h2) as [l _].
      destruct (hbase y h1 h2) as [_ u].
      assert (hM0 : 0 ≤ M0 / Rmin 1 (Rpower x0 p))
        by exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ M0) (Rlt_le_incl _ _ (Rinv_pos _ hBl))).
      refine (Rle_trans _ _ _ u _).
      refine (Rle_trans _ ((M0 / Rmin 1 (Rpower x0 p)) * Rmin 1 (Rpower x0 p)) _
               (Rle_of_eq _ _ _) _).
      + field_paths. exact (Rlt_Req_neq' _ hBl).
      + refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hM0 l) _).
        refine (Rmult_le_compat_r _ _ _ _ (Rmax_r _ _)).
        exact (Rle_trans _ _ _ (Rlt_le_incl _ _ hBl) l).
  Qed.

  (** Along the naturals, [T n = Θ(n^p (1 + G n))] in the notation of
      [Complexity/Asymptotic]. *)
  Corollary akra_bazzi_theta
    : big_theta (fun n => T (INR n)) (fun n => ab_bound p G (INR n)).
  Proof.
    destruct akra_bazzi_bounds as [c5 [c6 [[h5 h6] hB]]].
    assert (pos : forall n, (1 <= n)%nat
      -> prod (1 ≤ INR n) (prod (0 < ab_bound p G (INR n)) (0 < T (INR n)))).
    { intros n hn. pose proof (INR_le _ _ hn) as h1. cbn [INR] in h1.
      assert (hn1 : 1 ≤ INR n) by linarith.
      pose proof (ab_G_nonneg p g G hg0 hint hG _ hn1).
      assert (hb : 0 < ab_bound p G (INR n))
        by exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (ltac:(linarith) : 0 < 1 + G (INR n))).
      pose proof (Rmult_lt_0_compat _ _ h5 hb). pose proof (fst (hB _ hn1)).
      exact (hn1, (hb, (ltac:(linarith) : 0 < T (INR n)))). }
    split.
    - refine (big_o_intro _ _ c6 1 (fun n hn => _)).
      destruct (pos n hn) as [hn1 [hb ht]].
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ hb)), (Rabs_pos_eq _ (Rlt_le_incl _ _ ht)).
      exact (snd (hB _ hn1)).
    - refine (big_o_intro _ _ (/ c5) 1 (fun n hn => _)).
      destruct (pos n hn) as [hn1 [hb ht]].
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ hb)), (Rabs_pos_eq _ (Rlt_le_incl _ _ ht)).
      refine (Rle_trans _ (/ c5 * (c5 * ab_bound p G (INR n))) _ (Rle_of_eq _ _ _) _).
      + field_lra.
      + exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ h5)) (fst (hB _ hn1))).
  Qed.

End AkraBazzi.
