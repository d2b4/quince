(** The Akra–Bazzi theorem with perturbed arguments, Leighton's
    Lemma 2 and Theorem 2, from conditions on [x₀]. Take [k] terms with
    [a i > 0], the exponent [p] with [Σ_{i<k} a i b i^p = 1], and
    [T x = Σ_{i<k} a i T (b i x + h i x) + g x] for [x > x₀], where
    every argument [y = b i x + h i x] lies in [[β x, β' x]] with
    [0 < β ≤ β' < 1], and [g ≥ 0] meets Leighton's condition 3:
    [c₁ g x ≤ g u ≤ c₂ g x] for [u ∈ [b i x + h i x, x]], [x > x₀]. With
    [G x = ∫₁ˣ g(u) / u^(p+1) du] and [T] between positive constants on
    [[x₁, x₀]], where [1 ≤ x₁ ≤ β x₀] and [(1 - β') x₀ ≥ 1]: if a
    correction [φ] with [0 ≤ φ ≤ 1/2] on [[x₁, ∞)] satisfies, for
    [x > x₀] and [i < k],
    [b i^p x^p (1 + φ x) ≤ y^p (1 + φ y)] and
    [y^p (1 - φ y) ≤ b i^p x^p (1 - φ x)],
    then [c₅ x^p (1 + G x) ≤ T x ≤ c₆ x^p (1 + G x)] for every
    [x ≥ x₁], and [T (n) = Θ(n^p (1 + G n))] along the naturals.

    Lemma 2 ([leighton_lemma2]) is Lemma 1 on the window [[y, x]]: the
    integrand is bounded as on [[β x, x]], and the window's length lies
    between [(1 - β') x] and [(1 - β) x]. The theorem is Leighton's
    induction with his stronger hypotheses
    [c₅ x^p (1 + φ x) (1 + G x) ≤ T x] and
    [T x ≤ c₆ x^p (1 - φ x) (1 + G x)]: the step writes
    [y^p (1 ± φ y) (1 + G y)] against [b i^p x^p (1 ± φ x)] times
    [1 + G x - ∫_y^x], bounds the integral by Lemma 2, and sums with
    [Σ a i b i^p = 1]; [2 c₅ c₄ ≤ 1] and [c₆ c₃ ≥ 2] absorb [g x], as
    [1 + φ ≤ 3/2] and [1 - φ ≥ 1/2].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Section 3:
    Equation 2 and its conditions 1-4, page 5, Lemma 2 and Theorem 2,
    page 6, and the proof, pages 6-7, read in the rendered pages. The
    notes take [φ = 1 / log^(ε/2) x] and conditions 4(a)-(d) on [x₀];
    here [φ] is any function and the two conditions it must meet are
    hypotheses, in the form the induction uses. That form departs from
    4(a) and 4(b) in two ways. The notes bound [(b i x + h i x)^p] below
    by [b i^p x^p (1 - 1 / (b i log^(1+ε) x))^p], which holds for
    [p ≥ 0] only; and their stronger hypotheses cannot hold near
    [x = 1], where [1 / log^(ε/2) x] is unbounded, so the induction
    starts at [x₁], where [φ ≤ 1/2] (their 4(c) and 4(d)), and every
    argument must land at or above [x₁]. The window [[β x, β' x]]
    replaces the bound on [h i]; condition 3 is needed for [x > x₀]
    only. Indices run
    over [0, ..., k-1]; the integrability of [g(u) / u^(p+1)] on each
    [[1, x]] is a hypothesis, as in [Complexity/AkraBazzi]. That [φ]
    exists for [|h i x| ≤ x / ln^(1+ε) x] is section 18's
    Recurrences (c4b).

    Contents:
    1. Lemma 2
    2. One step of the induction
    3. The induction
    4. The theorem

    Layer: Complexity.
    Dependencies: Complexity Asymptotic, AkraBazziExponent,
    LeightonLemma, AkraBazzi; Analysis Exp, Ln, Rpower, Integral,
    IntegralLinear, IntegralAdditive; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, MinMax, Archimedean, Abs;
    Hierarchy Operations, Notations, Monoid, Group, Ring, OrderedRing,
    RangeSum; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core;
    Stdlib Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From Stdlib Require Import Setoid Morphisms Ring Field.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower Integral IntegralLinear IntegralAdditive.
From Quince.Complexity Require Import Asymptotic AkraBazziExponent LeightonLemma AkraBazzi.

Local Open Scope hierarchy_scope.

(** * 1. Lemma 2 *)

(** Leighton's Lemma 2 for one window [[y, x]] with [β x ≤ y ≤ β' x],
    with its explicit constants. *)
Theorem leighton_lemma2 (g : R -> R) (beta beta' p c1 c2 x y : R) (hb : 0 < beta)
  (hc1 : 0 ≤ c1) (hgx : 0 ≤ g x)
  (hg : forall u, y ≤ u -> u ≤ x -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x)) (hx : 1 ≤ x)
  (hl : beta * x ≤ y) (hr : y ≤ beta' * x) (hyx : y ≤ x)
  (pr : Riemann_integrable (fun u => g u / Rpower u (p + 1)) y x)
  : prod ((1 - beta') * c1 / Rmax 1 (Rpower beta (p + 1)) * g x ≤ Rpower x p * RiemannInt _ _ _ pr)
      (Rpower x p * RiemannInt _ _ _ pr ≤ leighton_c4 beta p c2 * g x).
Proof.
  assert (hx0 : 0 < x) by linarith.
  pose proof (Rpower_pos x p) as hP.
  pose proof (Rpower_pos x (p + 1)) as hX.
  pose proof (Rmin_1_Rpower_pos beta (p + 1)) as hm.
  pose proof (Rmax_1_Rpower_pos beta (p + 1)) as hM.
  destruct (RiemannInt_bounds _ _ _ _ _ pr
    (fun u hl' hr' => fst (integrand_window_at g beta p c1 c2 x u hb hx hc1 hgx
                             (fst (hg u hl' hr')) (snd (hg u hl' hr'))
                             (Rle_trans _ _ _ hl hl') hr'))
    (fun u hl' hr' => snd (integrand_window_at g beta p c1 c2 x u hb hx hc1 hgx
                             (fst (hg u hl' hr')) (snd (hg u hl' hr'))
                             (Rle_trans _ _ _ hl hl') hr'))) as [lo hi].
  assert (hbx : beta * x ≤ x) by linarith.
  pose proof (snd (hg x hyx (Rle_refl x))) as hc2g.
  pose proof (Rmult_le_pos _ _ hc1 hgx) as hcg.
  assert (hcg2 : 0 ≤ c2 * g x) by linarith.
  assert (w1 : (1 - beta') * x ≤ x - y)
    by (assert (e : (1 - beta') * x = x - beta' * x) by ring_paths; linarith).
  assert (w2 : x - y ≤ (1 - beta) * x)
    by (assert (e : (1 - beta) * x = x - beta * x) by ring_paths; linarith).
  pose proof (Rmult_lt_0_compat _ _ hX hM) as hXM.
  pose proof (Rmult_lt_0_compat _ _ hX hm) as hXm.
  pose proof (Rmult_le_compat_l _ _ _
    (Rmult_le_pos _ _ hcg (Rlt_le_incl _ _ (Rinv_pos _ hXM))) w1) as k1.
  pose proof (Rmult_le_compat_l _ _ _
    (Rmult_le_pos _ _ hcg2 (Rlt_le_incl _ _ (Rinv_pos _ hXm))) w2) as k2.
  change (x - y) with (x + - y) in k1, k2.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) (Rle_trans _ _ _ k1 lo)) as lo'.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) (Rle_trans _ _ _ hi k2)) as hi'.
  rewrite (Rpower_plus p 1 x), (Rpower_1 x hx0) in lo', hi'.
  unfold leighton_c4.
  split.
  - refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) lo'). field_lra.
  - refine (Rle_trans _ _ _ hi' (Rle_of_eq _ _ _)). field_lra.
Qed.

Section Perturbed.
  Context (k : nat) (a b : nat -> R) (h : nat -> R -> R) (p : R) (g T G phi : R -> R)
    (x0 x1 beta beta' c1 c2 m0 M0 : R)
    (ha : forall i, (i < k)%nat -> 0 < a i)
    (hp : ab_sum k a b p = 1)
    (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hbeta : 0 < beta) (hbb : beta ≤ beta') (hbeta' : beta' < 1)
    (hg : forall x i u, x0 < x -> (i < k)%nat -> b i * x + h i x ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
    (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
    (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
    (hx1 : 1 ≤ x1) (hx1b : x1 ≤ beta * x0) (hx01 : 1 ≤ (1 - beta') * x0)
    (hwin : forall x i, x0 < x -> (i < k)%nat
      -> prod (beta * x ≤ b i * x + h i x) (b i * x + h i x ≤ beta' * x))
    (hphi : forall x, x1 ≤ x -> prod (0 ≤ phi x) (phi x ≤ 1 / 2))
    (h4a : forall x i, x0 < x -> (i < k)%nat
      -> Rpower (b i) p * Rpower x p * (1 + phi x)
         ≤ Rpower (b i * x + h i x) p * (1 + phi (b i * x + h i x)))
    (h4b : forall x i, x0 < x -> (i < k)%nat
      -> Rpower (b i * x + h i x) p * (1 - phi (b i * x + h i x))
         ≤ Rpower (b i) p * Rpower x p * (1 - phi x))
    (hm0 : 0 < m0) (hbase : forall x, x1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
    (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x + h i x)) k + g x).

  Local Notation F := (ab_integrand g p).
  Local Notation y i x := (b i * x + h i x).

  (** * 2. One step of the induction *)

  (** For [x > x₀], every argument lies in [[x₁, x - 1]]. *)
  Lemma perturbed_range (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    : prod (x1 ≤ y i x) (y i x ≤ x - 1).
  Proof.
    destruct (hwin x i hx hi) as [w1 w2].
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hbeta) (Rlt_le_incl _ _ hx)).
    assert (h1b : 0 ≤ 1 - beta') by linarith.
    pose proof (Rmult_le_compat_l _ _ _ h1b (Rlt_le_incl _ _ hx)).
    assert (e : (1 - beta') * x = x - beta' * x) by ring_paths.
    split; linarith.
  Qed.

  (** [x₁ ≤ β x₀ < x₀] and [x₀ ≥ 1]. *)
  Lemma perturbed_x0 : prod (1 ≤ x0) (x1 ≤ x0).
  Proof.
    assert (h1b : 0 ≤ 1 - beta') by linarith.
    destruct (Rle_lt_dec x0 0) as [l | l].
    - pose proof (Rmult_le_compat_l _ _ _ h1b l) as e.
      assert (z : (1 - beta') * 0 = 0) by ring_paths. linarith.
    - pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ l) hbb).
      pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ beta') (Rlt_le_incl _ _ l)).
      assert (e : (1 - beta') * x0 = x0 - beta' * x0) by ring_paths.
      split; linarith.
  Qed.

  (** [x^p (1 + G y) = x^p (1 + G x) - x^p ∫_y^x] for an argument [y]. *)
  Lemma perturbed_shift (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    (pr : Riemann_integrable F (y i x) x)
    : Rpower x p * (1 + G (y i x)) = ab_bound p G x - Rpower x p * RiemannInt F (y i x) x pr.
  Proof.
    destruct (perturbed_range x hx i hi) as [r1 r2].
    unfold ab_bound.
    rewrite (ab_G_split p g G hint hG x (y i x) ltac:(linarith) ltac:(linarith) pr).
    ring_paths.
  Qed.

  (** Lemma 2 at an argument, with the constants of [leighton_lemma2]. *)
  Lemma perturbed_lemma2 (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    (pr : Riemann_integrable F (y i x) x)
    : prod ((1 - beta') * c1 / Rmax 1 (Rpower beta (p + 1)) * g x
             ≤ Rpower x p * RiemannInt F (y i x) x pr)
        (Rpower x p * RiemannInt F (y i x) x pr ≤ leighton_c4 beta p c2 * g x).
  Proof.
    destruct (perturbed_range x hx i hi) as [r1 r2].
    destruct (hwin x i hx hi) as [w1 w2].
    assert (hx1' : 1 ≤ x) by linarith.
    exact (leighton_lemma2 g beta beta' p c1 c2 x (y i x) hbeta (Rlt_le_incl _ _ hc1)
             (hg0 x hx1') (fun u => hg x i u hx hi) hx1' w1 w2 ltac:(linarith) pr).
  Qed.

  (** The upper half of Lemma 2, with [2 c₅ c₄ ≤ 1], carries
      [c₅ x^p (1 + φ x) (1 + G x) ≤ T x] from every argument to [x]. *)
  Lemma perturbed_lower_step (c4 : R)
    (hL : forall i x (hx : x0 < x) (hi : (i < k)%nat) (pr : Riemann_integrable F (y i x) x),
      Rpower x p * RiemannInt F (y i x) x pr ≤ c4 * g x)
    (h4 : 0 ≤ c4) (c5 : R) (h5 : 0 ≤ c5) (h54 : 2 * (c5 * c4) ≤ 1) (x : R) (hx : x0 < x)
    (IH : forall i, (i < k)%nat
      -> c5 * (1 + phi (y i x)) * ab_bound p G (y i x) ≤ T (y i x))
    : c5 * (1 + phi x) * ab_bound p G x ≤ T x.
  Proof.
    destruct perturbed_x0 as [x01 x10].
    assert (hx1' : 1 ≤ x) by linarith.
    destruct (hphi x ltac:(linarith)) as [f0 f1].
    pose proof (hg0 x hx1') as hgx.
    rewrite (hrec x hx).
    assert (hA : 0 ≤ c5 * (1 + phi x))
      by exact (Rmult_le_pos _ _ h5 (ltac:(linarith) : 0 ≤ 1 + phi x)).
    assert (hAc : c5 * (1 + phi x) * c4 ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ h5 h4)
        (ltac:(linarith) : 1 + phi x ≤ 3 / 2)) as n.
      assert (e : c5 * (1 + phi x) * c4 = c5 * c4 * (1 + phi x)) by ring_paths.
      assert (e2 : c5 * c4 * (3 / 2) = 3 / 2 * (c5 * c4)) by ring_paths.
      linarith. }
    assert (term : forall i, (i < k)%nat
      -> a i * Rpower (b i) p * (c5 * (1 + phi x) * ab_bound p G x - g x) ≤ a i * T (y i x)).
    { intros i hi. destruct (perturbed_range x hx i hi) as [r1 r2].
      pose proof (Riemann_integrable_sub_r F 1 x (y i x) ltac:(linarith) ltac:(linarith)
        (hint x hx1')) as pr.
      pose proof (Rmult_le_compat_l _ _ _ hA (hL i x hx hi pr)) as n1.
      pose proof (Rmult_le_compat_r _ _ _ hgx hAc) as n2.
      assert (e1 : c5 * (1 + phi x) * (c4 * g x) = c5 * (1 + phi x) * c4 * g x) by ring_paths.
      assert (q : c5 * (1 + phi x) * ab_bound p G x - g x
                  ≤ c5 * (1 + phi x) * (Rpower x p * (1 + G (y i x)))).
      { rewrite (perturbed_shift x hx i hi pr).
        assert (e2 : c5 * (1 + phi x) * (ab_bound p G x - Rpower x p * RiemannInt F (y i x) x pr)
                    = c5 * (1 + phi x) * ab_bound p G x
                      - c5 * (1 + phi x) * (Rpower x p * RiemannInt F (y i x) x pr))
          by ring_paths.
        rewrite Rmult_1_l in n2. linarith. }
      pose proof (ab_G_nonneg p g G hg0 hint hG (y i x) ltac:(linarith)) as gy.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + G (y i x))
        (h4a x i hx hi)) as k1.
      pose proof (Rmult_le_compat_l _ _ _ h5 k1) as k2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (b i) p)) q) as k3.
      pose proof (IH i hi) as ih. unfold ab_bound in ih.
      assert (k4 : Rpower (b i) p * (c5 * (1 + phi x) * ab_bound p G x - g x) ≤ T (y i x)).
      { refine (Rle_trans _ _ _ k3 (Rle_trans _ _ _ (Rle_of_eq _ _ _)
          (Rle_trans _ _ _ k2 (Rle_trans _ _ _ (Rle_of_eq _ _ _) ih)))); ring_paths. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) k4) as k5.
      refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) k5). ring_paths. }
    pose proof (sum_range_le _ _ k term) as s. rewrite ab_sum_scale in s; [|exact hp].
    linarith.
  Qed.

  (** The lower half of Lemma 2, with [c₆ c₃ ≥ 2], carries
      [T x ≤ c₆ x^p (1 - φ x) (1 + G x)]. *)
  Lemma perturbed_upper_step (c3 : R)
    (hL : forall i x (hx : x0 < x) (hi : (i < k)%nat) (pr : Riemann_integrable F (y i x) x),
      c3 * g x ≤ Rpower x p * RiemannInt F (y i x) x pr)
    (c6 : R) (h6 : 0 ≤ c6) (h63 : 2 ≤ c6 * c3) (x : R) (hx : x0 < x)
    (IH : forall i, (i < k)%nat
      -> T (y i x) ≤ c6 * (1 - phi (y i x)) * ab_bound p G (y i x))
    : T x ≤ c6 * (1 - phi x) * ab_bound p G x.
  Proof.
    destruct perturbed_x0 as [x01 x10].
    assert (hx1' : 1 ≤ x) by linarith.
    destruct (hphi x ltac:(linarith)) as [f0 f1].
    pose proof (hg0 x hx1') as hgx.
    rewrite (hrec x hx).
    assert (hA : 0 ≤ c6 * (1 - phi x))
      by exact (Rmult_le_pos _ _ h6 (ltac:(linarith) : 0 ≤ 1 - phi x)).
    assert (hAc : 1 ≤ c6 * (1 - phi x) * c3).
    { pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ c6 * c3)
        (ltac:(linarith) : 1 / 2 ≤ 1 - phi x)) as n.
      assert (e : c6 * (1 - phi x) * c3 = c6 * c3 * (1 - phi x)) by ring_paths.
      assert (e2 : c6 * c3 * (1 / 2) = 1 / 2 * (c6 * c3)) by ring_paths.
      linarith. }
    assert (term : forall i, (i < k)%nat
      -> a i * T (y i x) ≤ a i * Rpower (b i) p * (c6 * (1 - phi x) * ab_bound p G x - g x)).
    { intros i hi. destruct (perturbed_range x hx i hi) as [r1 r2].
      pose proof (Riemann_integrable_sub_r F 1 x (y i x) ltac:(linarith) ltac:(linarith)
        (hint x hx1')) as pr.
      pose proof (Rmult_le_compat_l _ _ _ hA (hL i x hx hi pr)) as n1.
      pose proof (Rmult_le_compat_r _ _ _ hgx hAc) as n2.
      assert (e1 : c6 * (1 - phi x) * (c3 * g x) = c6 * (1 - phi x) * c3 * g x) by ring_paths.
      assert (q : c6 * (1 - phi x) * (Rpower x p * (1 + G (y i x)))
                  ≤ c6 * (1 - phi x) * ab_bound p G x - g x).
      { rewrite (perturbed_shift x hx i hi pr).
        assert (e2 : c6 * (1 - phi x) * (ab_bound p G x - Rpower x p * RiemannInt F (y i x) x pr)
                    = c6 * (1 - phi x) * ab_bound p G x
                      - c6 * (1 - phi x) * (Rpower x p * RiemannInt F (y i x) x pr))
          by ring_paths.
        rewrite Rmult_1_l in n2. linarith. }
      pose proof (ab_G_nonneg p g G hg0 hint hG (y i x) ltac:(linarith)) as gy.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + G (y i x))
        (h4b x i hx hi)) as k1.
      pose proof (Rmult_le_compat_l _ _ _ h6 k1) as k2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (b i) p)) q) as k3.
      pose proof (IH i hi) as ih. unfold ab_bound in ih.
      assert (k4 : T (y i x) ≤ Rpower (b i) p * (c6 * (1 - phi x) * ab_bound p G x - g x)).
      { refine (Rle_trans _ _ _ ih (Rle_trans _ _ _ (Rle_of_eq _ _ _)
          (Rle_trans _ _ _ k2 (Rle_trans _ _ _ (Rle_of_eq _ _ _) k3)))); ring_paths. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) k4) as k5.
      refine (Rle_trans _ _ _ k5 (Rle_of_eq _ _ _)). ring_paths. }
    pose proof (sum_range_le _ _ k term) as s. rewrite ab_sum_scale in s; [|exact hp].
    linarith.
  Qed.

  (** * 3. The induction *)

  Lemma perturbed_lower_all (c4 : R)
    (hL : forall i x (hx : x0 < x) (hi : (i < k)%nat) (pr : Riemann_integrable F (y i x) x),
      Rpower x p * RiemannInt F (y i x) x pr ≤ c4 * g x)
    (h4 : 0 ≤ c4) (c5 : R) (h5 : 0 ≤ c5) (h54 : 2 * (c5 * c4) ≤ 1)
    (hb : forall x, x1 ≤ x -> x ≤ x0 -> c5 * (1 + phi x) * ab_bound p G x ≤ T x)
    (x : R) (hx : x1 ≤ x) : c5 * (1 + phi x) * ab_bound p G x ≤ T x.
  Proof.
    refine (below_some_level x1 x0 (fun z => c5 * (1 + phi z) * ab_bound p G z ≤ T z) _ _ x hx).
    clear x hx.
    intro n; induction n as [|n IH]; intros x h1 h2;
      (destruct (Rle_lt_dec x x0) as [l | l]; [exact (hb x h1 l) |]).
    - cbn [INR] in h2. linarith.
    - refine (perturbed_lower_step c4 hL h4 c5 h5 h54 x l (fun i hi => _)).
      destruct (perturbed_range x l i hi) as [r1 r2].
      refine (IH _ r1 _). cbn [INR] in h2. linarith.
  Qed.

  Lemma perturbed_upper_all (c3 : R)
    (hL : forall i x (hx : x0 < x) (hi : (i < k)%nat) (pr : Riemann_integrable F (y i x) x),
      c3 * g x ≤ Rpower x p * RiemannInt F (y i x) x pr)
    (c6 : R) (h6 : 0 ≤ c6) (h63 : 2 ≤ c6 * c3)
    (hb : forall x, x1 ≤ x -> x ≤ x0 -> T x ≤ c6 * (1 - phi x) * ab_bound p G x)
    (x : R) (hx : x1 ≤ x) : T x ≤ c6 * (1 - phi x) * ab_bound p G x.
  Proof.
    refine (below_some_level x1 x0 (fun z => T z ≤ c6 * (1 - phi z) * ab_bound p G z) _ _ x hx).
    clear x hx.
    intro n; induction n as [|n IH]; intros x h1 h2;
      (destruct (Rle_lt_dec x x0) as [l | l]; [exact (hb x h1 l) |]).
    - cbn [INR] in h2. linarith.
    - refine (perturbed_upper_step c3 hL c6 h6 h63 x l (fun i hi => _)).
      destruct (perturbed_range x l i hi) as [r1 r2].
      refine (IH _ r1 _). cbn [INR] in h2. linarith.
  Qed.

  (** * 4. The theorem *)

  (** Leighton's Theorem 2, from the conditions on [x₀]: [T x] between
      positive multiples of [x^p (1 + G x)] for every [x ≥ x₁]. *)
  Theorem akra_bazzi_perturbed_bounds
    : {c5 : R & {c6 : R & prod (prod (0 < c5) (0 < c6))
        (forall x, x1 ≤ x -> prod (c5 * ab_bound p G x ≤ T x) (T x ≤ c6 * ab_bound p G x))}}.
  Proof.
    destruct perturbed_x0 as [x01 x10].
    pose (c3 := (1 - beta') * c1 / Rmax 1 (Rpower beta (p + 1))).
    pose (c4 := leighton_c4 beta p c2).
    assert (hc3 : 0 < c3)
      by exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ (ltac:(linarith) : 0 < 1 - beta') hc1)
                  (Rmax_1_Rpower_pos _ _)).
    assert (hc4 : 0 < c4) by exact (leighton_c4_pos beta p c2 ltac:(linarith) hc2).
    assert (hBpos : forall z, 1 ≤ z -> 0 ≤ ab_bound p G z).
    { intros z hz. pose proof (ab_G_nonneg p g G hg0 hint hG z hz). pose proof (Rpower_pos z p).
      exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ Rpower z p) (ltac:(linarith) : 0 ≤ 1 + G z)). }
    pose proof (ab_G_nonneg p g G hg0 hint hG x0 x01) as hG0.
    pose (Bmax := Rmax 1 (Rpower x0 p) * (1 + G x0)).
    pose (Bmin := Rmin 1 (Rpower x0 p)).
    assert (hBu : 0 < Bmax)
      by exact (Rmult_lt_0_compat _ _ (Rmax_1_Rpower_pos _ _) (ltac:(linarith) : 0 < 1 + G x0)).
    assert (hBl : 0 < Bmin) by exact (Rmin_1_Rpower_pos x0 p).
    pose proof (hbase x0 x10 (Rle_refl _)) as [t1 t2].
    pose (c5 := Rmin (/ (2 * c4)) (m0 / (2 * Bmax))).
    pose (c6 := Rmax (2 / c3) (2 * M0 / Bmin)).
    assert (h5 : 0 < c5).
    { refine (Rmin_case (fun t => 0 < t) _ _ (Rinv_pos _ _) (Rdiv_pos _ _ hm0 _)); linarith. }
    assert (h6 : 0 < c6) by exact (Rlt_le_trans _ _ _ (Rdiv_pos _ _ Rlt_0_2 hc3) (Rmax_l _ _)).
    assert (h54 : 2 * (c5 * c4) ≤ 1).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc4)
        (Rmin_l (/ (2 * c4)) (m0 / (2 * Bmax)))) as e.
      assert (e2 : / (2 * c4) * c4 = 1 / 2).
      { field_paths. split; apply Rlt_Req_neq'; first [exact Rlt_0_2 | exact hc4]. }
      fold c5 in e. linarith. }
    assert (h63 : 2 ≤ c6 * c3).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc3)
        (Rmax_l (2 / c3) (2 * M0 / Bmin))) as e.
      assert (e2 : 2 / c3 * c3 = 2).
      { field_paths. apply Rlt_Req_neq'. exact hc3. }
      fold c6 in e. linarith. }
    assert (hlow : forall z, x1 ≤ z -> c5 * (1 + phi z) * ab_bound p G z ≤ T z).
    { refine (perturbed_lower_all c4 (fun i z hz hi pr => snd (perturbed_lemma2 z hz i hi pr))
               (Rlt_le_incl _ _ hc4) c5 (Rlt_le_incl _ _ h5) h54 (fun z h1 h2 => _)).
      destruct (hphi z h1) as [f0 f1].
      destruct (ab_bound_base p g G hg0 hint hG x0 z ltac:(linarith) h2) as [_ u].
      change (ab_bound p G z ≤ Bmax) in u.
      pose proof (hBpos z ltac:(linarith)) as hb.
      destruct (hbase z h1 h2) as [m _].
      assert (hm2 : 0 ≤ m0 / (2 * Bmax))
        by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ hm0 (ltac:(linarith) : 0 < 2 * Bmax))).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h5)
        (ltac:(linarith) : 1 + phi z ≤ 2)) as k1.
      pose proof (Rmult_le_compat_r _ _ _ hb k1) as k2.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 2 * ab_bound p G z)
        (Rmin_r (/ (2 * c4)) (m0 / (2 * Bmax)))) as k3.
      change (c5 * (2 * ab_bound p G z) ≤ m0 / (2 * Bmax) * (2 * ab_bound p G z)) in k3.
      pose proof (Rmult_le_compat_l _ _ _ hm2
        (ltac:(linarith) : 2 * ab_bound p G z ≤ 2 * Bmax)) as k4.
      assert (e : m0 / (2 * Bmax) * (2 * Bmax) = m0).
      { field_paths. split; apply Rlt_Req_neq'; first [exact Rlt_0_2 | exact hBu]. }
      assert (e' : c5 * 2 * ab_bound p G z = c5 * (2 * ab_bound p G z)) by ring_paths.
      linarith. }
    assert (hup : forall z, x1 ≤ z -> T z ≤ c6 * (1 - phi z) * ab_bound p G z).
    { refine (perturbed_upper_all c3 (fun i z hz hi pr => fst (perturbed_lemma2 z hz i hi pr))
               c6 (Rlt_le_incl _ _ h6) h63 (fun z h1 h2 => _)).
      destruct (hphi z h1) as [f0 f1].
      destruct (ab_bound_base p g G hg0 hint hG x0 z ltac:(linarith) h2) as [l _].
      change (Bmin ≤ ab_bound p G z) in l.
      pose proof (hBpos z ltac:(linarith)) as hb.
      destruct (hbase z h1 h2) as [_ M].
      assert (hM : 0 ≤ 2 * M0 / Bmin)
        by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ (ltac:(linarith) : 0 < 2 * M0) hBl)).
      pose proof (Rmult_le_compat_r _ _ _ hb (ltac:(linarith) : 1 / 2 ≤ 1 - phi z)) as k0.
      assert (k1 : 1 / 2 * Bmin ≤ (1 - phi z) * ab_bound p G z) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ hM k1) as k2.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ (1 - phi z) * ab_bound p G z)
        (Rmax_r (2 / c3) (2 * M0 / Bmin))) as k3.
      change (2 * M0 / Bmin * ((1 - phi z) * ab_bound p G z)
              ≤ c6 * ((1 - phi z) * ab_bound p G z)) in k3.
      assert (e : 2 * M0 / Bmin * (1 / 2 * Bmin) = M0).
      { field_paths. repeat split; apply Rlt_Req_neq'; first [exact Rlt_0_2 | exact hBl]. }
      assert (e' : c6 * (1 - phi z) * ab_bound p G z = c6 * ((1 - phi z) * ab_bound p G z))
        by ring_paths.
      linarith. }
    exists c5, c6. refine ((h5, h6), fun x hx => (_, _)).
    - destruct (hphi x hx) as [f0 f1].
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ h5) (hBpos x ltac:(linarith))) as q.
      pose proof (Rmult_le_pos _ _ f0 q) as q'.
      assert (e : c5 * (1 + phi x) * ab_bound p G x
                  = c5 * ab_bound p G x + phi x * (c5 * ab_bound p G x)) by ring_paths.
      pose proof (hlow x hx). linarith.
    - destruct (hphi x hx) as [f0 f1].
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ h6) (hBpos x ltac:(linarith))) as q.
      pose proof (Rmult_le_pos _ _ f0 q) as q'.
      assert (e : c6 * (1 - phi x) * ab_bound p G x
                  = c6 * ab_bound p G x - phi x * (c6 * ab_bound p G x)) by ring_paths.
      pose proof (hup x hx). linarith.
  Qed.

  (** Along the naturals, [T n = Θ(n^p (1 + G n))] in the notation of
      [Complexity/Asymptotic]. *)
  Corollary akra_bazzi_perturbed_theta
    : big_theta (fun n => T (INR n)) (fun n => ab_bound p G (INR n)).
  Proof.
    destruct akra_bazzi_perturbed_bounds as [c5 [c6 [[h5 h6] hB]]].
    refine (Trunc_rec _ (archimedes x1)). intros [N hN].
    assert (pos : forall n, (N <= n)%nat
      -> prod (x1 ≤ INR n) (prod (0 < ab_bound p G (INR n)) (0 < T (INR n)))).
    { intros n hn. pose proof (INR_le _ _ hn) as h1.
      assert (hn1 : x1 ≤ INR n) by linarith.
      pose proof (ab_G_nonneg p g G hg0 hint hG (INR n) ltac:(linarith)).
      assert (hb : 0 < ab_bound p G (INR n))
        by exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (ltac:(linarith) : 0 < 1 + G (INR n))).
      pose proof (Rmult_lt_0_compat _ _ h5 hb). pose proof (fst (hB _ hn1)).
      exact (hn1, (hb, (ltac:(linarith) : 0 < T (INR n)))). }
    split.
    - refine (big_o_intro _ _ c6 N (fun n hn => _)).
      destruct (pos n hn) as [hn1 [hb ht]].
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ hb)), (Rabs_pos_eq _ (Rlt_le_incl _ _ ht)).
      exact (snd (hB _ hn1)).
    - refine (big_o_intro _ _ (/ c5) N (fun n hn => _)).
      destruct (pos n hn) as [hn1 [hb ht]].
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ hb)), (Rabs_pos_eq _ (Rlt_le_incl _ _ ht)).
      refine (Rle_trans _ (/ c5 * (c5 * ab_bound p G (INR n))) _ (Rle_of_eq _ _ _) _).
      + field_lra.
      + exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ h5)) (fst (hB _ hn1))).
  Qed.

End Perturbed.

(** Without perturbation, [h = 0] and [φ = 0], both conditions hold
    with equality: [(b x)^p = b^p x^p]. *)
Example perturbed_unperturbed (b x p : R) (hb : 0 < b) (hx : 0 < x)
  : Rpower b p * Rpower x p * (1 + 0) = Rpower (b * x + 0) p * (1 + 0).
Proof. rewrite !Rplus_0_r, (Rpower_mult_base b x p hb hx). reflexivity. Qed.
