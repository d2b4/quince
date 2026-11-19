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

    Lemma 2 is [Complexity/LeightonLemma2]. The theorem is Leighton's
    induction, in [Complexity/AkraBazziPerturbedSteps], with his
    stronger hypotheses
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

    Until 2026-11-05 this file also held Lemma 2 and the induction's
    steps (S18-8).

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Rpower Integral.
From Quince.Complexity Require Import Asymptotic AkraBazziExponent LeightonLemma LeightonLemma2
  AkraBazziPerturbedSteps AkraBazzi.

Local Open Scope hierarchy_scope.

Section Perturbed.
  Context (k : nat) (a b : nat -> R) (h : nat -> R -> R) (p : R) (g T G phi : R -> R)
    (x0 x1 beta beta' c1 c2 m0 M0 : R) (ha : forall i, (i < k)%nat -> 0 < a i)
    (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hc1 : 0 < c1) (hc2 : 0 < c2) (hbeta : 0 < beta)
    (hbb : beta ≤ beta') (hbeta' : beta' < 1) (hx1 : 1 ≤ x1) (hx1b : x1 ≤ beta * x0)
    (hx01 : 1 ≤ (1 - beta') * x0) (hm0 : 0 < m0)
    (hbase : forall x, x1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
    (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x + h i x)) k + g x).

  Local Notation steps hp hg hint hG hwin hphi h4a h4b f := (f k a b h p g T G phi x0 x1 beta beta' c1 c2 m0 M0 ha hg0
    hc1 hc2 hbeta hbb hbeta' hx1 hx1b hx01 hm0 hbase hrec _ _ hp hg hint hG hwin hphi h4a h4b)
    (only parsing).

  (** * The theorem *)

  (** Leighton's Theorem 2, from the conditions on [x₀]: [T x] between
      positive multiples of [x^p (1 + G x)] for every [x ≥ x₁]. *)
  Theorem akra_bazzi_perturbed_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : ab_sum k a b p = 1)
      (hg : forall x i u, x0 < x -> (i < k)%nat -> b i * x + h i x ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hwin : forall x i, x0 < x -> (i < k)%nat
      -> prod (beta * x ≤ b i * x + h i x) (b i * x + h i x ≤ beta' * x))
      (hphi : forall x, x1 ≤ x -> prod (0 ≤ phi x) (phi x ≤ 1 / 2))
      (h4a : forall x i, x0 < x -> (i < k)%nat
      -> Rpower (b i) p * Rpower x p * (1 + phi x)
         ≤ Rpower (b i * x + h i x) p * (1 + phi (b i * x + h i x)))
      (h4b : forall x i, x0 < x -> (i < k)%nat
      -> Rpower (b i * x + h i x) p * (1 - phi (b i * x + h i x))
         ≤ Rpower (b i) p * Rpower x p * (1 - phi x))
    : {c5 : R & {c6 : R & prod (prod (0 < c5) (0 < c6))
        (forall x, x1 ≤ x -> prod (c5 * ab_bound p G x ≤ T x) (T x ≤ c6 * ab_bound p G x))}}.
  Proof.
    destruct (steps hp hg hint hG hwin hphi h4a h4b perturbed_x0) as [x01 x10].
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
      { cfield_paths. split; apply Rlt_neq; first [exact Rlt_0_2 | exact hc4]. }
      fold c5 in e. linarith. }
    assert (h63 : 2 ≤ c6 * c3).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc3)
        (Rmax_l (2 / c3) (2 * M0 / Bmin))) as e.
      assert (e2 : 2 / c3 * c3 = 2).
      { cfield_paths. apply Rlt_neq. exact hc3. }
      fold c6 in e. linarith. }
    assert (hlow : forall z, x1 ≤ z -> c5 * (1 + phi z) * ab_bound p G z ≤ T z).
    { refine ((steps hp hg hint hG hwin hphi h4a h4b perturbed_lower_all) c4
               (fun i z hz hi pr => snd ((steps hp hg hint hG hwin hphi h4a h4b perturbed_lemma2) z hz i hi pr))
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
      { cfield_paths. split; apply Rlt_neq; first [exact Rlt_0_2 | exact hBu]. }
      assert (e' : c5 * 2 * ab_bound p G z = c5 * (2 * ab_bound p G z)) by cring_paths.
      linarith. }
    assert (hup : forall z, x1 ≤ z -> T z ≤ c6 * (1 - phi z) * ab_bound p G z).
    { refine ((steps hp hg hint hG hwin hphi h4a h4b perturbed_upper_all) c3
               (fun i z hz hi pr => fst ((steps hp hg hint hG hwin hphi h4a h4b perturbed_lemma2) z hz i hi pr))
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
      { cfield_paths. repeat split; apply Rlt_neq; first [exact Rlt_0_2 | exact hBl]. }
      assert (e' : c6 * (1 - phi z) * ab_bound p G z = c6 * ((1 - phi z) * ab_bound p G z))
        by cring_paths.
      linarith. }
    exists c5, c6. refine ((h5, h6), fun x hx => (_, _)).
    - destruct (hphi x hx) as [f0 f1].
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ h5) (hBpos x ltac:(linarith))) as q.
      pose proof (Rmult_le_pos _ _ f0 q) as q'.
      assert (e : c5 * (1 + phi x) * ab_bound p G x
                  = c5 * ab_bound p G x + phi x * (c5 * ab_bound p G x)) by cring_paths.
      pose proof (hlow x hx). linarith.
    - destruct (hphi x hx) as [f0 f1].
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ h6) (hBpos x ltac:(linarith))) as q.
      pose proof (Rmult_le_pos _ _ f0 q) as q'.
      assert (e : c6 * (1 - phi x) * ab_bound p G x
                  = c6 * ab_bound p G x - phi x * (c6 * ab_bound p G x)) by cring_paths.
      pose proof (hup x hx). linarith.
  Qed.

  (** Along the naturals, [T n = Θ(n^p (1 + G n))] in the notation of
      [Complexity/Asymptotic]. *)
  Corollary akra_bazzi_perturbed_theta `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : ab_sum k a b p = 1)
      (hg : forall x i u, x0 < x -> (i < k)%nat -> b i * x + h i x ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hwin : forall x i, x0 < x -> (i < k)%nat
      -> prod (beta * x ≤ b i * x + h i x) (b i * x + h i x ≤ beta' * x))
      (hphi : forall x, x1 ≤ x -> prod (0 ≤ phi x) (phi x ≤ 1 / 2))
      (h4a : forall x i, x0 < x -> (i < k)%nat
      -> Rpower (b i) p * Rpower x p * (1 + phi x)
         ≤ Rpower (b i * x + h i x) p * (1 + phi (b i * x + h i x)))
      (h4b : forall x i, x0 < x -> (i < k)%nat
      -> Rpower (b i * x + h i x) p * (1 - phi (b i * x + h i x))
         ≤ Rpower (b i) p * Rpower x p * (1 - phi x))
    : big_theta (fun n => T (INR n)) (fun n => ab_bound p G (INR n)).
  Proof.
    destruct (akra_bazzi_perturbed_bounds hp hg hint hG hwin hphi h4a h4b) as [c5 [c6 [[h5 h6] hB]]].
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
      + cfield_lra.
      + exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ h5)) (fst (hB _ hn1))).
  Qed.

End Perturbed.

(** Without perturbation, [h = 0] and [φ = 0], both conditions hold
    with equality: [(b x)^p = b^p x^p]. *)
Example perturbed_unperturbed `{lem : ExcludedMiddle} `{ua : Univalence}
    (b x p : R) (hb : 0 < b) (hx : 0 < x)
  : Rpower b p * Rpower x p * (1 + 0) = Rpower (b * x + 0) p * (1 + 0).
Proof. rewrite !Rplus_0_r, (Rpower_mult_base b x p hb hx). reflexivity. Qed.
