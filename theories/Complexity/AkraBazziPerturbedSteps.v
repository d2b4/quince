(** The induction behind Leighton's Theorem 2 for the perturbed
    Akra–Bazzi recurrence: under the hypotheses of
    [Complexity/AkraBazziPerturbed], Leighton's stronger bounds
    [c₅ x^p (1 + φ x) (1 + G x) ≤ T x] and
    [T x ≤ c₆ x^p (1 - φ x) (1 + G x)] hold for every [x ≥ x₁] once
    they hold on [[x₁, x₀]], given Lemma 2's bounds on
    [x^p ∫_y^x g(u) / u^(p+1) du] and [2 c₅ c₄ ≤ 1], [c₆ c₃ ≥ 2].
    The step writes [y^p (1 ± φ y) (1 + G y)] against
    [b i^p x^p (1 ± φ x)] times [1 + G x - ∫_y^x], bounds the integral
    by Lemma 2, and sums with [Σ a i b i^p = 1]; [1 + φ ≤ 3/2] and
    [1 - φ ≥ 1/2] absorb [g x].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Section 3: the
    proof of Theorem 2, pages 6-7, read in the rendered pages. The
    hypotheses and their departures from the notes are those of
    [Complexity/AkraBazziPerturbed], whose sections 2 and 3 these were
    until 2026-11-05 (S18-8). Every lemma takes all of the section's
    hypotheses, so that file states its own section with the same
    [Context] and applies them alike.

    Contents:
    1. One step of the induction
    2. The induction

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Rpower Integral IntegralAdditive.
From Quince.Complexity Require Import AkraBazziExponent LeightonLemma LeightonLemma2 AkraBazzi.

Local Open Scope hierarchy_scope.

#[local] Set Default Proof Using "All".

Section Perturbed.
  Context (k : nat) (a b : nat -> R) (h : nat -> R -> R) (p : R) (g T G phi : R -> R)
    (x0 x1 beta beta' c1 c2 m0 M0 : R) (ha : forall i, (i < k)%nat -> 0 < a i)
    (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hc1 : 0 < c1) (hc2 : 0 < c2) (hbeta : 0 < beta)
    (hbb : beta ≤ beta') (hbeta' : beta' < 1) (hx1 : 1 ≤ x1) (hx1b : x1 ≤ beta * x0)
    (hx01 : 1 ≤ (1 - beta') * x0) (hm0 : 0 < m0)
    (hbase : forall x, x1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
    (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x + h i x)) k + g x).

  Local Notation F := (ab_integrand g p).
  Local Notation y i x := (b i * x + h i x).

  (** * 1. One step of the induction *)

  (** For [x > x₀], every argument lies in [[x₁, x - 1]]. *)
  Lemma perturbed_range `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    : prod (x1 ≤ y i x) (y i x ≤ x - 1).
  Proof.
    destruct (hwin x i hx hi) as [w1 w2].
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hbeta) (Rlt_le_incl _ _ hx)).
    assert (h1b : 0 ≤ 1 - beta') by linarith.
    pose proof (Rmult_le_compat_l _ _ _ h1b (Rlt_le_incl _ _ hx)).
    assert (e : (1 - beta') * x = x - beta' * x) by cring_paths.
    split; linarith.
  Qed.

  (** [x₁ ≤ β x₀ < x₀] and [x₀ ≥ 1]. *)
  Lemma perturbed_x0 `{lem : ExcludedMiddle} `{ua : Univalence}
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
      : prod (1 ≤ x0) (x1 ≤ x0).
  Proof.
    assert (h1b : 0 ≤ 1 - beta') by linarith.
    destruct (Rle_lt_dec x0 0) as [l | l].
    - pose proof (Rmult_le_compat_l _ _ _ h1b l) as e.
      assert (z : (1 - beta') * 0 = 0) by cring_paths. linarith.
    - pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ l) hbb).
      pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ beta') (Rlt_le_incl _ _ l)).
      assert (e : (1 - beta') * x0 = x0 - beta' * x0) by cring_paths.
      split; linarith.
  Qed.

  (** [x^p (1 + G y) = x^p (1 + G x) - x^p ∫_y^x] for an argument [y]. *)
  Lemma perturbed_shift `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    (pr : Riemann_integrable F (y i x) x)
    : Rpower x p * (1 + G (y i x)) = ab_bound p G x - Rpower x p * RiemannInt F (y i x) x pr.
  Proof.
    destruct (perturbed_range hp hg hint hG hwin hphi h4a h4b x hx i hi) as [r1 r2].
    unfold ab_bound.
    rewrite (ab_G_split p g G hint hG x (y i x) ltac:(linarith) ltac:(linarith) pr).
    cring_paths.
  Qed.

  (** Lemma 2 at an argument, with the constants of [leighton_lemma2]. *)
  Lemma perturbed_lemma2 `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (x : R) (hx : x0 < x) (i : nat) (hi : (i < k)%nat)
    (pr : Riemann_integrable F (y i x) x)
    : prod ((1 - beta') * c1 / Rmax 1 (Rpower beta (p + 1)) * g x
             ≤ Rpower x p * RiemannInt F (y i x) x pr)
        (Rpower x p * RiemannInt F (y i x) x pr ≤ leighton_c4 beta p c2 * g x).
  Proof.
    destruct (perturbed_range hp hg hint hG hwin hphi h4a h4b x hx i hi) as [r1 r2].
    destruct (hwin x i hx hi) as [w1 w2].
    assert (hx1' : 1 ≤ x) by linarith.
    exact (leighton_lemma2 g beta beta' p c1 c2 x (y i x) hbeta (Rlt_le_incl _ _ hc1)
             (hg0 x hx1') (fun u => hg x i u hx hi) hx1' w1 w2 ltac:(linarith) pr).
  Qed.

  (** The upper half of Lemma 2, with [2 c₅ c₄ ≤ 1], carries
      [c₅ x^p (1 + φ x) (1 + G x) ≤ T x] from every argument to [x]. *)
  Lemma perturbed_lower_step `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (c4 : R)
    (hL : forall i x (hx : x0 < x) (hi : (i < k)%nat) (pr : Riemann_integrable F (y i x) x),
      Rpower x p * RiemannInt F (y i x) x pr ≤ c4 * g x)
    (h4 : 0 ≤ c4) (c5 : R) (h5 : 0 ≤ c5) (h54 : 2 * (c5 * c4) ≤ 1) (x : R) (hx : x0 < x)
    (IH : forall i, (i < k)%nat
      -> c5 * (1 + phi (y i x)) * ab_bound p G (y i x) ≤ T (y i x))
    : c5 * (1 + phi x) * ab_bound p G x ≤ T x.
  Proof.
    destruct (perturbed_x0 hp hg hint hG hwin hphi h4a h4b) as [x01 x10].
    assert (hx1' : 1 ≤ x) by linarith.
    destruct (hphi x ltac:(linarith)) as [f0 f1].
    pose proof (hg0 x hx1') as hgx.
    rewrite (hrec x hx).
    assert (hA : 0 ≤ c5 * (1 + phi x))
      by exact (Rmult_le_pos _ _ h5 (ltac:(linarith) : 0 ≤ 1 + phi x)).
    assert (hAc : c5 * (1 + phi x) * c4 ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ h5 h4)
        (ltac:(linarith) : 1 + phi x ≤ 3 / 2)) as n.
      assert (e : c5 * (1 + phi x) * c4 = c5 * c4 * (1 + phi x)) by cring_paths.
      assert (e2 : c5 * c4 * (3 / 2) = 3 / 2 * (c5 * c4)) by cring_paths.
      linarith. }
    assert (term : forall i, (i < k)%nat
      -> a i * Rpower (b i) p * (c5 * (1 + phi x) * ab_bound p G x - g x) ≤ a i * T (y i x)).
    { intros i hi. destruct (perturbed_range hp hg hint hG hwin hphi h4a h4b x hx i hi) as [r1 r2].
      pose proof (Riemann_integrable_sub_r F 1 x (y i x) ltac:(linarith) ltac:(linarith)
        (hint x hx1')) as pr.
      pose proof (Rmult_le_compat_l _ _ _ hA (hL i x hx hi pr)) as n1.
      pose proof (Rmult_le_compat_r _ _ _ hgx hAc) as n2.
      assert (e1 : c5 * (1 + phi x) * (c4 * g x) = c5 * (1 + phi x) * c4 * g x) by cring_paths.
      assert (q : c5 * (1 + phi x) * ab_bound p G x - g x
                  ≤ c5 * (1 + phi x) * (Rpower x p * (1 + G (y i x)))).
      { rewrite (perturbed_shift hp hg hint hG hwin hphi h4a h4b x hx i hi pr).
        assert (e2 : c5 * (1 + phi x) * (ab_bound p G x - Rpower x p * RiemannInt F (y i x) x pr)
                    = c5 * (1 + phi x) * ab_bound p G x
                      - c5 * (1 + phi x) * (Rpower x p * RiemannInt F (y i x) x pr))
          by cring_paths.
        rewrite Rmult_1_l in n2. linarith. }
      pose proof (ab_G_nonneg p g G hg0 hint hG (y i x) ltac:(linarith)) as gy.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + G (y i x))
        (h4a x i hx hi)) as k1.
      pose proof (Rmult_le_compat_l _ _ _ h5 k1) as k2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (b i) p)) q) as k3.
      pose proof (IH i hi) as ih. unfold ab_bound in ih.
      assert (k4 : Rpower (b i) p * (c5 * (1 + phi x) * ab_bound p G x - g x) ≤ T (y i x)).
      { refine (Rle_trans _ _ _ k3 (Rle_trans _ _ _ (Rle_of_eq _ _ _)
          (Rle_trans _ _ _ k2 (Rle_trans _ _ _ (Rle_of_eq _ _ _) ih)))); cring_paths. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) k4) as k5.
      refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) k5). cring_paths. }
    pose proof (sum_range_le _ _ k term) as s. rewrite ab_sum_scale in s; [|exact hp].
    linarith.
  Qed.

  (** The lower half of Lemma 2, with [c₆ c₃ ≥ 2], carries
      [T x ≤ c₆ x^p (1 - φ x) (1 + G x)]. *)
  Lemma perturbed_upper_step `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (c3 : R)
    (hL : forall i x (hx : x0 < x) (hi : (i < k)%nat) (pr : Riemann_integrable F (y i x) x),
      c3 * g x ≤ Rpower x p * RiemannInt F (y i x) x pr)
    (c6 : R) (h6 : 0 ≤ c6) (h63 : 2 ≤ c6 * c3) (x : R) (hx : x0 < x)
    (IH : forall i, (i < k)%nat
      -> T (y i x) ≤ c6 * (1 - phi (y i x)) * ab_bound p G (y i x))
    : T x ≤ c6 * (1 - phi x) * ab_bound p G x.
  Proof.
    destruct (perturbed_x0 hp hg hint hG hwin hphi h4a h4b) as [x01 x10].
    assert (hx1' : 1 ≤ x) by linarith.
    destruct (hphi x ltac:(linarith)) as [f0 f1].
    pose proof (hg0 x hx1') as hgx.
    rewrite (hrec x hx).
    assert (hA : 0 ≤ c6 * (1 - phi x))
      by exact (Rmult_le_pos _ _ h6 (ltac:(linarith) : 0 ≤ 1 - phi x)).
    assert (hAc : 1 ≤ c6 * (1 - phi x) * c3).
    { pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ c6 * c3)
        (ltac:(linarith) : 1 / 2 ≤ 1 - phi x)) as n.
      assert (e : c6 * (1 - phi x) * c3 = c6 * c3 * (1 - phi x)) by cring_paths.
      assert (e2 : c6 * c3 * (1 / 2) = 1 / 2 * (c6 * c3)) by cring_paths.
      linarith. }
    assert (term : forall i, (i < k)%nat
      -> a i * T (y i x) ≤ a i * Rpower (b i) p * (c6 * (1 - phi x) * ab_bound p G x - g x)).
    { intros i hi. destruct (perturbed_range hp hg hint hG hwin hphi h4a h4b x hx i hi) as [r1 r2].
      pose proof (Riemann_integrable_sub_r F 1 x (y i x) ltac:(linarith) ltac:(linarith)
        (hint x hx1')) as pr.
      pose proof (Rmult_le_compat_l _ _ _ hA (hL i x hx hi pr)) as n1.
      pose proof (Rmult_le_compat_r _ _ _ hgx hAc) as n2.
      assert (e1 : c6 * (1 - phi x) * (c3 * g x) = c6 * (1 - phi x) * c3 * g x) by cring_paths.
      assert (q : c6 * (1 - phi x) * (Rpower x p * (1 + G (y i x)))
                  ≤ c6 * (1 - phi x) * ab_bound p G x - g x).
      { rewrite (perturbed_shift hp hg hint hG hwin hphi h4a h4b x hx i hi pr).
        assert (e2 : c6 * (1 - phi x) * (ab_bound p G x - Rpower x p * RiemannInt F (y i x) x pr)
                    = c6 * (1 - phi x) * ab_bound p G x
                      - c6 * (1 - phi x) * (Rpower x p * RiemannInt F (y i x) x pr))
          by cring_paths.
        rewrite Rmult_1_l in n2. linarith. }
      pose proof (ab_G_nonneg p g G hg0 hint hG (y i x) ltac:(linarith)) as gy.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + G (y i x))
        (h4b x i hx hi)) as k1.
      pose proof (Rmult_le_compat_l _ _ _ h6 k1) as k2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (b i) p)) q) as k3.
      pose proof (IH i hi) as ih. unfold ab_bound in ih.
      assert (k4 : T (y i x) ≤ Rpower (b i) p * (c6 * (1 - phi x) * ab_bound p G x - g x)).
      { refine (Rle_trans _ _ _ ih (Rle_trans _ _ _ (Rle_of_eq _ _ _)
          (Rle_trans _ _ _ k2 (Rle_trans _ _ _ (Rle_of_eq _ _ _) k3)))); cring_paths. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) k4) as k5.
      refine (Rle_trans _ _ _ k5 (Rle_of_eq _ _ _)). cring_paths. }
    pose proof (sum_range_le _ _ k term) as s. rewrite ab_sum_scale in s; [|exact hp].
    linarith.
  Qed.

  (** * 2. The induction *)

  Lemma perturbed_lower_all `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (c4 : R)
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
    - refine (perturbed_lower_step hp hg hint hG hwin hphi h4a h4b c4 hL h4 c5 h5 h54 x l (fun i hi => _)).
      destruct (perturbed_range hp hg hint hG hwin hphi h4a h4b x l i hi) as [r1 r2].
      refine (IH _ r1 _). cbn [INR] in h2. linarith.
  Qed.

  Lemma perturbed_upper_all `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (c3 : R)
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
    - refine (perturbed_upper_step hp hg hint hG hwin hphi h4a h4b c3 hL c6 h6 h63 x l (fun i hi => _)).
      destruct (perturbed_range hp hg hint hG hwin hphi h4a h4b x l i hi) as [r1 r2].
      refine (IH _ r1 _). cbn [INR] in h2. linarith.
  Qed.

End Perturbed.
