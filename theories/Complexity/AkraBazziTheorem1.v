(** The Akra–Bazzi theorem over the reals, Leighton's Theorem 1. Take
    [k] terms with [a i > 0] and [0 < b i < 1], the exponent [p] with
    [Σ_{i<k} a i b i^p = 1], and [g ≥ 0] of polynomial growth for
    every [b i]. Let [T] lie between positive constants on [[1, x₀]],
    where [x₀ ≥ 1], [b i x₀ ≥ 1] and [(1 - b i) x₀ ≥ 1], and satisfy
    [T x = Σ_{i<k} a i T (b i x) + g x] for [x > x₀]. With
    [G x = ∫₁ˣ g(u) / u^(p+1) du], there are [c₅, c₆ > 0] with
    [c₅ x^p (1 + G x) ≤ T x ≤ c₆ x^p (1 + G x)] for every [x ≥ 1], and
    so [T (n) = Θ(n^p (1 + G n))] along the naturals.

    The proof is [Complexity/AkraBazziPerturbed] with [h i = 0],
    [φ = 0], [x₁ = 1] and the window [[β x, β' x]] for [β = 1 / x₀],
    [β' = 1 - 1 / x₀]: [b i x₀ ≥ 1] and [(1 - b i) x₀ ≥ 1] are
    [β ≤ b i ≤ β'], polynomial growth is condition 3, and the two
    conditions on [φ] hold with equality, as [(b i x)^p = b i^p x^p].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Theorem 1,
    page 2, and its proof, page 4, read in the rendered pages. Here the
    indices run over [0, ..., k-1]; the integrability of
    [g(u) / u^(p+1)] on each [[1, x]] is a hypothesis, which the notes
    take for granted; [G] is any function equal to that integral; and
    [T]'s base case "[Θ(1)] on [[1, x₀]]" is the pair of constants
    [0 < m₀ ≤ T x ≤ M₀]. [p] is any real with [ab_sum k a b p = 1],
    which [Complexity/AkraBazziExponent] shows exists and is unique.
    The notes' [b i < 1] is not a hypothesis: [(1 - b i) x₀ ≥ 1] gives
    it. Until 2026-10-31 [Complexity/AkraBazzi] proved this by its own
    induction, the one [Complexity/AkraBazziPerturbed] runs.

    Contents:
    1. The window
    2. The theorem

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Rpower Integral.
From Quince.Complexity Require Import Asymptotic AkraBazziExponent LeightonLemma AkraBazzi
  AkraBazziPerturbed.

Local Open Scope hierarchy_scope.

(** * 1. The window *)

Lemma inv_le_of_mul `{lem : ExcludedMiddle} `{ua : Univalence}
    (x0 c : R) (hx : 0 < x0) (h : 1 ≤ c * x0) : / x0 ≤ c.
Proof.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hx)) h) as e.
  assert (e1 : c * x0 * / x0 = c) by (cfield_paths; repeat split; positivity).
  rewrite e1, Rmult_1_l in e. exact e.
Qed.

Section AkraBazzi.

  Local Notation h0 := (fun (_ : nat) (_ : R) => 0).
  Local Notation phi0 := (fun _ : R => 0).

  (** [b i x₀ ≥ 1] and [(1 - b i) x₀ ≥ 1] put [b i] in
      [[1 / x₀, 1 - 1 / x₀]]. *)
  Lemma theorem1_window `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (b : nat -> R) (x0 c1 c2 m0 : R) (hc1 : 0 < c1) (hc2 : 0 < c2) (hx0 : 1 ≤ x0)
      (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
      (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0) (hm0 : 0 < m0)
      (i : nat) (hi : (i < k)%nat) : prod (/ x0 ≤ b i) (b i ≤ 1 - / x0).
  Proof.
    assert (hx : 0 < x0) by linarith.
    pose proof (inv_le_of_mul x0 _ hx (hx01 i hi)).
    split; [exact (inv_le_of_mul x0 _ hx (hx0b i hi)) | linarith].
  Qed.

  (** [Σ_{i<k} a i b i^p = 1] needs a term. *)
  Lemma theorem1_k `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g T : R -> R) (x0 c1 c2 m0 : R)
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hp : ab_sum k a b p = 1) (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g) (hx0 : 1 ≤ x0)
      (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
      (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0) (hm0 : 0 < m0)
      (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x)) k + g x)
      : (0 < k)%nat.
  Proof.
    destruct k as [|k']; [|exact _].
    unfold ab_sum in hp. cbn in hp.
    exfalso; linarith.
  Qed.

  (** The constants [β = 1 / x₀] and [β' = 1 - 1 / x₀] with [x₁ = 1]. *)
  Lemma theorem1_consts `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g T : R -> R) (x0 c1 c2 m0 : R)
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hp : ab_sum k a b p = 1) (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g) (hx0 : 1 ≤ x0)
      (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
      (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0) (hm0 : 0 < m0)
      (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x)) k + g x)
    : prod (prod (0 < / x0) (/ x0 ≤ 1 - / x0))
        (prod (1 - / x0 < 1) (prod (1 ≤ / x0 * x0) (1 ≤ (1 - (1 - / x0)) * x0))).
  Proof.
    assert (hx : 0 < x0) by linarith.
    pose proof (Rinv_pos _ hx) as hi0.
    destruct (theorem1_window k b x0 c1 c2 m0 hc1 hc2 hx0 hx0b hx01 hm0 0 (theorem1_k k a b p g T x0 c1 c2 m0 ha hb0 hp hc1 hc2 hg hx0 hx0b hx01 hm0 hrec)) as [w1 w2].
    assert (e1 : / x0 * x0 = 1) by (cfield_paths; repeat split; positivity).
    assert (e2 : (1 - (1 - / x0)) * x0 = 1) by (cfield_paths; repeat split; positivity).
    rewrite e1, e2. refine ((hi0, _), (_, (Rle_refl 1, Rle_refl 1))); linarith.
  Qed.

  Lemma theorem1_win `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (b : nat -> R) (x0 c1 c2 m0 : R) (hc1 : 0 < c1) (hc2 : 0 < c2) (hx0 : 1 ≤ x0)
      (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
      (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0) (hm0 : 0 < m0)
      (x : R) (i : nat) (hx : x0 < x) (hi : (i < k)%nat)
    : prod (/ x0 * x ≤ b i * x + h0 i x) (b i * x + h0 i x ≤ (1 - / x0) * x).
  Proof.
    destruct (theorem1_window k b x0 c1 c2 m0 hc1 hc2 hx0 hx0b hx01 hm0 i hi) as [l r]. cbn. rewrite Rplus_0_r.
    assert (hx2 : 0 ≤ x) by linarith.
    exact (Rmult_le_compat_r _ _ _ hx2 l, Rmult_le_compat_r _ _ _ hx2 r).
  Qed.

  (** Polynomial growth is Leighton's condition 3. *)
  Lemma theorem1_growth `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (b : nat -> R) (g : R -> R) (x0 c1 c2 m0 : R) (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g) (hx0 : 1 ≤ x0) (hm0 : 0 < m0)
      (x : R) (i : nat) (u : R) (hx : x0 < x) (hi : (i < k)%nat)
    (l : b i * x + h0 i x ≤ u) (r : u ≤ x) : prod (c1 * g x ≤ g u) (g u ≤ c2 * g x).
  Proof. cbn in l. rewrite Rplus_0_r in l. exact (hg i hi x u ltac:(linarith) l r). Qed.

  (** * 2. The theorem *)

  (** With [φ = 0] the two conditions on [φ] are [(b i x)^p = b i^p x^p]. *)
  Lemma theorem1_phi `{lem : ExcludedMiddle} `{ua : Univalence}
      (x0 c1 c2 m0 : R) (hc1 : 0 < c1) (hc2 : 0 < c2) (hx0 : 1 ≤ x0) (hm0 : 0 < m0)
      (x : R) (_ : 1 ≤ x) : prod (0 ≤ phi0 x) (phi0 x ≤ 1 / 2).
  Proof. cbn. split; [exact (Rle_refl 0) | linarith]. Qed.

  Lemma theorem1_4a `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (b : nat -> R) (p : R) (x0 c1 c2 m0 : R) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hc1 : 0 < c1) (hc2 : 0 < c2) (hx0 : 1 ≤ x0) (hm0 : 0 < m0)
      (x : R) (i : nat) (hx : x0 < x) (hi : (i < k)%nat)
    : Rpower (b i) p * Rpower x p * (1 + phi0 x)
      ≤ Rpower (b i * x + h0 i x) p * (1 + phi0 (b i * x + h0 i x)).
  Proof.
    assert (hx2 : 0 < x) by linarith. cbn.
    rewrite !Rplus_0_r, (Rpower_mult_base _ _ p (hb0 i hi) hx2). exact (Rle_refl _).
  Qed.

  Lemma theorem1_4b `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (b : nat -> R) (p : R) (x0 c1 c2 m0 : R) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hc1 : 0 < c1) (hc2 : 0 < c2) (hx0 : 1 ≤ x0) (hm0 : 0 < m0)
      (x : R) (i : nat) (hx : x0 < x) (hi : (i < k)%nat)
    : Rpower (b i * x + h0 i x) p * (1 - phi0 (b i * x + h0 i x))
      ≤ Rpower (b i) p * Rpower x p * (1 - phi0 x).
  Proof.
    assert (hx2 : 0 < x) by linarith. cbn.
    rewrite Rplus_0_r, (Rpower_mult_base _ _ p (hb0 i hi) hx2). exact (Rle_refl _).
  Qed.

  Lemma theorem1_rec `{ua : Univalence}
      (k : nat) (a b : nat -> R) (g T : R -> R) (x0 : R)
      (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x)) k + g x)
      (x : R) (hx : x0 < x)
    : T x = sum_range (fun i => a i * T (b i * x + h0 i x)) k + g x.
  Proof.
    rewrite (hrec x hx). apply (ap (fun s => s + g x)).
    apply fold_range_ext. intros i _. cbn. rewrite Rplus_0_r. reflexivity.
  Qed.

  Theorem akra_bazzi_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g T G : R -> R) (x0 c1 c2 m0 M0 : R)
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hp : ab_sum k a b p = 1) (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g)
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hx0 : 1 ≤ x0) (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
      (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0) (hm0 : 0 < m0)
      (hbase : forall x, 1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
      (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x)) k + g x)
    : {c5 : R & {c6 : R & prod (prod (0 < c5) (0 < c6))
        (forall x, 1 ≤ x -> prod (c5 * ab_bound p G x ≤ T x) (T x ≤ c6 * ab_bound p G x))}}.
  Proof.
    destruct (theorem1_consts k a b p g T x0 c1 c2 m0 ha hb0 hp hc1 hc2 hg hx0 hx0b hx01 hm0 hrec) as [[c1' c2'] [c3' [c4' c5']]].
    exact (akra_bazzi_perturbed_bounds k a b h0 p g T G phi0 x0 1 (/ x0) (1 - / x0)
      c1 c2 m0 M0 ha hp hg0 hc1 hc2 c1' c2' c3' (theorem1_growth k b g x0 c1 c2 m0 hc1 hc2 hg hx0 hm0) hint hG (Rle_refl 1) c4' c5'
      (theorem1_win k b x0 c1 c2 m0 hc1 hc2 hx0 hx0b hx01 hm0) (theorem1_phi x0 c1 c2 m0 hc1 hc2 hx0 hm0) (theorem1_4a k b p x0 c1 c2 m0 hb0 hc1 hc2 hx0 hm0) (theorem1_4b k b p x0 c1 c2 m0 hb0 hc1 hc2 hx0 hm0) hm0 hbase (theorem1_rec k a b g T x0 hrec)).
  Qed.

  Corollary akra_bazzi_theta `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g T G : R -> R) (x0 c1 c2 m0 M0 : R)
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hp : ab_sum k a b p = 1) (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g)
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hx0 : 1 ≤ x0) (hx0b : forall i, (i < k)%nat -> 1 ≤ b i * x0)
      (hx01 : forall i, (i < k)%nat -> 1 ≤ (1 - b i) * x0) (hm0 : 0 < m0)
      (hbase : forall x, 1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
      (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x)) k + g x)
    : big_theta (fun n => T (INR n)) (fun n => ab_bound p G (INR n)).
  Proof.
    destruct (theorem1_consts k a b p g T x0 c1 c2 m0 ha hb0 hp hc1 hc2 hg hx0 hx0b hx01 hm0 hrec) as [[c1' c2'] [c3' [c4' c5']]].
    exact (akra_bazzi_perturbed_theta k a b h0 p g T G phi0 x0 1 (/ x0) (1 - / x0)
      c1 c2 m0 M0 ha hp hg0 hc1 hc2 c1' c2' c3' (theorem1_growth k b g x0 c1 c2 m0 hc1 hc2 hg hx0 hm0) hint hG (Rle_refl 1) c4' c5'
      (theorem1_win k b x0 c1 c2 m0 hc1 hc2 hx0 hx0b hx01 hm0) (theorem1_phi x0 c1 c2 m0 hc1 hc2 hx0 hm0) (theorem1_4a k b p x0 c1 c2 m0 hb0 hc1 hc2 hx0 hm0) (theorem1_4b k b p x0 c1 c2 m0 hb0 hc1 hc2 hx0 hm0) hm0 hbase (theorem1_rec k a b g T x0 hrec)).
  Qed.

End AkraBazzi.
