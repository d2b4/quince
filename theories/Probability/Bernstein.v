(** Bernstein polynomials. For [f : R -> R] the Bernstein polynomial of
    degree [n] at [x] is the expectation of [f (k / n)] under the
    binomial distribution of [n] trials of success probability [x]:
    [B_n f x = Σ_{k ≤ n} f (k / n) C(n, k) x^k (1 - x)^{n - k}]. The
    binomial masses are polynomial functions of [x], so [B_n f] is a
    polynomial function. For [x ∈ [0, 1]], if [|f| ≤ M] on [[0, 1]] and
    [|f y - f z| < eps] whenever [|y - z| < d] there, then
    [|f y - f x| ≤ eps + 2 M (y - x)² / d²] for every [y ∈ [0, 1]], and
    the binomial variance [x (1 - x) / n] of [k / n] gives
    [|B_n f x - f x| ≤ eps + 2 M / (d² n)].

    Original, following Bernstein's probabilistic proof of the
    Weierstrass theorem (1912) as in Feller, *An Introduction to
    Probability Theory and Its Applications*, vol. II, section VII.2,
    for the statements; the masses and moments are
    [Probability/BinomialMoments]'s.

    Contents:
    1. Bernstein polynomials are polynomial functions
    2. Binomial expectations
    3. The error bound

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist
  Archimedean Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PolyFun UniformContinuity.
From Quince.Probability Require Import BinomialMoments.

Local Open Scope hierarchy_scope.

Section Bernstein.

  Context `{Funext}.

  (** * 1. Bernstein polynomials are polynomial functions *)

  Lemma binp_polyfun `{ua : Univalence} (n k : nat) : IsPolyFun (fun x => binp x n k).
  Proof.
    revert k. induction n as [| n IH]; intros [| k].
    - exact (polyfun_const 1).
    - exact (polyfun_const 0).
    - exact (polyfun_mult _ _ (polyfun_minus _ _ (polyfun_const 1) polyfun_id) (IH 0%nat)).
    - exact (polyfun_plus _ _ (polyfun_mult _ _ polyfun_id (IH k))
               (polyfun_mult _ _ (polyfun_minus _ _ (polyfun_const 1) polyfun_id) (IH (S k)))).
  Qed.

  Definition bernstein `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (n : nat) (x : R) : R
    := bin_expect x n (fun k => f (INR k / INR n)).

  Example bernstein_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (x : R) : bernstein f 0 x = 0 + f (0 / 0) * 1 := idpath.

  Theorem bernstein_polyfun `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (n : nat) : IsPolyFun (bernstein f n).
  Proof.
    exact (polyfun_sum (fun k x => f (INR k / INR n) * binp x n k)
             (fun k => polyfun_scal _ _ (binp_polyfun n k)) n).
  Qed.

  (** * 2. Binomial expectations *)

  Context (x : R) (x0 : 0 ≤ x) (x1 : x ≤ 1).

  Lemma bin_expect_le `{ua : Univalence}
      (n : nat) (g h : nat -> R) (e : forall k, (k <= n)%nat -> g k ≤ h k)
    : bin_expect x n g ≤ bin_expect x n h.
  Proof.
    apply sum_Rle. intros k hk. exact (Rmult_le_compat_r _ _ _ (binp_nonneg x x0 x1 n k) (e k hk)).
  Qed.

  Lemma bin_expect_minus_const `{ua : Univalence} (n : nat) (g : nat -> R) (c : R)
    : bin_expect x n (fun k => g k - c) = bin_expect x n g - c.
  Proof.
    transitivity (bin_expect x n g + - c * bin_expect x n (fun _ => 1)).
    - rewrite <- (bin_expect_scal _), <- (bin_expect_plus _). apply bin_expect_ext. intros k. cring_paths.
    - rewrite (bin_total _). cring_paths.
  Qed.

  Lemma bin_expect_sq_dev `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : bin_expect x (S m) (fun k => (INR k / INR (S m) - x) * (INR k / INR (S m) - x))
      = x * (1 - x) / INR (S m).
  Proof.
    pose proof (Rlt_neq _ (INR_S_pos m)) as nz.
    assert (e : forall k, (INR k / INR (S m) - x) * (INR k / INR (S m) - x)
                          = / (INR (S m) * INR (S m))
                            * ((INR k - INR (S m) * x) * (INR k - INR (S m) * x))).
    { intros k. cfield_paths. exact nz. }
    rewrite (bin_expect_ext x _ _ _ e), (bin_expect_scal _), (bin_variance _). cfield_paths. exact nz.
  Qed.

  (** * 3. The error bound *)

  Context (f : R -> R) (M : R) (eps d : R) (d0 : 0 < d).

  Lemma eps_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : modulus_upto f 0 1 eps d) : 0 ≤ eps.
  Proof.
    pose proof (hd x x x0 x1 x0 x1) as c. rewrite !Rdist_eq in c. exact (Rlt_le_incl _ _ (c d0)).
  Qed.

  (** Near [x] the modulus bounds the difference; far from it, [2 M] does. *)
  Lemma near_or_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall y, 0 ≤ y -> y ≤ 1 -> Rabs (f y) ≤ M) (hd : modulus_upto f 0 1 eps d)
      (y : R) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    : Rabs (f y - f x) ≤ eps + 2 * M / (d * d) * ((y - x) * (y - x)).
  Proof.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hM x x0 x1)) as M0.
    assert (dd : 0 < d * d) by exact (Rmult_lt_0_compat _ _ d0 d0).
    assert (K0 : 0 ≤ 2 * M / (d * d)).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ dd))]. }
    pose proof (Rmult_le_pos _ _ K0 (Rle_0_sqr (y - x))) as q0.
    destruct (Rle_lt_dec d (Rabs (y - x))) as [far | near].
    - assert (t : Rabs (f y - f x) ≤ 2 * M).
      { refine (Rle_trans _ _ _ (Rabs_triang (f y) (- f x)) _). rewrite Rabs_Ropp.
        pose proof (hM y y0 y1). pose proof (hM x x0 x1). linarith. }
      assert (s : d * d ≤ (y - x) * (y - x)).
      { assert (e : (y - x) * (y - x) = Rabs (y - x) * Rabs (y - x)).
        { rewrite <- Rabs_mult. symmetry. exact (Rabs_right _ (Rle_0_sqr _)). }
        rewrite e. refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ d0) far) _).
        exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) far). }
      pose proof (Rmult_le_compat_l _ _ _ K0 s) as u.
      assert (e : 2 * M / (d * d) * (d * d) = 2 * M).
      { cfield_paths. exact (Rlt_neq _ d0). }
      rewrite e in u. pose proof (eps_nonneg hd). linarith.
    - pose proof (hd y x y0 y1 x0 x1 near) as c. unfold Rdist in c. linarith.
  Qed.

  Theorem bernstein_error `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall y, 0 ≤ y -> y ≤ 1 -> Rabs (f y) ≤ M) (hd : modulus_upto f 0 1 eps d) (m : nat)
    : Rabs (bernstein f (S m) x - f x) ≤ eps + 2 * M / (d * d) / INR (S m).
  Proof.
    pose (K := 2 * M / (d * d)). change (Rabs (bernstein f (S m) x - f x) ≤ eps + K / INR (S m)).
    pose (g := fun k => f (INR k / INR (S m)) - f x).
    pose (s := fun k => (INR k / INR (S m) - x) * (INR k / INR (S m) - x)).
    pose proof (INR_S_pos m) as n0.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hM x x0 x1)) as M0.
    assert (dd : 0 < d * d) by exact (Rmult_lt_0_compat _ _ d0 d0).
    assert (K0 : 0 ≤ K).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ dd))]. }
    assert (pk : forall k, (k <= S m)%nat -> Rabs (g k) ≤ eps * 1 + K * s k).
    { intros k hk.
      assert (y0 : 0 ≤ INR k / INR (S m))
        by exact (Rmult_le_pos _ _ (INR_nonneg k) (Rlt_le_incl _ _ (Rinv_pos _ n0))).
      assert (y1 : INR k / INR (S m) ≤ 1).
      { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ n0)) (INR_le _ _ hk)) as q.
        assert (e : INR (S m) * / INR (S m) = 1) by (cfield_paths; exact (Rlt_neq _ n0)).
        rewrite e in q. exact q. }
      assert (e : eps * 1 = eps) by cring_paths. rewrite e.
      exact (near_or_far hM hd _ y0 y1). }
    assert (sm : bin_expect x (S m) (fun k => eps * 1 + K * s k)
                 = eps + K * (x * (1 - x) / INR (S m))).
    { rewrite (bin_expect_plus x (S m) (fun _ => eps * 1) (fun k => K * s k)),
        (bin_expect_scal x (S m) eps (fun _ => 1)), (bin_expect_scal x (S m) K s), (bin_total _).
      unfold s. rewrite bin_expect_sq_dev. cring_paths. }
    assert (xb : K * (x * (1 - x) / INR (S m)) ≤ K / INR (S m)).
    { assert (e : K * (x * (1 - x) / INR (S m)) = K / INR (S m) * (x * (1 - x))) by cring_paths.
      rewrite e. assert (e1 : K / INR (S m) = K / INR (S m) * 1) by cring_paths.
      assert (h1 : x * (1 - x) ≤ 1).
      { pose proof (Rle_0_sqr x). assert (e2 : x * (1 - x) = x - x * x) by cring_paths.
        rewrite e2. linarith. }
      pose proof (Rmult_le_compat_l _ _ _
                    (Rmult_le_pos _ _ K0 (Rlt_le_incl _ _ (Rinv_pos _ n0))) h1) as q.
      rewrite <- e1 in q. exact q. }
    assert (up : bin_expect x (S m) g ≤ bin_expect x (S m) (fun k => eps * 1 + K * s k)).
    { apply bin_expect_le. intros k hk. exact (Rle_trans _ _ _ (Rle_abs _) (pk k hk)). }
    assert (lo : bin_expect x (S m) (fun k => - g k)
                 ≤ bin_expect x (S m) (fun k => eps * 1 + K * s k)).
    { apply bin_expect_le. intros k hk. pose proof (Rabs_opp_le (g k)). pose proof (pk k hk).
      linarith. }
    assert (ng : bin_expect x (S m) (fun k => - g k) = - bin_expect x (S m) g).
    { transitivity (- (1 : R) * bin_expect x (S m) g); [| cring_paths].
      rewrite <- (bin_expect_scal _). apply bin_expect_ext. intros k. cring_paths. }
    rewrite ng, sm in lo. rewrite sm in up.
    unfold bernstein. rewrite <- bin_expect_minus_const.
    change (Rabs (bin_expect x (S m) g) ≤ eps + K / INR (S m)). apply Rabs_le; linarith.
  Qed.

End Bernstein.
