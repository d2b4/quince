(** Massart's maximal inequality for absolute signed sums. For [N]
    vectors [a_i] on [m] coordinates with [Σ_j a_ij² ≤ r²],
    [E_σ max_i |Σ_j σ_j a_ij| ≤ r √(2 ln (2N))]; with every
    [|a_ij| ≤ c] this is [c √(2 m ln (2N))]. VC dimension's uniform
    convergence and Rademacher complexity's finite-class bound both
    average such a maximum over the signs.

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the proof of Lemma
    26.8 (Massart), p. 380, read on the rendered page, applied to the
    [2N] vectors [± a_i], whose largest signed sum is the largest
    absolute one. As in the book, [e^{λ max}] is below the sum of the
    [e^{λ ⟨σ, ± a_i⟩}], Jensen's inequality moves the average inside the
    logarithm, each exponential moment is at most [e^{λ² r² / 2}], and
    [λ = √(2 ln (2N)) / r]. Not the book's statement: it centres the
    vectors and bounds the maximum of [⟨σ, a⟩], not of its absolute
    value; [max] here is [FiniteMax.fmax], a maximum with [0], which is
    harmless for absolute values.

    Contents:
    1. The exponential of an absolute value
    2. Massart's inequality

    Layer: Learning.
    Dependencies: Learning SignAverage; Probability FiniteSpace,
    Expectation; Analysis Exp, Ln, Sqrt, FiniteMax; Combinatorics
    FiniteTypes, FiniteClosure, FiniteSum, FiniteSumRing, ListSum; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, Archimedean;
    Numbers Linarith; Hierarchy FinSets, Operations, Notations; HoTT
    Basics, Types, Truncations.Core, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt FiniteMax.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum
  FiniteSumRing ListSum.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage.

Local Open Scope hierarchy_scope.

(** * 1. The exponential of an absolute value *)

(** [e^{λ|x|} ≤ e^{λx} + e^{-λx}] for [λ ≥ 0]. *)
Lemma exp_abs_le (lam x : R) (hl : 0 ≤ lam)
  : exp (lam * Rabs x) ≤ exp (lam * x) + exp (- (lam * x)).
Proof.
  destruct (Rle_lt_dec 0 x) as [hx | hx].
  - rewrite (Rabs_right _ hx). pose proof (exp_pos (- (lam * x))). linarith.
  - rewrite (Rabs_left1 _ (Rlt_le_incl _ _ hx)).
    assert (e : lam * - x = - (lam * x)) by ring_paths. rewrite e.
    pose proof (exp_pos (lam * x)). linarith.
Qed.

(** * 2. Massart's inequality *)

Section Massart.

  Context `{Funext} `{ExcludedMiddle} {I : Type} `{Finite I} (m : nat)
    (a : I -> Fin m -> R) (hI : (0 < fcard I)%nat).

  (** The largest absolute signed sum. *)
  Let M (s : Fin m -> Bool) : R := fmax (fun i => Rabs (signed_sum s (a i))).

  (** For each [λ > 0], the bound before [λ] is chosen. *)
  Lemma massart_abs_lam (r lam : R) (hl : 0 < lam)
    (hr : forall i, sum_fin m (fun j => a i j * a i j) ≤ r * r)
    : expect (sign_space m) M ≤ (ln (2 * INR (fcard I)) + lam * lam * (r * r) / 2) / lam.
  Proof.
    set (N := INR (fcard I)).
    assert (hN : 1 ≤ N) by (refine (Rle_rewrite_l _ (INR_le 1 _ hI)); cbn; ring_paths).
    set (x := fun s i => signed_sum (m := m) s (a i)).
    (* The sum of [e^{±λ x_i}] over the [2N] vectors [± a_i]. *)
    set (S := fun s : Fin m -> Bool
                => fsum (fun i => exp (lam * x s i) + exp (- (lam * x s i)))).
    assert (hS : forall s, 2 * N ≤ S s).
    { intro s. refine (Rle_trans _ (fsum (fun _ : I => 2)) _ _ _).
      - rewrite fsum_const, <- INR_of_nat. refine (Rle_rewrite_r _ (Rle_refl _)).
        unfold N. ring_paths.
      - apply fsum_le; intro i.
        pose proof (exp_ineq1_le (lam * x s i)). pose proof (exp_ineq1_le (- (lam * x s i))).
        linarith. }
    assert (hSpos : forall s, 0 < S s) by (intro s; pose proof (hS s); linarith).
    assert (hlinv : 0 < / lam) by exact (Rinv_pos _ hl).
    (* The maximum below the log of the sum. *)
    assert (hM : forall s, lam * M s ≤ ln (S s)).
    { intro s.
      assert (hM' : M s ≤ ln (S s) * / lam).
      { apply fmax_le.
        - apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ hlinv)].
          rewrite <- ln_1. apply ln_le; [exact Rlt_0_1 |]. pose proof (hS s). linarith.
        - intro i. change (signed_sum s (a i)) with (x s i).
          assert (h1 : lam * Rabs (x s i) ≤ ln (S s)).
          { apply exp_le_inv. rewrite (exp_ln _ (hSpos s)).
            refine (Rle_trans _ _ _ (exp_abs_le lam (x s i) (Rlt_le_incl _ _ hl)) _).
            exact (fsum_term_le (fun i => exp (lam * x s i) + exp (- (lam * x s i)))
                     (fun i => Rlt_le_incl _ _ (Rplus_lt_0_compat _ _ (exp_pos _) (exp_pos _)))
                     i). }
          refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hlinv) h1)).
          field_paths. exact (Rlt_Req_neq' _ hl). }
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl) hM')).
      field_paths. exact (Rlt_Req_neq' _ hl). }
    (* The average of the sum, by the exponential moment. *)
    set (B := exp (lam * lam * (r * r) / 2)).
    assert (hmgf : forall (l : R) i, l * l = lam * lam ->
              expect (sign_space m) (fun s => exp (l * x s i)) ≤ B).
    { intros l i el. refine (Rle_trans _ _ _ (sign_mgf m (a i) l) _). apply exp_le.
      rewrite el. apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)) |].
      apply Rmult_le_compat_l; [exact (Rle_0_sqr lam) | exact (hr i)]. }
    assert (hES : expect (sign_space m) S ≤ 2 * N * B).
    { unfold S. rewrite expect_fsum.
      refine (Rle_trans _ (fsum (fun _ : I => B + B)) _ (fsum_le _ _ _) _).
      - intro i. rewrite expect_plus. apply Rplus_le_compat.
        + exact (hmgf lam i idpath).
        + refine (Rle_rewrite_l _ (hmgf (- lam) i _)); [| ring_paths].
          apply ap, path_forall; intro s. apply ap. ring_paths.
      - rewrite fsum_const, <- INR_of_nat. refine (Rle_rewrite_r _ (Rle_refl _)).
        unfold N. ring_paths. }
    assert (hES0 : 0 < expect (sign_space m) S).
    { refine (Rlt_le_trans _ _ _ Rlt_0_1 _).
      refine (Rle_rewrite_l (expect_const (sign_space m) 1) (expect_le _ _ _ _)).
      intro s. pose proof (hS s). linarith. }
    (* Jensen's inequality for [ln]. *)
    assert (hJ : expect (sign_space m) (fun s => ln (S s)) ≤ ln (expect (sign_space m) S)).
    { rewrite <- (ln_exp (expect (sign_space m) (fun s => ln (S s)))).
      apply ln_le; [exact (exp_pos _) |].
      refine (Rle_trans _ _ _ (exp_expect_le _) (Rle_rewrite_l _ (Rle_refl _))).
      apply ap, path_forall; intro s. exact (exp_ln _ (hSpos s))^. }
    assert (hL : lam * expect (sign_space m) M ≤ ln (2 * N) + lam * lam * (r * r) / 2).
    { rewrite <- expect_scal.
      refine (Rle_trans _ _ _ (expect_le (sign_space m) _ (fun s => ln (S s)) hM)
                (Rle_trans _ _ _ hJ _)).
      refine (Rle_trans _ _ _ (ln_le _ _ hES0 hES) (Rle_rewrite_l _ (Rle_refl _))).
      unfold B. assert (hN2 : 0 < 2 * N) by linarith.
      rewrite (ln_mult _ _ hN2 (exp_pos _)), ln_exp. reflexivity. }
    refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hlinv) hL)).
    field_paths. exact (Rlt_Req_neq' _ hl).
  Qed.

  (** Lemma 26.8 for the vectors [± a_i]. *)
  Theorem massart_abs (r : R) (hr0 : 0 ≤ r)
    (hr : forall i, sum_fin m (fun j => a i j * a i j) ≤ r * r)
    : expect (sign_space m) (fun s => fmax (fun i => Rabs (signed_sum s (a i))))
      ≤ r * sqrt (2 * ln (2 * INR (fcard I))).
  Proof.
    change (expect (sign_space m) M ≤ r * sqrt (2 * ln (2 * INR (fcard I)))).
    set (L := ln (2 * INR (fcard I))).
    assert (hL : 0 < L).
    { unfold L. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
      pose proof (INR_le 1 _ hI) as h. cbn in h. linarith. }
    destruct (Rle_lt_dec r 0) as [hr1 | hr1].
    - (* [r = 0]: the bound [L / λ] for every [λ > 0]. *)
      assert (er : r = 0) by exact (Rle_antisym _ _ hr1 hr0).
      rewrite er. refine (Rle_rewrite_r (y := 0) _ _); [ring_paths |].
      destruct (Rle_lt_dec (expect (sign_space m) M) 0) as [h0 | he]; [exact h0 |].
      set (eps := expect (sign_space m) M) in he.
      assert (hL1 : 0 < L + 1) by linarith.
      assert (hlam : 0 < (L + 1) / eps) by exact (Rmult_lt_0_compat _ _ hL1 (Rinv_pos _ he)).
      pose proof (massart_abs_lam r _ hlam hr) as hb.
      change (ln (2 * INR (fcard I))) with L in hb.
      assert (e : (L + (L + 1) / eps * ((L + 1) / eps) * (r * r) / 2) / ((L + 1) / eps)
                  = eps - eps / (L + 1)).
      { rewrite er. field_paths.
        repeat split; apply Rlt_Req_neq'; first [assumption | exact Rlt_0_2]. }
      rewrite e in hb. pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ hL1)).
      elim (Rlt_irrefl eps). unfold eps at 1. linarith.
    - (* [r > 0]: the book's [λ = √(2 L) / r]. *)
      set (q := sqrt (2 * L)).
      assert (hq : 0 < q) by (apply sqrt_lt_pos; linarith).
      assert (eq : L = q * q / 2).
      { unfold q. rewrite sqrt_sqrt; [| linarith].
        field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
      assert (hlam : 0 < q / r) by exact (Rmult_lt_0_compat _ _ hq (Rinv_pos _ hr1)).
      pose proof (massart_abs_lam r _ hlam hr) as hb.
      refine (Rle_rewrite_r _ hb).
      change (ln (2 * INR (fcard I))) with L. rewrite eq. field_paths.
      repeat split; apply Rlt_Req_neq'; first [assumption | exact Rlt_0_2].
  Qed.

End Massart.

(** With every [|a_ij| ≤ c], [E_σ max_i |Σ_j σ_j a_ij| ≤ c √(2 m ln (2N))]. *)
Theorem sign_max_abs `{Funext} `{ExcludedMiddle} {I : Type} `{Finite I} (m : nat)
  (a : I -> Fin m -> R) (c : R) (hI : (0 < fcard I)%nat)
  (hc : forall i j, Rabs (a i j) ≤ c)
  : expect (sign_space m) (fun s => fmax (fun i => Rabs (signed_sum s (a i))))
    ≤ c * sqrt (2 * INR m * ln (2 * INR (fcard I))).
Proof.
  set (L := ln (2 * INR (fcard I))).
  assert (hL : 0 ≤ L).
  { unfold L. rewrite <- ln_1. apply ln_le; [exact Rlt_0_1 |].
    pose proof (INR_le 1 _ hI) as h. cbn in h. linarith. }
  destruct m as [| k].
  - (* No coordinates: both sides are [0]. *)
    assert (e1 : expect (sign_space 0) (fun s => fmax (fun i => Rabs (signed_sum s (a i)))) = 0).
    { refine (_ @ expect_const (sign_space 0) 0). apply ap, path_forall; intro s.
      exact (fmax_ext _ _ (fun i => Rabs_R0) @ fmax_zero). }
    assert (e2 : c * sqrt (2 * INR 0 * L) = 0).
    { assert (e3 : 2 * INR 0 * L = 0) by (cbn; ring_paths). rewrite e3, sqrt_0. ring_paths. }
    rewrite e1, e2. exact (Rle_refl _).
  - assert (hc0 : 0 ≤ c).
    { pose proof (merely_equiv_fin I) as en. strip_truncations.
      revert en hI. generalize (fcard I). intros n en hI.
      destruct n as [| n]; [elim (not_lt_zero_r _ hI) |].
      exact (Rle_trans _ _ _ (Rabs_pos _) (hc (en^-1 (inr tt)) (inr tt))). }
    assert (hsqr : forall u, 0 ≤ u -> u ≤ c -> u * u ≤ c * c).
    { intros u hu huc.
      exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hu huc) (Rmult_le_compat_r _ _ _ hc0 huc)). }
    assert (hsq : forall i j, a i j * a i j ≤ c * c).
    { intros i j. pose proof (hc i j) as h.
      destruct (Rle_lt_dec 0 (a i j)) as [h0 | h0].
      - rewrite (Rabs_right _ h0) in h. exact (hsqr _ h0 h).
      - rewrite (Rabs_left1 _ (Rlt_le_incl _ _ h0)) in h.
        assert (h1 : 0 ≤ - a i j) by linarith.
        refine (Rle_rewrite_l _ (hsqr _ h1 h)). ring_paths. }
    assert (hk : 0 ≤ INR k.+1) by exact (Rlt_le_incl _ _ (INR_S_pos k)).
    set (r := c * sqrt (INR k.+1)).
    assert (hr0 : 0 ≤ r) by exact (Rmult_le_pos _ _ hc0 (sqrt_pos _)).
    assert (hr : forall i, sum_fin k.+1 (fun j => a i j * a i j) ≤ r * r).
    { intro i.
      refine (Rle_trans _ (sum_fin k.+1 (fun _ => c * c)) _ (sum_fin_le _ _ _ (hsq i)) _).
      rewrite sum_fin_const, <- INR_of_nat. refine (Rle_rewrite_r _ (Rle_refl _)).
      unfold r.
      assert (e : sqrt (INR k.+1) * sqrt (INR k.+1) = INR k.+1) by exact (sqrt_sqrt _ hk).
      refine (_ @ ap (fun y => c * c * y) e^ @ _); ring_paths. }
    refine (Rle_trans _ _ _ (massart_abs k.+1 a hI r hr0 hr) (Rle_rewrite_l _ (Rle_refl _))).
    unfold r. change (ln (2 * INR (fcard I))) with L.
    assert (e : 2 * INR k.+1 * L = INR k.+1 * (2 * L)) by ring_paths.
    rewrite e, (sqrt_mult_nonneg _ _ hk (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) hL)).
    ring_paths.
Qed.
