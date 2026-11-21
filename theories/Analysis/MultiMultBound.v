(** Bounds and sums for products and finite sums of power series in several variables. If
    [|a_α| r^|α| ≤ A] and [|b_β| r^|β| ≤ B], the product [a · b] satisfies
    [|(a · b)_γ| s^|γ| ≤ (2 A) (2 B)] at [s = r / (2 (n + 1))] ([mps_mult_bound]): at the
    point [(s, …, s)], of norm [n s ≤ r / 2], each factor converges absolutely with sum at
    most twice its bound ([mps_abs_cv_half]), the product of the sums bounds the sum of [|a · b|], and a
    coefficient of a non-negative series is bounded by its sum. A finite sum of families has
    the finite sum of their sums ([mps_sum_sum_fin]), and a scaled finite sum is bounded by
    the sum of its terms' bounds ([sum_fin_abs_scale_le]).

    Original, written for docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants,
    sub-node (h1a): the right sides of the quasilinear form are built from such products and
    sums.

    Contents:
    1. Finite sums of families
    2. The product of two bounded families is bounded
    3. Scaled finite sums

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiCauchyProduct.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiPowerSum.
Local Open Scope hierarchy_scope.

(** * 1. Finite sums of families *)

Lemma mps_sum_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (x : Fin n -> R)
  : forall (k : nat) (a : Fin k -> (Fin n -> nat) -> R) (s : Fin k -> R),
    (forall i, mps_sum (a i) x (s i))
    -> mps_sum (fun α => sum_fin k (fun i => a i α)) x (sum_fin k s).
Proof.
  intros k; induction k as [| k IH]; intros a s h.
  - pose proof (mps_sum_scal 0 mone x 1 (mps_sum_mone x)) as h0.
    assert (e : 0 * 1 = sum_fin 0 s) by (change (0 * 1 = 0); cring_paths).
    rewrite e in h0. refine (infinite_sum_ext _ _ _ (fun d => _) h0).
    apply msum_ext; intros α _. change ((0 * mone α) * mpow x α = 0 * mpow x α). cring_paths.
  - exact (mps_sum_plus _ _ x _ _ (IH (fun i => a (inl i)) (fun i => s (inl i)) (fun i => h (inl i)))
             (h (inr tt))).
Qed.

(** * 2. The product of two bounded families is bounded *)

(** On the half diamond [2 Σ |x_i| ≤ r], a family with [|a_α| r^|α| ≤ M] converges
    absolutely with sum at most [2 M]. *)
Lemma mps_abs_cv_half `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
    (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (x : Fin n -> R)
    (hx : 2 * sum_fin n (fun i => Rabs (x i)) ≤ r)
  : {S : R & (infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) S
              * (S ≤ 2 * M))%type}.
Proof.
  pose proof (sum_fin_nonneg n (fun i => Rabs (x i)) (fun i => Rabs_pos _)) as h0.
  assert (hD : sum_fin n (fun i => Rabs (x i)) < r) by linarith.
  assert (rn : r <> 0) by (intros p; rewrite p in hr; linarith).
  set (t := sum_fin n (fun i => Rabs (x i)) / r).
  assert (et : t * r = sum_fin n (fun i => Rabs (x i))) by (unfold t; cfield_paths; exact rn).
  assert (ht : 2 * t ≤ 1).
  { refine (Rmult_le_reg_r _ _ r hr _).
    assert (e1 : 2 * t * r = 2 * (t * r)) by cring_paths. rewrite e1, et. linarith. }
  assert (hM0 : 0 ≤ M)
    by exact (Rle_trans _ _ _ (Rmult_le_pos _ _ (Rabs_pos _) (pow_le _ _ (Rlt_le_incl _ _ hr)))
                (hM (fun _ => 0%nat))).
  destruct (mps_abs_cv a r M hr hM x hD) as [S [hS le]].
  exists S. split; [exact hS |]. change (S ≤ M * / (1 - t)) in le.
  (* [M / (1 − t) ≤ 2 M], since [1 − t ≥ 1 / 2]. *)
  assert (w0 : 0 < 1 - t) by linarith.
  assert (w1 : 1 - t <> 0) by (intros p; rewrite p in w0; linarith).
  assert (e1 : 2 * M = M * / (1 - t) * (2 * (1 - t))) by (cfield_paths; exact w1).
  assert (e2 : M * / (1 - t) = M * / (1 - t) * 1) by cring_paths.
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hM0 (Rlt_le_incl _ _ (Rinv_pos _ w0)))
                (ltac:(linarith) : 1 ≤ 2 * (1 - t))).
  linarith.
Qed.

Theorem mps_mult_bound `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (a b : (Fin n -> nat) -> R) (r A B : R) (hr : 0 < r)
    (hA : forall α, Rabs (a α) * pow r (mdeg α) ≤ A)
    (hB : forall β, Rabs (b β) * pow r (mdeg β) ≤ B) (γ : Fin n -> nat)
  : Rabs (mconv n a b γ) * pow (r / (2 * (INR n + 1))) (mdeg γ) ≤ (2 * A) * (2 * B).
Proof.
  pose proof (INR_nonneg n). set (s := r / (2 * (INR n + 1))).
  assert (hs : 0 < s) by (refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)); linarith).
  assert (er : 2 * (INR n + 1) * s = r).
  { unfold s. cfield_paths. split; intros p; linarith. }
  (* The point [(s, …, s)] has norm [n s ≤ r / 2]. *)
  assert (hD : 2 * sum_fin n (fun i => Rabs ((fun _ : Fin n => s) i)) ≤ r).
  { rewrite (Rabs_right _ (Rlt_le_incl _ _ hs)), sum_fin_const, <- INR_of_nat.
    assert (e2 : 2 * (INR n + 1) * s = 2 * (INR n * s) + 2 * s) by cring_paths. linarith. }
  destruct (mps_abs_cv_half a r A hr hA _ hD) as [SA [hSA leA]].
  destruct (mps_abs_cv_half b r B hr hB _ hD) as [SB [hSB leB]].
  destruct (mps_mult_abs_cv a b _ SA SB hSA hSB) as [S [hS leS]].
  assert (ex : (fun i : Fin n => Rabs ((fun _ : Fin n => s) i)) = (fun _ => s)).
  { apply path_forall; intros i. exact (Rabs_right _ (Rlt_le_incl _ _ hs)). }
  rewrite ex in hS.
  pose proof (mps_coef_bound (fun γ => Rabs (mconv n a b γ)) (fun _ => Rabs_pos _) s
                (Rlt_le_incl _ _ hs) S hS γ) as hc.
  pose proof (infinite_sum_nonneg _ _ (fun d => mhom_abs_nonneg a d _) hSA) as SA0.
  pose proof (infinite_sum_nonneg _ _ (fun d => mhom_abs_nonneg b d _) hSB) as SB0.
  pose proof (Rmult_le_compat_r _ _ _ SB0 leA).
  pose proof (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ SA0 leA) leB).
  cbn beta in hc. linarith.
Qed.

(** * 3. Scaled finite sums *)

(** A finite sum scaled by [p ≥ 0] is bounded by the sum of bounds of its scaled terms. *)
Lemma sum_fin_abs_scale_le `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (hp : 0 ≤ p)
  : forall (k : nat) (g G : Fin k -> R), (forall i, Rabs (g i) * p ≤ G i)
    -> Rabs (sum_fin k g) * p ≤ sum_fin k G.
Proof.
  intros k; induction k as [| k IH]; intros g G h.
  - change (Rabs 0 * p ≤ 0). rewrite Rabs_R0. assert (e : 0 * p = 0) by cring_paths.
    rewrite e. exact (Rle_refl _).
  - change (Rabs (sum_fin k (fun i => g (inl i)) + g (inr tt)) * p
            ≤ sum_fin k (fun i => G (inl i)) + G (inr tt)).
    pose proof (Rmult_le_compat_r _ _ _ hp (Rabs_triang (sum_fin k (fun i => g (inl i)))
                                              (g (inr tt)))).
    pose proof (IH (fun i => g (inl i)) (fun i => G (inl i)) (fun i => h (inl i))).
    pose proof (h (inr tt)).
    assert (e : (Rabs (sum_fin k (fun i => g (inl i))) + Rabs (g (inr tt))) * p
                = Rabs (sum_fin k (fun i => g (inl i))) * p + Rabs (g (inr tt)) * p)
      by cring_paths.
    linarith.
Qed.
