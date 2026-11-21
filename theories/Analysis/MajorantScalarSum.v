(** The sums of the scalar majorant series of [MajorantScalar.v]. Under the hypotheses of
    [ck_major_bound], with [s ≥ 0], the coefficients of [w], [v] and [X] are bounded at
    [s] ([ck_major_w_bounded], [ck_major_v_bounded], [ck_major_X_bounded]), so their
    series converge for [|σ| < s]. For functions [w], [v] given there as the sums, the
    series of [X] sums to [x_1 σ + m v (σ)] ([ck_major_X_sum]); by Mertens the sums
    satisfy [w = c_1 X + c_2 X w + c_3 w²] ([ck_major_identity]); [|w (σ)| ≤ ω] and
    [|X (σ)| ≤ s (x_1 + m ω)] ([ck_major_sum_abs]); and [v' = w] ([ck_major_deriv]).
    [MajorantScalarCoefSum.v] specialises them to the constants of [ck_major_coef].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Theorem 18, (49)–(51), p. 10, by the route of
    docs/hints/28-pde.md, steps 6–7. Differences: the majorant is one geometric series in
    one linear form, not the product (46), so (49) becomes the polynomial identity above;
    and the source solves (49) for [∂_σ v] as a power series (50)–(51) and appeals to
    Cauchy's theorem, while here the series of [MajorantScalar.v] is summed directly,
    with the bound of [MajorantScalarBound.v] for convergence.

    Contents:
    1. Partial sums bound the sum
    2. Convergence
    3. The sums

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import LimitAlgebra.
From Quince.Analysis Require Import LimitOrder.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Radius.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import PowerSeries.
From Quince.Analysis Require Import CauchyProduct.
From Quince.Analysis Require Import MajorantBound.
From Quince.Analysis Require Import MajorantScalar.
From Quince.Analysis Require Import MajorantScalarBound.

Local Open Scope hierarchy_scope.

(** * 1. Partial sums bound the sum *)

(** If the partial sums of [Σ a_k t^k] with [a ≥ 0] are at most [B], then so is the sum
    of [Σ |a_k σ^k|] for [|σ| ≤ t]. *)
Lemma ps_abs_sum_le `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
  (ha : forall k, 0 ≤ a k) (t B : R) (hB : forall N, ps_partial a N t ≤ B) (σ : R)
  (hσ : Rabs σ ≤ t) (S : R) (hS : infinite_sum (fun k => Rabs (a k * pow σ k)) S)
  : S ≤ B.
Proof.
  refine (Un_cv_le _ (fun _ => B) _ _ hS (Un_cv_const B) (fun N => _)).
  refine (Rle_trans _ _ _ _ (hB N)). unfold ps_partial. apply sum_Rle. intros k _.
  rewrite Rabs_ps_term, (Rabs_right _ (ha k)).
  exact (Rmult_le_compat_l _ _ _ (ha k) (pow_incr _ _ k (Rabs_pos σ) hσ)).
Qed.

Section Sums.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (c1 c2 c3 x1 m : R)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (hx : 0 ≤ x1) (hm : 0 ≤ m)
    (ω s : R) (hω : 0 ≤ ω) (hs : 0 ≤ s) (hc3 : 2 * (c3 * ω) ≤ 1)
    (hξ : 2 * ((c1 + c2 * ω) * (x1 + m * ω) * s) ≤ ω).

  Local Notation cw := (ck_major_w c1 c2 c3 x1 m).
  Local Notation cv := (ck_major_v c1 c2 c3 x1 m).
  Local Notation cX := (ck_major_X c1 c2 c3 x1 m).
  Local Notation hw := (ck_major_w_nonneg c1 c2 c3 x1 m h1 h2 h3 hx hm).
  Local Notation hX := (ck_major_X_nonneg c1 c2 c3 x1 m h1 h2 h3 hx hm).
  Local Notation hB := (ck_major_bound c1 c2 c3 x1 m h1 h2 h3 hx hm ω s hω hs hc3 hξ).

  (** * 2. Convergence *)

  Lemma ck_major_X_partial (N : nat) : ps_partial cX N s ≤ s * (x1 + m * ω).
  Proof.
    destruct N as [|N].
    - change (0 + 0 * 1 ≤ s * (x1 + m * ω)).
      pose proof (Rmult_le_pos _ _ hm hω).
      assert (h : 0 ≤ x1 + m * ω) by linarith.
      pose proof (Rmult_le_pos _ _ hs h). linarith.
    - refine (Rle_trans _ _ _ (ck_major_Xof_partial c1 c2 c3 x1 m h1 h2 h3 hx hm cw hw s hs N)
                _).
      apply Rmult_le_compat_l; [exact hs |].
      pose proof (Rmult_le_compat_l _ _ _ hm (hB N)). linarith.
  Qed.

  Lemma ck_major_w_bounded : ps_bounded cw s.
  Proof.
    refine (tr (ω; fun k => _)). rewrite (Rabs_right _ (hw k)).
    exact (fst (ck_major_bounded c1 c2 c3 x1 m h1 h2 h3 hx hm ω s hω hs hc3 hξ k)).
  Qed.

  Lemma ck_major_v_bounded : ps_bounded cv s.
  Proof.
    refine (tr (s * ω; fun k => _)).
    rewrite (Rabs_right _ (ck_major_v_nonneg c1 c2 c3 x1 m h1 h2 h3 hx hm k)).
    exact (snd (ck_major_bounded c1 c2 c3 x1 m h1 h2 h3 hx hm ω s hω hs hc3 hξ k)).
  Qed.

  Lemma ck_major_X_bounded : ps_bounded cX s.
  Proof.
    refine (tr (s * (x1 + m * ω); fun k => _)). rewrite (Rabs_right _ (hX k)).
    refine (Rle_trans _ _ _ _ (ck_major_X_partial k)). destruct k as [|k].
    - change (cX 0%nat * pow s 0%nat ≤ 0 + cX 0%nat * pow s 0%nat). linarith.
    - pose proof (ps_partial_nonneg cX hX s hs k) as P.
      unfold ps_partial in *. rewrite tech5. linarith.
  Qed.

  (** * 3. The sums *)

  Context (w v : R -> R)
    (hwsum : forall σ, Rabs σ < s -> infinite_sum (fun k => cw k * pow σ k) (w σ))
    (hvsum : forall σ, Rabs σ < s -> infinite_sum (fun k => cv k * pow σ k) (v σ)).

  Lemma ck_major_X_partial_eq (σ : R) (N : nat)
    : sum_f_R0 (fun k => cX k * pow σ k) (S N)
      = x1 * σ + m * sum_f_R0 (fun k => cv k * pow σ k) (S N).
  Proof.
    induction N as [|N IH].
    - cbn -[ck_major_w]. rewrite (ck_major_w_0 c1 c2 c3 x1 m). cring_paths.
    - rewrite !(tech5 _ (S N)), IH. change (cX (S (S N))) with (m * cv (S (S N))).
      cring_paths.
  Qed.

  (** The series of [X] sums to [x_1 σ + m v (σ)]. *)
  Lemma ck_major_X_sum (σ : R) (hσ : Rabs σ < s)
    : infinite_sum (fun k => cX k * pow σ k) (x1 * σ + m * v σ).
  Proof.
    apply Un_cv_unshift_S.
    refine (Un_cv_ext _ _ _ (fun N => (ck_major_X_partial_eq σ N)^) _).
    exact (CV_plus _ _ _ _ (Un_cv_const _)
             (CV_scal m _ _ (Un_cv_shift_S _ _ (hvsum σ hσ)))).
  Qed.

  (** Mertens turns [ck_major_formal] into the identity of sums. *)
  Theorem ck_major_identity (σ : R) (hσ : Rabs σ < s)
    : w σ = c1 * (x1 * σ + m * v σ) + c2 * ((x1 * σ + m * v σ) * w σ)
            + c3 * (w σ * w σ).
  Proof.
    destruct (abel_lemma _ _ _ ck_major_X_bounded hσ) as [SX hSX].
    destruct (abel_lemma _ _ _ ck_major_w_bounded hσ) as [SW hSW].
    pose proof (cauchy_product _ _ _ _ _ hSX (ck_major_X_sum σ hσ) (hwsum σ hσ)) as PXw.
    pose proof (cauchy_product _ _ _ _ _ hSW (hwsum σ hσ) (hwsum σ hσ)) as Pww.
    pose proof (infinite_sum_plus _ _ _ _
                  (infinite_sum_plus _ _ _ _ (infinite_sum_scal c1 _ _ (ck_major_X_sum σ hσ))
                     (infinite_sum_scal c2 _ _ PXw))
                  (infinite_sum_scal c3 _ _ Pww)) as P.
    refine (infinite_sum_unique _ _ _ (hwsum σ hσ) (infinite_sum_ext _ _ _ (fun k => _) P)).
    rewrite !cauchy_coef_pow, (ck_major_formal c1 c2 c3 x1 m k). cring_paths.
  Qed.

  (** [|w (σ)| ≤ ω] and [|X (σ)| ≤ s (x_1 + m ω)]. *)
  Theorem ck_major_sum_abs (σ : R) (hσ : Rabs σ < s)
    : (Rabs (w σ) ≤ ω) * (Rabs (x1 * σ + m * v σ) ≤ s * (x1 + m * ω)).
  Proof.
    pose proof (Rlt_le_incl _ _ hσ) as hσ'. split.
    - destruct (abel_lemma _ _ _ ck_major_w_bounded hσ) as [SW hSW].
      exact (Rle_trans _ _ _ (sum_abs_le _ _ _ (hwsum σ hσ) hSW)
               (ps_abs_sum_le cw hw s ω hB σ hσ' SW hSW)).
    - destruct (abel_lemma _ _ _ ck_major_X_bounded hσ) as [SX hSX].
      exact (Rle_trans _ _ _ (sum_abs_le _ _ _ (ck_major_X_sum σ hσ) hSX)
               (ps_abs_sum_le cX hX s _ ck_major_X_partial σ hσ' SX hSX)).
  Qed.

  (** [v' = w]: the derived series of [v] is the series of [w]. *)
  Theorem ck_major_deriv (σ : R) (hσ : Rabs σ < s) : derivable_pt_lim v σ (w σ).
  Proof.
    refine (ps_derivative cv s ck_major_v_bounded v hvsum w (fun y hy => _) σ hσ).
    refine (infinite_sum_ext _ _ _ (fun k => _) (hwsum y hy)).
    exact (ap (fun z => z * pow y k) (ck_major_v_succ c1 c2 c3 x1 m k)^).
  Qed.

End Sums.
