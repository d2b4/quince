(** The a priori bound for the scalar majorant equation of [MajorantScalar.v]: if
    [c_1, c_2, c_3, x_1, m, ω, s ≥ 0], [2 c_3 ω ≤ 1] and
    [2 (c_1 + c_2 ω) (x_1 + m ω) s ≤ ω], then [Σ_(k ≤ N) w_k s^k ≤ ω] for every [N]
    ([ck_major_bound]), so [w_k s^k ≤ ω] and [v_k s^k ≤ s ω] ([ck_major_bounded]). The
    step: with [ξ = s (x_1 + m ω)], the partial sums of [X] are at most [ξ]
    ([ck_major_Xof_partial]), and a truncated Cauchy product of non-negative sequences
    is at most the product of the truncations, so the next partial sum of [w] is at
    most [c_1 ξ + c_2 ξ ω + c_3 ω² ≤ ω]. [ck_major_coef] gives the sequence [v] for the
    constants of the Cauchy–Kowalevski majorant.

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Theorem 18, (46)–(51), p. 10, by the route of
    docs/hints/28-pde.md, step 7. Differences: the source gets convergence by solving
    (49) for [∂_σ v] as a power series (50)–(51) and appealing to Cauchy's theorem; this
    bound replaces both.

    Contents:
    1. The a priori bound
    2. The constants of the majorant

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import CauchyProduct.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import MajorantBound.
From Quince.Analysis Require Import MajorantScalar.
Local Open Scope hierarchy_scope.

Section Bound.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (c1 c2 c3 x1 m : R)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (hx : 0 ≤ x1) (hm : 0 ≤ m).

  Local Notation cw := (ck_major_w c1 c2 c3 x1 m).
  Local Notation cv := (ck_major_v c1 c2 c3 x1 m).
  Local Notation cX := (ck_major_Xof x1 m).
  Local Notation ctr := (ck_major_trunc c1 c2 c3 x1 m).
  Local Notation hw := (ck_major_w_nonneg c1 c2 c3 x1 m h1 h2 h3 hx hm).

  (** * 1. The a priori bound *)

  Lemma div_INR_S_le (x : R) (h : 0 ≤ x) (k : nat) : x / INR (S k) ≤ x.
  Proof.
    pose proof (INR_S_pos k) as P.
    assert (e : x / INR (S k) * INR (S k) = x).
    { cfield_paths. intros p. rewrite p in P. linarith. }
    pose proof (Rmult_le_pos _ _ h (Rlt_le_incl _ _ (Rinv_pos _ P))) as hy.
    change (0 ≤ x / INR (S k)) in hy.
    revert e hy. generalize (x / INR (S k)). intros y e hy.
    change (y * (1 + INR k) = x) in e.
    pose proof (Rmult_le_pos _ _ hy (INR_nonneg k)). linarith.
  Qed.

  Lemma ck_major_Xof_partial (W : nat -> R) (hW : forall k, 0 ≤ W k) (s : R) (hs : 0 ≤ s)
    (N : nat)
    : ps_partial (cX W) (S N) s ≤ s * (x1 + m * ps_partial W N s).
  Proof.
    induction N as [|N IH].
    - unfold ps_partial. rewrite tech5. cbn.
      pose proof (Rmult_le_pos _ _ hs (Rmult_le_pos _ _ hm (hW 0%nat))). linarith.
    - unfold ps_partial in *. rewrite (tech5 _ (S N)), (tech5 (fun k => W k * pow s k) N).
      change (sum_f_R0 (fun k => cX W k * pow s k) (S N)
              + m * (W (S N) / INR (S (S N))) * (s * pow s (S N))
              ≤ s * (x1 + m * (sum_f_R0 (fun k => W k * pow s k) N + W (S N) * pow s (S N)))).
      pose proof (pow_le s (S N) hs) as P0.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hm (Rmult_le_pos _ _ hs P0))
                    (div_INR_S_le (W (S N)) (hW _) (S N))) as T.
      linarith.
  Qed.

  Lemma ck_major_trunc_nonneg (N k : nat) : 0 ≤ ctr N k.
  Proof.
    unfold ck_major_trunc. destruct (dec _); [apply hw | apply Rle_refl].
  Qed.

  Lemma ck_major_trunc_partial (N : nat) (s : R)
    : (ps_partial (ctr N) N s = ps_partial cw N s)
      * (ps_partial (ctr N) (S N) s = ps_partial cw N s).
  Proof.
    assert (e : ps_partial (ctr N) N s = ps_partial cw N s).
    { apply sum_eq; intros i hi. rewrite (ck_major_trunc_low c1 c2 c3 x1 m N i hi). reflexivity. }
    refine (e, _). unfold ps_partial at 1. rewrite tech5. unfold ps_partial in e. rewrite e.
    unfold ck_major_trunc at 1.
    destruct (dec (S N <= N)%nat) as [q|_]; [exact (Empty_rec (lt_irrefl N q))|].
    unfold ps_partial. cring_paths.
  Qed.

  (** Step 7 of the route: [Σ_(k ≤ N) w_k s^k ≤ ω] for every [N]. *)
  Theorem ck_major_bound (ω s : R) (hω : 0 ≤ ω) (hs : 0 ≤ s) (hc3 : 2 * (c3 * ω) ≤ 1)
    (hξ : 2 * ((c1 + c2 * ω) * (x1 + m * ω) * s) ≤ ω) (N : nat)
    : ps_partial cw N s ≤ ω.
  Proof.
    induction N as [|N IH].
    - unfold ps_partial. cbn. linarith.
    - pose (W := ctr N).
      assert (e1 : ps_partial cw (S N) s
                   = c1 * ps_partial (cX W) (S N) s
                     + c2 * ps_partial (cauchy_coef (cX W) W) (S N) s
                     + c3 * ps_partial (cauchy_coef W W) (S N) s).
      { unfold ps_partial. rewrite <- !sum_f_R0_scal, <- !plus_sum. apply sum_eq; intros k hk.
        rewrite (ck_major_w_trunc c1 c2 c3 x1 m N k hk). unfold ck_major_rhs, W. cring_paths. }
      pose proof (ck_major_trunc_nonneg N) as hW.
      destruct (ck_major_trunc_partial N s) as [eN eSN].
      pose proof (ck_major_Xof_partial W hW s hs N) as hA.
      unfold W in *. rewrite eN in hA. rewrite e1.
      pose proof ((ck_major_Xof_nonneg x1 m hx hm) _ hW) as hX.
      pose proof (cauchy_coef_trunc_le _ _ hX hW s hs (S N)) as P2. rewrite eSN in P2.
      pose proof (cauchy_coef_trunc_le _ _ hW hW s hs (S N)) as P3. rewrite eSN in P3.
      pose proof (ps_partial_nonneg _ hX s hs (S N)) as hA0.
      pose proof (ps_partial_nonneg _ hw s hs N) as hB0.
      revert hA0 hB0 IH hA P2 P3.
      generalize (ps_partial (cX (ctr N)) (S N) s) as A.
      generalize (ps_partial cw N s) as B.
      generalize (ps_partial (cauchy_coef (cX (ctr N)) (ctr N))
                    (S N) s) as Q2.
      generalize (ps_partial (cauchy_coef (ctr N) (ctr N)) (S N) s) as Q3.
      intros Q3 Q2 B A hA0 hB IH hA P2 P3.
      (* [c_1 A + c_2 A B + c_3 B² ≤ (c_1 + c_2 ω) s (x_1 + m ω) + c_3 ω² ≤ ω] *)
      pose proof (Rmult_le_compat_l _ _ _ h2 P2) as F1.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ h2 hA0) IH) as F2.
      pose proof (Rmult_le_compat_l _ _ _ h3 P3) as F3.
      pose proof (Rmult_le_compat_l _ _ _ hB IH) as F4a.
      pose proof (Rmult_le_compat_r _ _ _ hω IH) as F4b.
      pose proof (Rmult_le_compat_l _ _ _ h3 (Rle_trans _ _ _ F4a F4b)) as F5.
      assert (hc : 0 ≤ c1 + c2 * ω) by (pose proof (Rmult_le_pos _ _ h2 hω); linarith).
      pose proof (Rmult_le_compat_l _ _ _ hc hA) as F6.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hc (Rmult_le_pos _ _ hs hm)) IH) as F7.
      pose proof (Rmult_le_compat_r _ _ _ hω hc3) as F9.
      linarith.
  Qed.

  (** Each term: [w_k s^k ≤ ω] and [v_k s^k ≤ s ω]. *)
  Corollary ck_major_bounded (ω s : R) (hω : 0 ≤ ω) (hs : 0 ≤ s) (hc3 : 2 * (c3 * ω) ≤ 1)
    (hξ : 2 * ((c1 + c2 * ω) * (x1 + m * ω) * s) ≤ ω) (k : nat)
    : (cw k * pow s k ≤ ω) * (cv k * pow s k ≤ s * ω).
  Proof.
    pose proof (ck_major_bound ω s hω hs hc3 hξ) as B.
    assert (T : forall j, cw j * pow s j ≤ ω).
    { intros [|j].
      - change (0 * 1 ≤ ω). linarith.
      - refine (Rle_trans _ _ _ _ (B (S j))). unfold ps_partial. rewrite tech5.
        pose proof (ps_partial_nonneg _ hw s hs j).
        unfold ps_partial in *. linarith. }
    refine (T k, _). destruct k as [|j].
    - change (0 * 1 ≤ s * ω). pose proof (Rmult_le_pos _ _ hs hω). linarith.
    - change (cw j / INR (S j) * (s * pow s j) ≤ s * ω).
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hs (pow_le s j hs))
                    (div_INR_S_le _ (hw j) j)) as F.
      pose proof (Rmult_le_compat_l _ _ _ hs (T j)) as G.
      linarith.
  Qed.
End Bound.

(** * 2. The constants of the majorant *)

(** The constants of the Cauchy–Kowalevski majorant, with [n'] spatial variables besides
    [z_n] and [m] unknowns: [a' = n' m ρ], [d = r − a' M], [x_1 = 1 / ρ], [c_1 = M / d],
    [c_2 = 1 / d], [c_3 = a' / d]. [ck_major_coef M r ρ m n'] is the sequence [v]. *)
Definition ck_major_coef `{lem : ExcludedMiddle} `{ua : Univalence} (M r ρ : R) (m n' : nat)
  : nat -> R
  := let a' := INR n' * INR m * ρ in
     let d := r - a' * M in
     ck_major_v (M / d) (1 / d) (a' / d) (1 / ρ) (INR m).

(** One unknown and no spatial variable besides [z_n], [ρ = 1]: [w_1 = M / r], so
    [v_2 = M / (2 r)]. *)
Example ck_major_coef_two `{lem : ExcludedMiddle} `{ua : Univalence} (M r : R) (hr : r <> 0)
  : INR 2 * ck_major_coef M r 1 1 0 2 = M / r.
Proof.
  unfold ck_major_coef, ck_major_v, ck_major_vof, ck_major_w. cbn.
  unfold ck_major_rhs, ck_major_Xof, ck_major_vof, cauchy_coef. cbn.
  rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l, ?Rplus_0_r, ?Rmult_1_l, ?Rmult_1_r.
  cfield_paths.
  refine ((fun p => hr _), ((fun p => _), hr)).
  - rewrite <- p. cring_paths.
  - pose proof (INR_S_pos 1) as X. unfold INR in X. linarith.
Qed.
