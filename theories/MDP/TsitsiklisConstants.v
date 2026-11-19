(** The constants of Tsitsiklis's theorem 1 (Machine Learning 16,
    1994, p. 191: (11) and the constant [K]). For [0 ≤ β < 1] and
    [D ≥ 0], the constants [γ = (1 + β)/2], [ε = (1 - β)/2] and
    [G₀ = (D + 1)/ε + 1] give [β y + D ≤ γ max (y, G₀)] for [y ≥ 0] and
    [γ (1 + ε) ≤ 1]; so for the running maximum [M] and the scale [G] of
    [MDP/TsitsiklisScale], a drift below [β y + D] at a norm [y ≤ Mₜ] is
    below [Gₜ]. With [G₀ ≥ 1] and [m ≥ 0],
    [(A + B Mₜ²)/Gₜ² ≤ A + B (1 + ε)²], the bound on the conditional
    second moment of the noise divided by the scale. Example: [G₀] at
    [β], [D].

    Re-proved from FormalML QLearn/Tsitsiklis (the constants [γ], [G0]
    and [ε] and the bound on [(A + B M²)/G²] inside [Tsitsiklis1]; lines
    3239-3330 and 3700-3740 read; the module names no author; IBM's
    FormalML project).
    Changes: [ε = (1 - β)/2] with [γ (1 + ε) ≤ 1] rather than
    [ε = 1/γ - 1] with equality; [G₀ = (D + 1)/ε + 1], at least [1];
    the bound [A + B (1 + ε)²] rather than [A/G₀² + B (1 + ε)²].

    Contents:
    1. The constants
    2. The bound on the second moment

    Layer: MDP.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import TsitsiklisScale.

Local Open Scope hierarchy_scope.

(** * 1. The constants *)

Definition ts_gamma `{lem : ExcludedMiddle} `{ua : Univalence} (beta : R) : R := (1 + beta) / 2.
Definition ts_eps `{lem : ExcludedMiddle} `{ua : Univalence} (beta : R) : R := (1 - beta) / 2.
Definition ts_G0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (beta D : R) : R := (D + 1) / ts_eps beta + 1.

Example ts_G0_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (beta D : R) : ts_G0 beta D = (D + 1) / ((1 - beta) / 2) + 1 := idpath.

Section Constants.

  Lemma ts_eps_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D) : 0 < ts_eps beta.
  Proof. unfold ts_eps. linarith. Qed.

  Lemma ts_G0_ge_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D) : 1 ≤ ts_G0 beta D.
  Proof.
    unfold ts_G0. pose proof (Rinv_pos _ (ts_eps_pos beta D hb0 hb1 hD)).
    assert (0 ≤ (D + 1) / ts_eps beta) by (apply Rmult_le_pos; linarith). linarith.
  Qed.

  Lemma ts_eps_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D) : 0 ≤ ts_eps beta.
  Proof. exact (Rlt_le_incl _ _ (ts_eps_pos beta D hb0 hb1 hD)). Qed.

  Lemma ts_G0_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D) : 0 ≤ ts_G0 beta D.
  Proof. pose proof (ts_G0_ge_one beta D hb0 hb1 hD). linarith. Qed.

  Lemma ts_eps_G0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D)
      : ts_eps beta * ts_G0 beta D = D + 1 + ts_eps beta.
  Proof.
    unfold ts_G0. pose proof (Rinv_l _ (Rlt_neq _ (ts_eps_pos beta D hb0 hb1 hD))) as e.
    assert (e2 : ts_eps beta * ((D + 1) / ts_eps beta + 1)
                 = (D + 1) * (ts_eps beta / ts_eps beta) + ts_eps beta) by cring_paths.
    rewrite e2, e. cring_paths.
  Qed.

  Lemma ts_gamma_eps `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D)
      : ts_gamma beta * (1 + ts_eps beta) ≤ 1.
  Proof.
    assert (eg : ts_gamma beta = 1 - ts_eps beta)
      by (unfold ts_gamma, ts_eps; apply Rle_antisym; linarith).
    rewrite eg.
    assert (e : (1 - ts_eps beta) * (1 + ts_eps beta) = 1 - ts_eps beta * ts_eps beta) by cring_paths.
    rewrite e. pose proof (Rle_0_sqr (ts_eps beta)). linarith.
  Qed.

  (** [β y + D ≤ γ max (y, G₀)] for [y ≥ 0]. *)
  Lemma ts_drift `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D)
      (y : R) (hy : 0 ≤ y) : beta * y + D ≤ ts_gamma beta * Rmax y (ts_G0 beta D).
  Proof.
    assert (eg : ts_gamma beta = beta + ts_eps beta)
      by (unfold ts_gamma, ts_eps; apply Rle_antisym; linarith).
    rewrite eg. pose proof (ts_eps_G0 beta D hb0 hb1 hD) as e0. pose proof (ts_eps_pos beta D hb0 hb1 hD).
    destruct (Rle_lt_dec y (ts_G0 beta D)) as [l | l].
    - rewrite (Rmax_right _ _ l).
      pose proof (Rmult_le_compat_l beta _ _ hb0 l).
      assert (e : (beta + ts_eps beta) * ts_G0 beta D = beta * ts_G0 beta D + ts_eps beta * ts_G0 beta D)
        by cring_paths.
      rewrite e, e0. linarith.
    - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ l)).
      pose proof (Rmult_le_compat_l (ts_eps beta) _ _ (Rlt_le_incl _ _ (ts_eps_pos beta D hb0 hb1 hD)) (Rlt_le_incl _ _ l)).
      assert (e : (beta + ts_eps beta) * y = beta * y + ts_eps beta * y) by cring_paths.
      rewrite e0 in X0. rewrite e. linarith.
  Qed.

  (** A drift below [β y + D] at a norm [y ≤ Mₜ] is below [Gₜ]. *)
  Theorem drift_below_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta D : R) (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D)
      (m : nat -> R) (t : nat) (y : R) (hy0 : 0 ≤ y)
    (hy : y ≤ runmax m t)
    : beta * y + D ≤ scale m (ts_G0 beta D) (ts_eps beta) t.
  Proof.
    pose proof (ts_eps_pos beta D hb0 hb1 hD). pose proof (ts_G0_ge_one beta D hb0 hb1 hD).
    pose proof (scale_ge m _ _ (ltac:(linarith) : 0 ≤ ts_G0 beta D) (Rlt_le_incl _ _ (ts_eps_pos beta D hb0 hb1 hD)) t)
      as hS.
    pose proof (runmax_le_scale m _ _ (ltac:(linarith) : 0 ≤ ts_G0 beta D) (Rlt_le_incl _ _ (ts_eps_pos beta D hb0 hb1 hD)) t)
      as hM.
    set (S := scale m (ts_G0 beta D) (ts_eps beta) t) in *. clearbody S.
    assert (hS1 : S ≤ (1 + ts_eps beta) * S).
    { assert (e : (1 + ts_eps beta) * S = S + ts_eps beta * S) by cring_paths. rewrite e.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (ts_eps_pos beta D hb0 hb1 hD)) (ltac:(linarith) : 0 ≤ S)). linarith. }
    assert (hmax : Rmax y (ts_G0 beta D) ≤ (1 + ts_eps beta) * S)
      by (apply Rmax_lub; linarith).
    assert (hg : 0 ≤ ts_gamma beta) by (unfold ts_gamma; linarith).
    pose proof (Rmult_le_compat_l _ _ _ hg hmax) as h1.
    pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ S) (ts_gamma_eps beta D hb0 hb1 hD)) as h2.
    assert (e : ts_gamma beta * ((1 + ts_eps beta) * S) = ts_gamma beta * (1 + ts_eps beta) * S)
      by cring_paths.
    assert (e1 : 1 * S = S) by cring_paths. rewrite e1 in h2. rewrite e in h1.
    pose proof (ts_drift beta D hb0 hb1 hD y hy0). linarith.
  Qed.
End Constants.

(** * 2. The bound on the second moment *)

(** With [G₀ ≥ 1], [(A + B Mₜ²)/Gₜ² ≤ A + B (1 + ε)²]: the bound on the conditional second
    moment of the noise divided by the scale. *)
Lemma moment_below_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat -> R) (G0 eps : R) (hG0 : 1 ≤ G0) (heps : 0 ≤ eps)
  (hm : forall t, 0 ≤ m t) (A B : R) (hA : 0 ≤ A) (hB : 0 ≤ B) (t : nat)
  : (A + B * (runmax m t * runmax m t)) * (/ scale m G0 eps t * / scale m G0 eps t)
    ≤ A + B * ((1 + eps) * (1 + eps)).
Proof.
  pose proof (scale_ge m G0 eps (ltac:(linarith) : 0 ≤ G0) heps t) as hS.
  pose proof (runmax_le_scale m G0 eps (ltac:(linarith) : 0 ≤ G0) heps t) as hM.
  pose proof (Rle_trans _ _ _ (hm t) (runmax_ge m t)) as hM0.
  set (S := scale m G0 eps t) in *. set (M := runmax m t) in *. clearbody S M.
  assert (pS : 0 < S) by linarith.
  pose proof (Rinv_pos _ pS) as pu. pose proof (Rinv_l _ (Rlt_neq _ pS)) as Su.
  set (u := / S) in *. clearbody u. change (S * u = 1) in Su.
  assert (u1 : u ≤ 1).
  { pose proof (Rmult_le_compat_r u _ _ (Rlt_le_incl _ _ pu) (Rle_trans _ _ _ hG0 hS)) as h.
    rewrite Su in h. assert (e : 1 * u = u) by cring_paths. rewrite e in h. exact h. }
  assert (Mu : M * u ≤ 1 + eps).
  { pose proof (Rmult_le_compat_r u _ _ (Rlt_le_incl _ _ pu) hM) as h.
    assert (e : (1 + eps) * S * u = (1 + eps) * (S * u)) by cring_paths. rewrite e, Su in h.
    assert (e1 : (1 + eps) * 1 = 1 + eps) by cring_paths. rewrite e1 in h. exact h. }
  assert (Mu0 : 0 ≤ M * u) by (apply Rmult_le_pos; linarith).
  pose proof (mult_le_both _ _ _ _ Mu0 Mu0 Mu Mu) as hMu.
  pose proof (mult_le_both _ _ _ _ (Rlt_le_incl _ _ pu) (Rlt_le_incl _ _ pu) u1 u1) as huu.
  pose proof (Rmult_le_compat_l _ _ _ hA huu) as h1.
  pose proof (Rmult_le_compat_l _ _ _ hB hMu) as h2.
  assert (e : (A + B * (M * M)) * (u * u) = A * (u * u) + B * (M * u * (M * u))) by cring_paths.
  assert (e1 : A * (1 * 1) = A) by cring_paths. rewrite e1 in h1. rewrite e. linarith.
Qed.
