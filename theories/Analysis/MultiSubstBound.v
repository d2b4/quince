(** A composite power series in several variables is bounded. Under
    the hypotheses of [MultiSubstSum.mps_subst_sum] at the point
    [y = (s, …, s)], the coefficients of [a ∘ g] satisfy
    [|(a ∘ g)_γ| (θ s)^|γ| ≤ Σ_e (A)_e(ρ)] ([mps_subst_coef_le]), so
    [a ∘ g] is bounded at radius [θ s] ([mps_subst_bounded]). The bound
    is read off the sum of [A ∘ G] at [(θ s, …, θ s)] with
    [MultiMajorant.mps_coef_bound], hence [Funext].

    Original, written in docs/hints/05-analysis.md, Power series (d),
    lemma 8 ([mps_subst_bounded]).

    Contents:
    1. The composite is bounded

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series LimitOrder MultiIndex MultiPowerSeries MultiMajorant
  MultiSubst MultiSumExchange MultiSubstSum.
Local Open Scope hierarchy_scope.

(** * 1. The composite is bounded *)

Section Bounded.

  (** Under G3's hypotheses at [y = (s, …, s)], the coefficients of
      [a ∘ g] satisfy [|(a ∘ g)_γ| (θ s)^|γ| ≤ Σ_e (A)_e(ρ)]: the
      composite [A ∘ G] sums at [(θ s, …, θ s)] to at most that. *)
  Lemma mps_subst_coef_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {N n : nat} (a A : (Fin N -> nat) -> R) (hA : mps_majorises A a)
      (g G : Fin N -> (Fin n -> nat) -> R) (hG : forall i, mps_majorises (G i) (g i))
      (hG0 : forall i δ, (mdeg δ < 1)%nat -> G i δ = 0) (s : R) (hs : 0 ≤ s) (θ : R) (hθ0 : 0 ≤ θ)
      (hθ1 : θ < 1) (ρ : Fin N -> R) (hρ : forall i, mps_sum (G i) (fun _ => s) (ρ i)) (SA : R)
      (hSA : mps_sum A ρ SA) (γ : Fin n -> nat)
    : Rabs (mps_subst N n a g γ) * pow (θ * s) (mdeg γ) ≤ SA.
  Proof.
    pose proof (fun j : Fin n => hs) as hy.
    assert (hAA : mps_majorises A A)
      by (intros β; exact (Rle_of_path _ _ (Rabs_right _ (mps_majorises_nonneg _ _ hA β)))).
    assert (hGG : forall i, mps_majorises (G i) (G i))
      by (intros i δ; exact (Rle_of_path _ _ (Rabs_right _ (mps_majorises_nonneg _ _ (hG i) δ)))).
    assert (θs : 0 ≤ θ * s) by exact (Rmult_le_pos _ _ hθ0 hs).
    assert (hx : forall j : Fin n, Rabs ((fun _ => θ * s) j) ≤ θ * (fun _ => s) j)
      by (intros j; exact (Rle_of_path _ _ (Rabs_right _ θs))).
    pose (U := fun i => pr1 (mps_subst_inner_cv G G hGG _ hy θ hθ0 hθ1 ρ hρ _ hx i)).
    assert (hU : forall i, mps_sum (G i) (fun _ => θ * s) (U i))
      by (intros i; exact (pr2 (mps_subst_inner_cv G G hGG _ hy θ hθ0 hθ1 ρ hρ _ hx i))).
    destruct (mps_subst_outer_cv A A hAA G G hGG hG0 _ hy θ hθ0 hθ1 ρ hρ SA hSA _ hx U hU)
      as [L hL].
    pose proof (mps_subst_sum A A hAA G G hGG hG0 _ hy θ hθ0 hθ1 ρ hρ SA hSA _ hx U hU L hL)
      as hK.
    assert (AG0 : forall β, 0 ≤ mps_subst N n A G β)
      by (intros β; exact (Rle_trans _ _ _ (Rabs_pos _)
                             (mps_subst_le N n A A hAA G G β (fun i δ _ => hGG i δ)))).
    assert (ρ0 : forall i, 0 ≤ ρ i).
    { intros i. refine (infinite_sum_nonneg _ _ (fun d => _) (hρ i)).
      apply msum_nonneg; intros α.
      exact (Rmult_le_pos _ _ (mps_majorises_nonneg _ _ (hG i) α) (mpow_nonneg _ _ hy)). }
    assert (hUρ : forall i, Rabs (U i) ≤ ρ i).
    { intros i. pose proof (mps_subst_inner_le G G hGG hG0 _ hy θ hθ0 hθ1 ρ hρ _ hx i _ (hU i)).
      pose proof (Rmult_le_compat_r _ _ _ (ρ0 i) (Rlt_le_incl _ _ hθ1)). linarith. }
    pose proof (mps_coef_bound _ AG0 (θ * s) θs L hK γ) as B.
    pose proof (mps_majorises_sum_le A A hAA ρ SA hSA U hUρ L hL) as BL.
    pose proof (Rle_abs L) as BL2.
    pose proof (Rmult_le_compat_r _ _ _ (pow_le _ (mdeg γ) θs)
                  (mps_subst_le N n a A hA g G γ (fun i δ _ => hG i δ))) as C.
    linarith.
  Qed.

  (** Lemma 8, second half: [a ∘ g] is bounded at radius [θ s]. *)
  Theorem mps_subst_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {N n : nat} (a A : (Fin N -> nat) -> R) (hA : mps_majorises A a)
      (g G : Fin N -> (Fin n -> nat) -> R) (hG : forall i, mps_majorises (G i) (g i))
      (hG0 : forall i δ, (mdeg δ < 1)%nat -> G i δ = 0) (s : R) (hs : 0 ≤ s) (θ : R) (hθ0 : 0 ≤ θ)
      (hθ1 : θ < 1) (ρ : Fin N -> R) (hρ : forall i, mps_sum (G i) (fun _ => s) (ρ i)) (SA : R)
      (hSA : mps_sum A ρ SA) : mps_bounded (mps_subst N n a g) (θ * s).
  Proof. exact (tr (SA; (mps_subst_coef_le a A hA g G hG hG0 s hs θ hθ0 hθ1 ρ hρ SA hSA))). Qed.

End Bounded.
