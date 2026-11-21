(** The sums of the majorant of one linear form, [mlin v λ], and of its
    termwise partial derivatives: where [Σ_d v_d tᵈ] sums to [V] at
    [t = λ_1 x_1 + ... + λ_n x_n], the family [mlin v λ] sums to [V]
    at [x] ([mlin_sum]), and where the derived series
    [Σ_d (d + 1) v_(d+1) tᵈ] sums to [W] there, [∂_i (mlin v λ)] sums to
    [λ_i W] ([mlin_deriv_sum]). The part of degree [d] of
    [∂_i (mlin v λ)] is [λ_i (d + 1) v_(d+1) tᵈ] ([mhom_deriv_mlin]),
    read off the derivative along the line [y + s e_i]
    ([MultiDeriv.mhom_deriv]), so no identity of multinomial
    coefficients is needed.

    Written here, following Gantumur, MATH 580 Lecture Notes 2 (2011),
    (47)–(48) and (52), p. 10: the function [v (ρ (z_1 + ... + z_(n-1))
    + z_n)] of (52) and its partial derivatives, taken here on the
    families of coefficients for any weights [λ].

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Pow.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ChainRule.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiDeriv.
Local Open Scope hierarchy_scope.

(** * 1. The linear form along a line *)

(** [λ · (y + t e_i) = λ · y + λ_i t]. *)
Lemma sum_fin_mline `{ua : Univalence} (n : nat) (lam y : Fin n -> R) (i : Fin n) (t : R)
  : sum_fin n (fun j => lam j * mline y i t j) = sum_fin n (fun j => lam j * y j) + lam i * t.
Proof.
  revert y i; induction n as [| n IH]; intros y i; [destruct i |].
  change (sum_fin n (fun j => lam (inl j) * mline y i t (inl j)) + lam (inr tt) * mline y i t (inr tt)
          = sum_fin n (fun j => lam (inl j) * y (inl j)) + lam (inr tt) * y (inr tt) + lam i * t).
  destruct i as [i' | []].
  - rewrite (sum_fin_ext n _ (fun j => (fun j => lam (inl j)) j * mline (fun j => y (inl j)) i' t j)).
    + rewrite (IH (fun j => lam (inl j)) (fun j => y (inl j)) i').
      change (mline y (inl i') t (inr tt)) with (y (inr tt) + t * kronecker (S n) (inr tt) (inl i')).
      rewrite kronecker_inr_inl. cring_paths.
    + intros j. unfold mline. rewrite kronecker_inl_inl. reflexivity.
  - rewrite (sum_fin_ext n _ (fun j => lam (inl j) * y (inl j))).
    + change (mline y (inr tt) t (inr tt)) with (y (inr tt) + t * kronecker (S n) (inr tt) (inr tt)).
      rewrite kronecker_refl, Rmult_1_r, Rmult_plus_distr_l, Rplus_assoc. reflexivity.
    + intros j. unfold mline. rewrite kronecker_inl_inr. cring_paths.
Qed.

(** * 2. The degree parts of the derivative *)

(** The part of degree [d] of [∂_i (mlin v λ)] at [y] is
    [λ_i (d + 1) v_(d+1) (λ · y)ᵈ]. *)
Lemma mhom_deriv_mlin `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (i : Fin n) (v : nat -> R) (lam y : Fin n -> R) (d : nat)
  : mhom (mps_deriv n i (mlin v lam)) d y
    = lam i * (INR (S d) * v (S d) * pow (sum_fin n (fun j => lam j * y j)) d).
Proof.
  set (L := sum_fin n (fun j => lam j * y j)).
  refine (uniqueness_limite (fun t => mhom (mlin v lam) (S d) (mline y i t)) 0 _ _
            (mhom_deriv n i (mlin v lam) d y) _).
  refine (derivable_pt_lim_ext (fun t => v (S d) * pow (L + t * lam i) (S d)) _ _ _ _ _).
  - intros t. rewrite mhom_mlin, sum_fin_mline. unfold L.
    rewrite (Rmult_comm (lam i) t). reflexivity.
  - pose proof (derivable_pt_lim_comp (fun t => L + t * lam i) (fun u => v (S d) * pow u (S d)) 0
                  _ _ (derivable_pt_lim_affine_id L (lam i) 0)
                  (derivable_pt_lim_scal (v (S d)) _ _ _ (derivable_pt_lim_pow (L + 0 * lam i) d))) as D.
    assert (e : L + 0 * lam i = L) by cring_paths. rewrite e in D.
    refine (transport (fun l => derivable_pt_lim _ 0 l) _ D). cring_paths.
Qed.

(** * 3. The sums *)

(** Where [Σ_d v_d tᵈ = V] at [t = λ · x], [mlin v λ] sums to [V] at [x]. *)
Theorem mlin_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (v : nat -> R) (lam x : Fin n -> R) (V : R)
  (h : infinite_sum (fun d => v d * pow (sum_fin n (fun j => lam j * x j)) d) V)
  : mps_sum (mlin v lam) x V.
Proof.
  refine (infinite_sum_ext _ _ _ _ h). intros d. exact (mhom_mlin v lam x d)^.
Qed.

(** Where the derived series [Σ_d (d + 1) v_(d+1) tᵈ] sums to [W] at
    [t = λ · x], [∂_i (mlin v λ)] sums to [λ_i W] at [x]. *)
Theorem mlin_deriv_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (i : Fin n) (v : nat -> R) (lam x : Fin n -> R) (W : R)
  (h : infinite_sum (fun d => ps_deriv v d * pow (sum_fin n (fun j => lam j * x j)) d) W)
  : mps_sum (mps_deriv n i (mlin v lam)) x (lam i * W).
Proof.
  refine (infinite_sum_ext _ _ _ _ (infinite_sum_scal (lam i) _ _ h)). intros d.
  rewrite mhom_deriv_mlin. reflexivity.
Qed.

(** Non-negative [v] and weights give a non-negative family. *)
Lemma mlin_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (v : nat -> R) (lam : Fin n -> R) (hv : forall k, 0 ≤ v k)
  (hlam : forall i, 0 ≤ lam i) (α : Fin n -> nat)
  : 0 ≤ mlin v lam α.
Proof.
  unfold mlin. apply Rmult_le_pos; [apply Rmult_le_pos; [apply hv | apply INR_nonneg] |].
  exact (mpow_nonneg lam α hlam).
Qed.
