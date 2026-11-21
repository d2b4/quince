(** The comparison of the formal solution of the Cauchy–Kowalevski system with a
    majorant. With the slot map [σ] and the inner tuple [ck_inner σ] of
    [CauchyKowalevskiFormal.v]: if [|u_k| ≤ U_k] below a last entry [K], then
    [|I (u)| ≤ I (U)] there ([ck_inner_le], [ck_inner_majorises]); and a family [U]
    that solves [∂_n U_j = F_j ∘ I (U)] for majorants [F_j ≫ f_j], with [U_j ≥ 0] where
    [α_n = 0], majorises the formal solution [ck_coef σ f] ([ck_majorises]).

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Theorem 18, (44)–(45) and the sentence after (45),
    p. 10. Differences: the field is [R], and families of coefficients stand for the
    derivatives at [0]; the last step of (45) is printed as an equality, which holds
    only when [U] has zero data, while the [U] of (52) does not, so it is proved here
    with [≤], by induction on [α_n], from the monotonicity of substitution; the sentence
    after (45), "if in addition [U_j] restricted to [z_n = 0] majorizes [0] … then [U_j]
    majorizes [u_j]", is [ck_majorises].

    Contents:
    1. Majorants through the inner tuple
    2. Comparison with a majorant

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDelta.
From Quince.PDE Require Import CauchyKowalevskiFormal.
Local Open Scope hierarchy_scope.

Section Majorant.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N -> ck_slot n' m).

  (** * 1. Majorants through the inner tuple *)


  (** A majorant at every index passes through a termwise derivative. *)
  Lemma mps_deriv_abs_le
    (n : nat) (i : Fin n) (a A : (Fin n -> nat) -> R) (h : forall β, Rabs (a β) ≤ A β)
    (α : Fin n -> nat)
    : Rabs (mps_deriv n i a α) ≤ mps_deriv n i A α.
  Proof.
    revert i a A h α; induction n as [|n IH]; intros i a A h α; [destruct i|].
    destruct i as [i' | []].
    - exact (IH i' _ _ (fun β => h _) _).
    - cbn. rewrite Rabs_mult, (Rabs_right (INR _) (Rlt_le_incl _ _ (INR_S_pos _))).
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (INR_S_pos _)) | exact (h _)].
  Qed.

  Lemma mdelta_nonneg {n : nat} : forall (β γ : Fin n -> nat),
    0 ≤ mdelta β γ.
  Proof.
    induction n as [|n IH]; intros β γ; cbn.
    - linarith.
    - destruct (dec _); [apply IH | apply Rle_refl].
  Qed.

  (** If [|u_k| ≤ U_k] below the last entry [K], then [|I (u)| ≤ I (U)] there. *)
  Lemma ck_inner_le
    (u U : Fin m -> (Fin (S n') -> nat) -> R) (K : nat)
    (h : forall k δ, (δ (inr tt) <= K)%nat -> Rabs (u k δ) ≤ U k δ)
    (i : Fin N) (δ : Fin (S n') -> nat) (hδ : (δ (inr tt) <= K)%nat)
    : Rabs (ck_inner σ u i δ) ≤ ck_inner σ U i δ.
  Proof.
    unfold ck_inner. destruct (σ i) as [l | k | l k].
    - rewrite (Rabs_right _ (mdelta_nonneg _ _)). apply Rle_refl.
    - exact (h k δ hδ).
    - cbn. apply mps_deriv_abs_le; intros β. exact (h k _ hδ).
  Qed.

  Corollary ck_inner_majorises
    (u U : Fin m -> (Fin (S n') -> nat) -> R) (h : forall k, mps_majorises (U k) (u k))
    (i : Fin N)
    : mps_majorises (ck_inner σ U i) (ck_inner σ u i).
  Proof.
    intros δ. exact (ck_inner_le u U (δ (inr tt)) (fun k δ' _ => h k δ') i δ (leq_refl _)).
  Qed.

  (** * 2. Comparison with a majorant *)

  (** (45) and the sentence after it: a solution [U] of the system for majorants
      [F_j ≫ f_j], with [U_j ≥ 0] where [α_n = 0], majorises the formal solution. *)
  Theorem ck_majorises
    (f F : Fin m -> (Fin N -> nat) -> R) (hF : forall j, mps_majorises (F j) (f j))
    (U : Fin m -> (Fin (S n') -> nat) -> R)
    (hU0 : forall j α, α (inr tt) = 0%nat -> 0 ≤ U j α)
    (hU : forall j α, mps_deriv (S n') (inr tt) (U j) α
                      = mps_subst N (S n') (F j) (ck_inner σ U) α)
    (j : Fin m)
    : mps_majorises (U j) (ck_coef σ f j).
  Proof.
    assert (H : forall K j α, (α (inr tt) <= K)%nat -> Rabs (ck_coef σ f j α) ≤ U j α).
    { intros K; induction K as [|K IH]; intros j' α' hα.
      - pose proof (path_zero_leq_zero_r _ hα) as e.
        rewrite (ck_coef_slice σ f j' α' e), Rabs_R0. exact (hU0 j' α' e).
      - destruct (dec (α' (inr tt) <= K)%nat) as [hK|hK]; [exact (IH _ _ hK)|].
        pose proof (ck_last_succ _ _ hα hK) as e.
        rewrite <- (fin_snoc_eta α'), e, ck_coef_succ.
        pose proof (hU j' (fin_snoc (fun i => α' (inl i)) K)) as X.
        change (INR (S K) * U j' (fin_snoc (fun i => α' (inl i)) (S K))
                = mps_subst N (S n') (F j') (ck_inner σ U) (fin_snoc (fun i => α' (inl i)) K))
          in X.
        pose proof (mps_subst_le N (S n') (f j') (F j') (hF j') (ck_inner σ (ck_coef σ f))
                      (ck_inner σ U) (fin_snoc (fun i => α' (inl i)) K)
                      (fun i δ hδ => ck_inner_le _ U K IH i δ (hδ (inr tt)))) as Y.
        pose proof (INR_S_pos K) as P.
        assert (eU : U j' (fin_snoc (fun i => α' (inl i)) (S K))
                     = mps_subst N (S n') (F j') (ck_inner σ U) (fin_snoc (fun i => α' (inl i)) K)
                       / INR (S K)).
        { rewrite <- X. cfield_paths. intros p. rewrite p in P. linarith. }
        rewrite eU. revert Y.
        generalize (mps_subst N (S n') (f j') (ck_inner σ (ck_coef σ f))
                      (fin_snoc (fun i => α' (inl i)) K))
                   (mps_subst N (S n') (F j') (ck_inner σ U) (fin_snoc (fun i => α' (inl i)) K)).
        intros x y Y. change (Rabs (x * / INR (S K)) ≤ y * / INR (S K)).
        rewrite Rabs_mult, (Rabs_right (/ INR (S K)) (Rlt_le_incl _ _ (Rinv_pos _ P))).
        apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos, P | exact Y]. }
    intros α. exact (H _ j α (leq_refl _)).
  Qed.
End Majorant.
