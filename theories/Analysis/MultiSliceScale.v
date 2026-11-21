(** Facts on power series in several variables, for uniqueness in the
    Cauchy–Kowalevski theorem: at a point with last coordinate [0] a family sums to what
    its slice [α_n = 0] sums to ([mps_sum_slice]); a non-negative family without constant
    term, summed at [λ z] with [0 ≤ λ ≤ 1], gives at most [λ] times its sum at [z]
    ([mps_sum_scale_le]); and the derivative family of the zero family is zero
    ([mps_deriv_zero_fam]). Also: [mdelta β γ] is [0], or [1] with [β = γ]
    ([mdelta_cases]).

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDelta.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiIdentity.
Local Open Scope hierarchy_scope.

(** The derivative family of the zero family is zero. *)
Lemma mps_deriv_zero_fam `{ua : Univalence} (n : nat) (i : Fin n)
  (b : (Fin n -> nat) -> R) (hb : forall β, b β = 0) (α : Fin n -> nat)
  : mps_deriv n i b α = 0.
Proof.
  revert i b hb α. induction n as [| n IH]; intros i b hb α.
  - destruct i.
  - destruct i as [i' | []].
    + exact (IH i' _ (fun β => hb _) _).
    + change (INR (S (α (inr tt))) * b (fin_snoc (fun j => α (inl j)) (S (α (inr tt)))) = 0).
      rewrite hb. cring_paths.
Qed.

(** At a point with last coordinate [0], a family sums to what its slice [α_n = 0] sums
    to at the first coordinates. *)
Lemma mps_sum_slice `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (a : (Fin (S n) -> nat) -> R) (x : Fin (S n) -> R) (hx : x (inr tt) = 0) (l : R)
  (h : mps_sum a x l)
  : mps_sum (fun β => a (fin_snoc β 0%nat)) (fun i => x (inl i)) l.
Proof.
  refine (infinite_sum_ext _ _ _ (fun d => _) h).
  rewrite mhom_snoc, hx.
  assert (H : forall (g : nat -> R) (D : nat), (forall k, g (S k) = 0) -> sum_f_R0 g D = g 0%nat).
  { intros g D hg. induction D as [| D IHD].
    - change (0 + g 0%nat = g 0%nat). cring_paths.
    - change (sum_f_R0 g D + g (S D) = g 0%nat). rewrite IHD, hg. cring_paths. }
  rewrite H.
  - change (pow 0 0) with 1. rewrite Rmult_1_r. destruct d; reflexivity.
  - intros k. change (pow 0 (S k)) with (0 * pow 0 k). cring_paths.
Qed.

(** A non-negative family without constant term, summed at [λ z] with [0 ≤ λ ≤ 1],
    gives at most [λ] times its sum at [z]. *)
Lemma mps_sum_scale_le `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (A : (Fin n -> nat) -> R) (hA : forall δ, 0 ≤ A δ)
  (hA0 : forall δ, mdeg δ = 0%nat -> A δ = 0)
  (z : Fin n -> R) (hz : forall i, 0 ≤ z i) (l : R) (hS : mps_sum A z l)
  (lam : R) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
  : {l' : R & prod (prod (mps_sum A (fun i => lam * z i) l') (0 ≤ l')) (l' ≤ lam * l)}.
Proof.
  assert (hnn : forall d, 0 ≤ mhom A d z).
  { intros d. apply msum_nonneg. intros α. exact (Rmult_le_pos _ _ (hA α) (mpow_nonneg z α hz)). }
  assert (h0 : mhom A 0 z = 0).
  { unfold mhom. rewrite <- (msum_zero n 0). apply msum_ext. intros α hα.
    rewrite (hA0 α hα). cring_paths. }
  assert (hle : forall d, prod (0 ≤ mhom A d (fun i => lam * z i))
                          (mhom A d (fun i => lam * z i) ≤ lam * mhom A d z)).
  { intros d. rewrite mhom_scal_x. split.
    - exact (Rmult_le_pos _ _ (pow_le _ _ hl0) (hnn d)).
    - destruct d as [| d].
      + rewrite h0. change (1 * 0 ≤ lam * 0). assert (e : 1 * 0 = lam * 0) by cring_paths.
        rewrite e. apply Rle_refl.
      + refine (Rmult_le_compat_r _ _ _ (hnn _) _).
        pose proof (pow_le_pow_le_one lam 1 (S d) hl0 hl1
                      (Nat.Core.leq_succ (Nat.Core.leq_zero_l d))) as q.
        change (pow lam 1) with (lam * 1) in q. rewrite Rmult_1_r in q. exact q. }
  pose proof (infinite_sum_scal lam _ l hS) as hg.
  destruct (sum_cv_compare _ _ (fun d => transport (fun t => t ≤ _)
              (Rabs_right _ (fst (hle d)))^ (snd (hle d))) _ hg) as [l' hl'].
  exists l'. refine ((hl', infinite_sum_nonneg _ _ (fun d => fst (hle d)) hl'), _).
  exact (infinite_sum_le _ _ _ _ (fun d => snd (hle d)) hl' hg).
Qed.

(** [mdelta β γ] is [0], or [1] with [β = γ]. *)
Lemma mdelta_cases `{ua : Univalence} (k : nat) (β γ : Fin k -> nat)
  : ((mdelta β γ = 0) + ((mdelta β γ = 1) * (forall i, β i = γ i)))%type.
Proof.
  revert β γ. induction k as [| k IH]; intros β γ.
  - right. split; [reflexivity | intros []].
  - rewrite mdelta_succ. destruct (dec (β (inr tt) = γ (inr tt))) as [p | p].
    + destruct (IH (fun i => β (inl i)) (fun i => γ (inl i))) as [h | [h h']].
      * left. exact h.
      * right. split; [exact h|]. intros [i | []]; [exact (h' i) | exact p].
    + left. reflexivity.
Qed.
