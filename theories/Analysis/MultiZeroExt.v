(** A family in [n] variables placed at [α_(n+1) = 0] in [n + 1] variables ([mps_zext]),
    the inverse of the slice of [MultiSliceScale.mps_sum_slice]: it sums at [x] to what
    the family sums to at [(x_1, …, x_n)] ([mps_sum_zext]), keeps the family's bound
    ([mps_zext_bound]), has derivative [0] along the last variable
    ([mps_deriv_zext_last]), and its derivative along [x_l], [l ≤ n], is the extension of the
    family's ([mps_deriv_zext_inl]). For the Cauchy–Kowalevski theorem with data, whose
    solutions are the formal solution plus the data, sub-node (h1c2c2) in
    docs/hints/28-pde.md.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiIdentity.
From Quince.Analysis Require Import MultiSliceScale.
Local Open Scope hierarchy_scope.

(** [b] at [α_(n+1) = 0], [0] elsewhere. *)
Definition mps_zext {n : nat} (b : (Fin n -> nat) -> R) : (Fin (S n) -> nat) -> R
  := fun β => match β (inr tt) with
              | 0%nat => b (fun j => β (inl j))
              | S _ => 0
              end.

Example mps_zext_at_zero (b : (Fin 1 -> nat) -> R) (β : Fin 1 -> nat)
  : mps_zext b (fin_snoc β 0%nat) = b β
  := idpath.

Example mps_zext_at_one (b : (Fin 1 -> nat) -> R) (β : Fin 1 -> nat)
  : mps_zext b (fin_snoc β 1%nat) = 0
  := idpath.

Lemma mhom_zero_fam `{ua : Univalence} {n : nat} (d : nat) (x : Fin n -> R) : mhom (fun _ => 0) d x = 0.
Proof.
  unfold mhom. rewrite (msum_scal n d 0 (mpow x)). cring_paths.
Qed.

Lemma mps_sum_zext `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (b : (Fin n -> nat) -> R) (x : Fin (S n) -> R) (l : R)
  (h : mps_sum b (fun i => x (inl i)) l)
  : mps_sum (mps_zext b) x l.
Proof.
  refine (infinite_sum_ext _ _ _ (fun d => _) h). symmetry.
  rewrite mhom_snoc.
  assert (H : forall (g : nat -> R) (D : nat), (forall k, g (S k) = 0) -> sum_f_R0 g D = g 0%nat).
  { intros g D hg. induction D as [| D IHD].
    - change (0 + g 0%nat = g 0%nat). cring_paths.
    - change (sum_f_R0 g D + g (S D) = g 0%nat). rewrite IHD, hg. cring_paths. }
  rewrite H.
  - change (pow (x (inr tt)) 0) with 1. rewrite Rmult_1_r. destruct d; reflexivity.
  - intros k. change (mhom (fun _ => 0) (nat_sub d (S k)) (fun i => x (inl i))
                      * pow (x (inr tt)) (S k) = 0).
    rewrite mhom_zero_fam. cring_paths.
Qed.

Lemma mps_zext_bound `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (b : (Fin n -> nat) -> R) (ρ M : R) (hM : 0 ≤ M)
  (hb : forall β, Rabs (b β) * pow ρ (mdeg β) ≤ M) (β : Fin (S n) -> nat)
  : Rabs (mps_zext b β) * pow ρ (mdeg β) ≤ M.
Proof.
  unfold mps_zext. change (mdeg β) with (nat_add (mdeg (fun j => β (inl j))) (β (inr tt))).
  destruct (β (inr tt)) as [| k].
  - rewrite nat_add_zero_r. exact (hb _).
  - rewrite Rabs_R0. assert (e0 : forall z : R, 0 * z = 0) by (intros z; cring_paths).
    rewrite e0. exact hM.
Qed.

Lemma mps_deriv_zext_last `{ua : Univalence} {n : nat} (b : (Fin n -> nat) -> R)
  (α : Fin (S n) -> nat)
  : mps_deriv (S n) (inr tt) (mps_zext b) α = 0.
Proof. change (INR (S (α (inr tt))) * 0 = 0). cring_paths. Qed.

Lemma mps_deriv_zext_inl `{ua : Univalence} {n : nat} (b : (Fin n -> nat) -> R) (l : Fin n)
  (α : Fin (S n) -> nat)
  : mps_deriv (S n) (inl l) (mps_zext b) α = mps_zext (mps_deriv n l b) α.
Proof.
  change (mps_deriv n l (fun β => mps_zext b (fin_snoc β (α (inr tt)))) (fun j => α (inl j))
          = mps_zext (mps_deriv n l b) α).
  unfold mps_zext at 2. destruct (α (inr tt)) as [| k].
  - reflexivity.
  - exact (mps_deriv_zero_fam n l _ (fun _ => idpath) _).
Qed.
