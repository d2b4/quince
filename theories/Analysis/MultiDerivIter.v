(** The derivative of a coefficient family along a multi-index: [∂^γ a] ([mps_dmulti]),
    taken one unit at a time from the last nonzero index of [γ]
    ([MultiIndexStep.mlast_nz], [mdec]), each unit a termwise derivative [mps_deriv]. If
    [|a_β| r^|β| ≤ M] for every [β], then [|(∂^γ a)_β| ρ_d^|β| ≤ M_d] for every [γ] with
    [|γ| ≤ d] ([mps_dmulti_bound]), where the radii halve, [ρ_0 = r] and
    [ρ_(d+1) = ρ_d / 2] ([mps_rad]), and the bounds grow,
    [M_(d+1) = M_d + M_d / (ρ_d − ρ_d / 2)] ([mps_bd]): each step is
    [MultiPartial.mps_deriv_coef_bound], and the term [M_d] keeps [M_d] increasing in [d].

    Original, written for docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by
    majorants, sub-node (h1c2b): the data [∂'^(α') ψ_(i,k)] of Gantumur, MATH 580 Lecture
    Notes 2 (McGill, 2011), proof of Corollary 20, p. 11, which says only that they are
    obtained by applying the spatial operator; the bounds are not in the notes.

    Contents:
    1. The derivative along a multi-index
    2. Radii and bounds
    3. The bound

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiIndexStep.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
Local Open Scope hierarchy_scope.

(** * 1. The derivative along a multi-index *)

(** [d] steps of [∂^γ a]: [∂_ℓ] of the derivative along [γ − e_ℓ], [ℓ = mlast_nz γ]. *)
Fixpoint mps_dmulti_fuel {n : nat} (d : nat) (γ : Fin n -> nat) (a : (Fin n -> nat) -> R)
  : (Fin n -> nat) -> R
  := match d with
     | 0%nat => a
     | S d' => match mlast_nz γ with
               | inl l => mps_deriv n l (mps_dmulti_fuel d' (mdec l γ) a)
               | inr _ => a
               end
     end.

(** [∂^γ a], with [|γ|] steps. *)
Definition mps_dmulti {n : nat} (γ : Fin n -> nat) (a : (Fin n -> nat) -> R)
  : (Fin n -> nat) -> R
  := mps_dmulti_fuel (mdeg γ) γ a.

(** Along [γ = 0] nothing is taken. *)
Example mps_dmulti_zero (a : (Fin 1 -> nat) -> R)
  : mps_dmulti (fun _ : Fin 1 => 0%nat) a = a
  := idpath.

(** Along [γ = e_1] in one variable, one termwise derivative. *)
Example mps_dmulti_one (a : (Fin 1 -> nat) -> R)
  : mps_dmulti (fun _ : Fin 1 => 1%nat) a = mps_deriv 1 (inr tt) a
  := idpath.

(** * 2. Radii and bounds *)

(** [ρ_0 = r], [ρ_(d+1) = ρ_d / 2]. *)
Fixpoint mps_rad `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (d : nat) : R
  := match d with
     | 0%nat => r
     | S d' => mps_rad r d' / 2
     end.

Example mps_rad_two `{lem : ExcludedMiddle} `{ua : Univalence} (r : R)
  : mps_rad r 2 = r / 2 / 2
  := idpath.

(** [M_0 = M], [M_(d+1) = M_d + M_d / (ρ_d − ρ_d / 2)]. *)
Fixpoint mps_bd `{lem : ExcludedMiddle} `{ua : Univalence} (r M : R) (d : nat) : R
  := match d with
     | 0%nat => M
     | S d' => mps_bd r M d' + mps_bd r M d' / (mps_rad r d' - mps_rad r d' / 2)
     end.

Example mps_bd_one `{lem : ExcludedMiddle} `{ua : Univalence} (r M : R)
  : mps_bd r M 1 = M + M / (r - r / 2)
  := idpath.

Section Radii.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (hr : 0 < r).

  Lemma mps_rad_pos (d : nat) : 0 < mps_rad r d.
  Proof.
    induction d as [| d IH]; [exact hr |].
    exact (Rmult_lt_0_compat _ _ IH (Rinv_pos _ Rlt_0_2)).
  Qed.

  Lemma mps_rad_le {d e : nat} (h : (d <= e)%nat) : mps_rad r e ≤ mps_rad r d.
  Proof.
    induction h as [| e h IH]; [exact (Rle_refl _) |].
    change (mps_rad r e / 2 ≤ mps_rad r d).
    pose proof (Rhalf_lt_self _ (mps_rad_pos e)). linarith.
  Qed.

  Lemma mps_rad_gap (d : nat) : 0 < mps_rad r d - mps_rad r d / 2.
  Proof. pose proof (Rhalf_lt_self _ (mps_rad_pos d)). linarith. Qed.

End Radii.

Section Bounds.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (r M : R) (hr : 0 < r) (hM : 0 < M).

  Local Notation mps_rad_pos := (mps_rad_pos r hr).
  Local Notation mps_rad_le := (mps_rad_le r hr).
  Local Notation mps_rad_gap := (mps_rad_gap r hr).

  Lemma mps_bd_pos (d : nat) : 0 < mps_bd r M d.
  Proof.
    induction d as [| d IH]; [exact hM |].
    pose proof (Rmult_lt_0_compat _ _ IH (Rinv_pos _ (mps_rad_gap d))).
    change (0 < mps_bd r M d + mps_bd r M d / (mps_rad r d - mps_rad r d / 2)). linarith.
  Qed.

  Lemma mps_bd_le {d e : nat} (h : (d <= e)%nat) : mps_bd r M d ≤ mps_bd r M e.
  Proof.
    induction h as [| e h IH]; [exact (Rle_refl _) |].
    pose proof (Rmult_lt_0_compat _ _ (mps_bd_pos e) (Rinv_pos _ (mps_rad_gap e))).
    change (mps_bd r M d ≤ mps_bd r M e + mps_bd r M e / (mps_rad r e - mps_rad r e / 2)).
    linarith.
  Qed.

  (** * 3. The bound *)

  Context {n : nat} (a : (Fin n -> nat) -> R) (ha : forall β, Rabs (a β) * pow r (mdeg β) ≤ M).

  Lemma mps_dmulti_fuel_bound (d : nat) (γ : Fin n -> nat) (β : Fin n -> nat)
    : Rabs (mps_dmulti_fuel d γ a β) * pow (mps_rad r d) (mdeg β) ≤ mps_bd r M d.
  Proof.
    assert (ha' : forall d β, Rabs (a β) * pow (mps_rad r d) (mdeg β) ≤ mps_bd r M d).
    { intros d0 β0.
      refine (Rle_trans _ _ _ _ (Rle_trans _ _ _ (ha β0) (mps_bd_le (leq_zero_l d0)))).
      apply Rmult_le_compat_l; [exact (Rabs_pos _) |].
      exact (pow_incr _ _ _ (Rlt_le_incl _ _ (mps_rad_pos d0))
               (mps_rad_le (leq_zero_l d0))). }
    revert γ β. induction d as [| d IH]; intros γ β; [exact (ha' 0%nat β) |].
    cbn. destruct (mlast_nz γ) as [l | _]; [| exact (ha' (S d) β)].
    pose proof (Rhalf_lt_self _ (mps_rad_pos d)) as h2.
    pose proof (mps_deriv_coef_bound (mps_dmulti_fuel d (mdec l γ) a) (mps_rad r d)
                  (mps_bd r M d) (mps_rad r d / 2)
                  (Rmult_lt_0_compat _ _ (mps_rad_pos d) (Rinv_pos _ Rlt_0_2)) h2
                  (IH (mdec l γ)) l β) as h.
    pose proof (mps_bd_pos d). linarith.
  Qed.

  (** [|(∂^γ a)_β| ρ_Q^|β| ≤ M_Q] when [|γ| ≤ Q]. *)
  Theorem mps_dmulti_bound (Q : nat) (γ : Fin n -> nat) (hγ : (mdeg γ <= Q)%nat)
    (β : Fin n -> nat)
    : Rabs (mps_dmulti γ a β) * pow (mps_rad r Q) (mdeg β) ≤ mps_bd r M Q.
  Proof.
    refine (Rle_trans _ _ _ _
              (Rle_trans _ _ _ (mps_dmulti_fuel_bound (mdeg γ) γ β) (mps_bd_le hγ))).
    apply Rmult_le_compat_l; [exact (Rabs_pos _) |].
    exact (pow_incr _ _ _ (Rlt_le_incl _ _ (mps_rad_pos Q)) (mps_rad_le hγ)).
  Qed.

End Bounds.
