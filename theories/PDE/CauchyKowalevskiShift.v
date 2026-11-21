(** The shift that reduces the Cauchy–Kowalevski theorem to [f_j (0) = 0] (docs/hints/28-pde.md,
    The Cauchy–Kowalevski theorem by majorants, step 11). For right sides [f_j] in [N]
    variables, a slot map [σ] and a slot [zn] (the one [σ] sends to [z_n]), let
    [c_k = (f_k)_0] and let [T] be the tuple of linear families that is the coordinate [y_t]
    at every slot except [y_t + c_k y_zn] at a slot [u_k] ([ck_shift]), with its majorant
    and sums. Then [f̃_j = f_j ∘ T − c_j] ([ck_shift_f]) has no constant term
    ([ck_shift_f0]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Theorem 18, p. 9, the first sentence of the proof: "we can
    assume that [f_j (0) = 0] for all [j], by replacing [u (z)] by [u (z) − z_n ∂_n u (0)]".
    Differences: the replacement is made on the right sides, as the substitution of [T] into
    the coefficient families.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiSubstConst.
From Quince.Analysis Require Import MultiSliceScale.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiMajorant.
Local Open Scope hierarchy_scope.

(** * 1. Coordinate families *)

(** [x_l] has no constant term. *)
Lemma mvar_low `{ua : Univalence} {n : nat} (l : Fin n) (δ : Fin n -> nat)
  (hδ : Nat.Core.lt (mdeg δ) 1)
  : mvar l δ = 0.
Proof.
  unfold mvar. destruct (mdelta_cases _ (munit n l) δ) as [h | [h h']]; [exact h|].
  pose proof (mdeg_munit n l) as q. rewrite (ap mdeg (path_forall _ _ h')) in q.
  rewrite q in hδ. destruct (Nat.Core.not_lt_zero_r _ (Nat.Core.leq_pred' hδ)).
Qed.

Lemma mvar_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (l : Fin n)
  (δ : Fin n -> nat)
  : 0 ≤ mvar l δ.
Proof. exact (mdelta_nonneg _ _). Qed.

(** * 2. The shift and the shifted right sides *)

Section Shift.
  Context {n' m N : nat} (σ : Fin N -> ck_slot n' m) (zn : Fin N)
    (f : Fin m -> (Fin N -> nat) -> R).

  (** [c_k = (f_k)_0] at a slot [u_k], [0] elsewhere. *)
  Definition ck_shift_c (t : Fin N) : R
    := match σ t with ck_u k => f k (fun _ => 0%nat) | _ => 0 end.

  (** The slot [t] of [T]: [y_t + c_t y_zn]. *)
  Definition ck_shift (t : Fin N) : (Fin N -> nat) -> R
    := fun δ => mvar t δ + ck_shift_c t * mvar zn δ.

  (** Its majorant [y_t + |c_t| y_zn]. *)
  Definition ck_shift_major `{lem : ExcludedMiddle} `{ua : Univalence} (t : Fin N)
    : (Fin N -> nat) -> R
    := fun δ => mvar t δ + Rabs (ck_shift_c t) * mvar zn δ.

  (** [f̃_j = f_j ∘ T + (− c_j) · 1]. *)
  Definition ck_shift_f `{ua : Univalence} (j : Fin m) : (Fin N -> nat) -> R
    := fun β => mps_subst N N (f j) ck_shift β + - f j (fun _ => 0%nat) * mone β.

  Lemma ck_shift_low `{ua : Univalence} (t : Fin N) (δ : Fin N -> nat)
    (hδ : Nat.Core.lt (mdeg δ) 1)
    : ck_shift t δ = 0.
  Proof. unfold ck_shift. rewrite (mvar_low t δ hδ), (mvar_low zn δ hδ). cring_paths. Qed.

  Lemma ck_shift_major_low `{lem : ExcludedMiddle} `{ua : Univalence} (t : Fin N)
    (δ : Fin N -> nat) (hδ : Nat.Core.lt (mdeg δ) 1)
    : ck_shift_major t δ = 0.
  Proof.
    unfold ck_shift_major. rewrite (mvar_low t δ hδ), (mvar_low zn δ hδ). cring_paths.
  Qed.

  Lemma ck_shift_majorises `{lem : ExcludedMiddle} `{ua : Univalence} (t : Fin N)
    : mps_majorises (ck_shift_major t) (ck_shift t).
  Proof.
    intros δ. unfold ck_shift, ck_shift_major.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_mult.
    rewrite (Rabs_right _ (mvar_nonneg t δ)), (Rabs_right _ (mvar_nonneg zn δ)).
    apply Rle_refl.
  Qed.

  Lemma ck_shift_sum `{lem : ExcludedMiddle} `{ua : Univalence} (t : Fin N) (y : Fin N -> R)
    : mps_sum (ck_shift t) y (y t + ck_shift_c t * y zn).
  Proof.
    exact (mps_sum_plus _ _ y _ _ (mps_sum_mvar t y) (mps_sum_scal _ _ y _ (mps_sum_mvar zn y))).
  Qed.

  Lemma ck_shift_major_sum `{lem : ExcludedMiddle} `{ua : Univalence} (t : Fin N)
    (y : Fin N -> R)
    : mps_sum (ck_shift_major t) y (y t + Rabs (ck_shift_c t) * y zn).
  Proof.
    exact (mps_sum_plus _ _ y _ _ (mps_sum_mvar t y) (mps_sum_scal _ _ y _ (mps_sum_mvar zn y))).
  Qed.

  (** [(f̃_j)_0 = (f_j)_0 − c_j = 0]. *)
  Lemma ck_shift_f0 `{ua : Univalence} (j : Fin m) (β : Fin N -> nat) (hβ : mdeg β = 0%nat)
    : ck_shift_f j β = 0.
  Proof.
    unfold ck_shift_f.
    rewrite (mps_subst_const N N _ _ β hβ), (mdeg_eq_zero β hβ), mone_at_zero. cring_paths.
  Qed.

End Shift.

(** At a slot [z_l] nothing is added; at a slot [u_k] the shift is [c_k = (f_k)_0]. *)
Example ck_shift_c_z (f : Fin 0 -> (Fin 1 -> nat) -> R)
  : ck_shift_c (fun _ => ck_z (n' := 0) (m := 0) (inr tt)) f (inr tt) = 0
  := idpath.

Example ck_shift_c_u (f : Fin 1 -> (Fin 1 -> nat) -> R)
  : ck_shift_c (fun _ => ck_u (n' := 0) (m := 1) (inr tt)) f (inr tt)
    = f (inr tt) (fun _ => 0%nat)
  := idpath.

(** [T_t] and its majorant at an index [δ]. *)
Example ck_shift_at (σ : Fin 2 -> ck_slot 0 1) (zn t : Fin 2)
  (f : Fin 1 -> (Fin 2 -> nat) -> R) (δ : Fin 2 -> nat)
  : ck_shift σ zn f t δ = mvar t δ + ck_shift_c σ f t * mvar zn δ
  := idpath.

Example ck_shift_major_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (σ : Fin 2 -> ck_slot 0 1) (zn t : Fin 2) (f : Fin 1 -> (Fin 2 -> nat) -> R)
  (δ : Fin 2 -> nat)
  : ck_shift_major σ zn f t δ = mvar t δ + Rabs (ck_shift_c σ f t) * mvar zn δ
  := idpath.

(** [f̃_j] has no constant term. *)
Example ck_shift_f_zero `{ua : Univalence} (σ : Fin 2 -> ck_slot 0 1) (zn : Fin 2)
  (f : Fin 1 -> (Fin 2 -> nat) -> R) (j : Fin 1)
  : ck_shift_f σ zn f j (fun _ => 0%nat) = 0
  := ck_shift_f0 σ zn f j _ (mdeg_zero 2).
