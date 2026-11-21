(** A smooth cut-off on [[0, 1]]. For [a < b], the ramp
    [s(x − a) / (s(x − a) + s(b − x))], with [s] the smooth step, is [0]
    up to [a], [1] from [b] on, takes values in [[0, 1]], and is smooth,
    since its denominator has no zero ([cutoff_ramp]). For [0 < δ], the
    product of the ramps from [δ] to [2δ] at [x] and at [1 − x] is [0]
    off [(δ, 1 − δ)], [1] on [[2δ, 1 − 2δ]], in [[0, 1]], and smooth
    ([cutoff_plateau]). Examples: the ramp is [0] at [a] and [1] at [b].

    Written here, as a smooth form of the cut-off of J. van Neerven,
    *Functional Analysis*, arXiv 2112.11166v8, proof of Proposition
    2.30, (2.5), p. 58 (page rendered and read), which is the
    continuous [max{0, 1 − d(x, K) / δ}], [1] on [K] and [0] off the
    [δ]-neighbourhood of [K]; here [K = [2δ, 1 − 2δ]], and the ramps
    are built from the smooth step [e^{-1/t}].

    Contents:
    1. The ramp
    2. The plateau
    3. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import SmoothStep.
From Quince.Analysis Require Import SmoothFun.
From Quince.Differential Require Import SmoothBump.

Local Open Scope hierarchy_scope.

(** * 1. The ramp *)

(** [s(x − a) / (s(x − a) + s(b − x))]. *)
Definition cutoff_ramp `{lem : ExcludedMiddle} `{ua : Univalence} (a b x : R) : R
  := smooth_step (x - a) / (smooth_step (x - a) + smooth_step (b - x)).

Section Ramp.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (hab : a < b).

  Lemma cutoff_ramp_den_pos (x : R)
    : 0 < smooth_step (x - a) + smooth_step (b - x).
  Proof.
    pose proof (smooth_step_nonneg (x - a)). pose proof (smooth_step_nonneg (b - x)).
    destruct (Rle_lt_dec x a) as [h | h].
    - assert (p : 0 < b - x) by linarith. pose proof (smooth_step_pos _ p). linarith.
    - assert (p : 0 < x - a) by linarith. pose proof (smooth_step_pos _ p). linarith.
  Qed.

  Lemma cutoff_ramp_zero (x : R) (hx : x ≤ a) : cutoff_ramp a b x = 0.
  Proof.
    assert (p : x - a ≤ 0) by linarith.
    unfold cutoff_ramp. rewrite (smooth_step_nonpos _ p). cring_paths.
  Qed.

  Lemma cutoff_ramp_one (x : R) (hx : b ≤ x) : cutoff_ramp a b x = 1.
  Proof.
    assert (p : b - x ≤ 0) by linarith. assert (q : 0 < x - a) by linarith.
    pose proof (smooth_step_pos _ q) as s.
    unfold cutoff_ramp. rewrite (smooth_step_nonpos _ p).
    cfield_paths. apply Rlt_neq. rewrite Rplus_0_r. exact s.
  Qed.

  Lemma cutoff_ramp_nonneg (x : R) : 0 ≤ cutoff_ramp a b x.
  Proof.
    pose proof (cutoff_ramp_den_pos x) as d.
    exact (Rmult_le_pos _ _ (smooth_step_nonneg _) (Rlt_le_incl _ _ (Rinv_pos _ d))).
  Qed.

  Lemma cutoff_ramp_le_one (x : R) : cutoff_ramp a b x ≤ 1.
  Proof.
    pose proof (cutoff_ramp_den_pos x) as d.
    assert (e : cutoff_ramp a b x
                = 1 - smooth_step (b - x) / (smooth_step (x - a) + smooth_step (b - x))).
    { unfold cutoff_ramp. cfield_paths. apply Rlt_neq. exact d. }
    pose proof (Rmult_le_pos _ _ (smooth_step_nonneg (b - x)) (Rlt_le_incl _ _ (Rinv_pos _ d))).
    rewrite e. linarith.
  Qed.

  Lemma issmooth_cutoff_ramp : IsSmoothFun (cutoff_ramp a b).
  Proof.
    pose proof issmooth_smooth_step as s.
    refine (issmooth_ext _ _ (fun x => _) (issmooth_mult _ _
              (issmooth_affine _ 1 (- a) s)
              (issmooth_inv _ (fun x => _)
                 (issmooth_plus _ _ (issmooth_affine _ 1 (- a) s)
                    (issmooth_affine _ (- 1) b s))))).
    - unfold cutoff_ramp.
      refine (ap011 (fun u v => smooth_step u / (smooth_step u + smooth_step v)) _ _); cring_paths.
    - cbn beta. apply Rlt_neq.
      refine (transport (fun u => 0 < u) _ (cutoff_ramp_den_pos x)).
      refine (ap011 (fun u v => smooth_step u + smooth_step v) _ _); cring_paths.
  Qed.

End Ramp.

(** * 2. The plateau *)

(** The ramp from [δ] to [2δ] at [x] times the same at [1 − x]. *)
Definition cutoff_plateau `{lem : ExcludedMiddle} `{ua : Univalence} (delta x : R) : R
  := cutoff_ramp delta (2 * delta) x * cutoff_ramp delta (2 * delta) (1 - x).

Section Plateau.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (delta : R) (hd : 0 < delta).

  Let hab : delta < 2 * delta.
  Proof. linarith. Qed.

  Lemma cutoff_plateau_zero (x : R) (hx : (x ≤ delta) + (1 - delta ≤ x))
    : cutoff_plateau delta x = 0.
  Proof.
    unfold cutoff_plateau. destruct hx as [h | h].
    - rewrite (cutoff_ramp_zero _ _ hab x h). cring_paths.
    - assert (h' : 1 - x ≤ delta) by linarith.
      rewrite (cutoff_ramp_zero _ _ hab (1 - x) h'). cring_paths.
  Qed.

  Lemma cutoff_plateau_one (x : R) (l : 2 * delta ≤ x) (u : x ≤ 1 - 2 * delta)
    : cutoff_plateau delta x = 1.
  Proof.
    assert (u' : 2 * delta ≤ 1 - x) by linarith.
    unfold cutoff_plateau.
    rewrite (cutoff_ramp_one _ _ hab x l), (cutoff_ramp_one _ _ hab (1 - x) u'). cring_paths.
  Qed.

  Lemma cutoff_plateau_nonneg (x : R) : 0 ≤ cutoff_plateau delta x.
  Proof.
    exact (Rmult_le_pos _ _ (cutoff_ramp_nonneg _ _ hab x) (cutoff_ramp_nonneg _ _ hab (1 - x))).
  Qed.

  Lemma cutoff_plateau_le_one (x : R) : cutoff_plateau delta x ≤ 1.
  Proof.
    pose proof (cutoff_ramp_nonneg _ _ hab x) as a0.
    pose proof (cutoff_ramp_le_one _ _ hab x) as a1.
    pose proof (cutoff_ramp_le_one _ _ hab (1 - x)) as b1.
    unfold cutoff_plateau.
    refine (Rle_trans _ (cutoff_ramp delta (2 * delta) x * 1) _ _ _).
    - exact (Rmult_le_compat_l _ _ _ a0 b1).
    - rewrite Rmult_1_r. exact a1.
  Qed.

  Lemma issmooth_cutoff_plateau : IsSmoothFun (cutoff_plateau delta).
  Proof.
    pose proof (issmooth_cutoff_ramp _ _ hab) as r.
    refine (issmooth_ext _ _ (fun x => _)
              (issmooth_mult _ _ r (issmooth_affine _ (- 1) 1 r))).
    unfold cutoff_plateau. refine (ap (fun u => _ * cutoff_ramp _ _ u) _). cring_paths.
  Qed.

End Plateau.

(** * 3. Examples *)

Example cutoff_ramp_at_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : cutoff_ramp 0 1 0 = 0
  := cutoff_ramp_zero 0 1 Rlt_0_1 0 (Rle_refl 0).

Example cutoff_ramp_at_one `{lem : ExcludedMiddle} `{ua : Univalence}
  : cutoff_ramp 0 1 1 = 1
  := cutoff_ramp_one 0 1 Rlt_0_1 1 (Rle_refl 1).
