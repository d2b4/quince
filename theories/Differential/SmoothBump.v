(** The smooth bump on [Rⁿ]. With the step [h] of Analysis/SmoothStep
    ([h(t) = e^{-1/t}] for [t > 0], [0] for [t ≤ 0]),
    [ball_bump c r x = h(r² - |x - c|²)] is smooth on any subset of [Rⁿ]
    ([ball_bump_smooth]): [x ↦ r² - |x - c|²] is a sum of products of
    coordinates and constants, and [h] is smooth on [R¹]
    (Differential/SmoothOne), so the composite is smooth
    (Differential/SmoothOn's [issmoothon_compose]). Its values lie in
    [[0, 1]] ([ball_bump_nonneg], [ball_bump_le_one]); it is positive
    exactly on the open ball [|x - c| < r] ([ball_bump_pos],
    [ball_bump_pos_inv]) and [0] off it ([ball_bump_zero]). Example: at
    the centre the bump unfolds to [h(r² - |c - c|²)].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4),
    whose [f_{α,x}] is [h(ε² - |u(z)|²)] read through a chart [u].

    Contents:
    1. The step's values
    2. The bump

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec Exp SmoothStep.
From Quince.Differential Require Import CkOn SmoothOn SmoothOne SmoothLocal Atlas.

Local Open Scope hierarchy_scope.

(** * 1. The step's values *)

Lemma smooth_step_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (ht : t ≤ 0) : smooth_step t = 0.
Proof. rewrite smooth_step_deriv. exact (step_deriv_nonpos 0 t ht). Qed.

Lemma smooth_step_pos_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (ht : 0 < t) : smooth_step t = exp (- / t).
Proof.
  unfold smooth_step. destruct (Rle_lt_dec t 0) as [h | _]; [|reflexivity].
  destruct (Rlt_not_le _ _ ht h).
Qed.

Lemma smooth_step_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (ht : 0 < t) : 0 < smooth_step t.
Proof. rewrite (smooth_step_pos_eq t ht). exact (exp_pos _). Qed.

Lemma smooth_step_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : 0 ≤ smooth_step t.
Proof.
  destruct (Rle_lt_dec t 0) as [h | h].
  - rewrite (smooth_step_nonpos t h). exact (Rle_refl 0).
  - exact (Rlt_le_incl _ _ (smooth_step_pos t h)).
Qed.

Lemma smooth_step_le_one `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : smooth_step t ≤ 1.
Proof.
  destruct (Rle_lt_dec t 0) as [h | h].
  - rewrite (smooth_step_nonpos t h). exact (Rlt_le_incl _ _ Rlt_0_1).
  - rewrite (smooth_step_pos_eq t h), <- exp_0. apply exp_le.
    pose proof (Rinv_pos t h). linarith.
Qed.

(** [h] is positive only where its argument is. *)
Lemma smooth_step_pos_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (ht : 0 < smooth_step t) : 0 < t.
Proof.
  destruct (Rle_lt_dec t 0) as [h | h]; [|exact h].
  rewrite (smooth_step_nonpos t h) in ht. destruct (Rlt_irrefl _ ht).
Qed.

(** * 2. The bump *)

Definition ball_bump `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n) : R
  := smooth_step (r * r - dot (x - c) (x - c)).

Example ball_bump_center `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R)
  : ball_bump c r c = smooth_step (r * r - dot (c - c) (c - c))
  := idpath.

Section Bump.

  Lemma issmoothon_dot_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (c : fvec (R := R) n)
    : IsSmoothOn (fun _ => Build_HProp Unit) (fun x : fvec (R := R) n => dot (x - c) (x - c)).
  Proof.
    apply (issmoothon_of_isckon _ isopenvec_full). intro K.
    apply (isckon_sum _ isopenvec_full K). intro i.
    apply (issmoothon_isckon _ _).
    apply (issmoothon_mult _ isopenvec_full); apply (issmoothon_plus _ isopenvec_full);
      [apply issmoothon_coord | apply issmoothon_const | apply issmoothon_coord
      | apply issmoothon_const]; exact isopenvec_full.
  Qed.

  (** Michor's [h(ε² - |u(z)|²)], on [Rⁿ]. *)
  Theorem ball_bump_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (c : fvec (R := R) n) (r : R) (U : fvec (R := R) n -> HProp)
    : IsSmoothOn U (ball_bump c r).
  Proof.
    apply (issmoothon_subset (fun _ => Build_HProp Unit) U (fun _ _ => tt)).
    refine (issmoothon_compose _ isopenvec_full _ isopenvec_full
              (fun x _ => r * r - dot (x - c) (x - c)) (fun y => smooth_step (y fin_last))
              (fun _ _ => tt) _ (smooth_step_smooth _)).
    intro i. apply (issmoothon_plus _ isopenvec_full);
      [exact (issmoothon_const _ isopenvec_full _)|].
    refine (issmoothon_ext _ _ _ (fun y _ => _)
              (issmoothon_mult _ isopenvec_full _ _
                 (issmoothon_const _ isopenvec_full (- 1)) (issmoothon_dot_sub c))).
    cbn beta. cring_paths.
  Qed.

End Bump.

Lemma ball_bump_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n)
  : 0 ≤ ball_bump c r x.
Proof. exact (smooth_step_nonneg _). Qed.

Lemma ball_bump_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n)
  : ball_bump c r x ≤ 1.
Proof. exact (smooth_step_le_one _). Qed.

(** Positive on the open ball [|x - c|² < r²] … *)
Lemma ball_bump_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n)
  (hx : dot (x - c) (x - c) < r * r) : 0 < ball_bump c r x.
Proof. apply smooth_step_pos. linarith. Qed.

(** … and only there. *)
Lemma ball_bump_pos_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n)
  (hx : 0 < ball_bump c r x) : dot (x - c) (x - c) < r * r.
Proof. pose proof (smooth_step_pos_inv _ hx). linarith. Qed.

Lemma ball_bump_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (r : R) (x : fvec (R := R) n)
  (hx : r * r ≤ dot (x - c) (x - c)) : ball_bump c r x = 0.
Proof. apply smooth_step_nonpos. linarith. Qed.
