(** A function on a chart, cut off by a bump and extended by [0]. For a
    chart [i] of a smooth atlas on a Hausdorff [M], a closed ball
    [B̄(c, r)] inside an open [W ⊆ Vcᵢ], and [h] smooth on [W],

      [chart_extend i c r h z = b(φᵢ z) h(φᵢ z)]  on [Ucᵢ],  [0] off it,

    with [b] Differential/SmoothBump's [ball_bump c r], is a smooth
    function on [M] ([chart_extend_smooth]): near a point of
    [ψᵢ(B̄(c, r))] it is [b h] read through the chart, and off that
    closed set it is [0] near the point. Differential/ChartBump's
    [chart_bump] is the case [h = 1]; here [h] need only be smooth on
    [W], as Hadamard's [gⱼ] are on a ball.

    Original, for Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 1.7–1.8, p. 6, where functions on [Rⁿ] are read on
    a chart.

    Contents:
    1. The extension and its values
    2. Smoothness

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec.
From Quince.Topology Require Import Space FilterLimit Compact.
From Quince.Differential Require Import CkOn Chart Atlas SmoothOn SmoothLocal SmoothBump ClosedBall
  ChartBump.

Local Open Scope hierarchy_scope.

Section ChartExtend.

  (** * 1. The extension and its values *)

  Definition chart_extend `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (h : fvec (R := R) n -> R)
    (z : M) : R
    := match LEM (Uc i z) _ with
       | inl _ => ball_bump c r (phi i z) * h (phi i z)
       | inr _ => 0
       end.

  Example chart_extend_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (h : fvec (R := R) n -> R)
    (z : M) (nu : ~ Uc i z)
    : chart_extend Uc phi i c r h z = 0.
  Proof.
    unfold chart_extend. destruct (LEM (Uc i z) _) as [u | _]; [destruct (nu u) | reflexivity].
  Qed.

  Lemma chart_extend_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (h : fvec (R := R) n -> R)
    (z : M) (u : Uc i z)
    : chart_extend Uc phi i c r h z = ball_bump c r (phi i z) * h (phi i z).
  Proof.
    unfold chart_extend. destruct (LEM (Uc i z) _) as [_ | nu]; [reflexivity | destruct (nu u)].
  Qed.

  (** [0] off [ψᵢ(B̄(c, r))]. *)
  Lemma chart_extend_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R) (h : fvec (R := R) n -> R)
    (z : M) (hz : ~ chart_ball psi i c r z)
    : chart_extend Uc phi i c r h z = 0.
  Proof.
    unfold chart_extend. destruct (LEM (Uc i z) _) as [u | _]; [|reflexivity].
    rewrite ball_bump_zero; [cring_paths|].
    destruct (Rle_lt_dec (dot (phi i z - c) (phi i z - c)) (r * r)) as [k | k];
      [|exact (Rlt_le_incl _ _ k)].
    destruct (hz (tr (phi i z; (k, chart_left (IsChart := atlas_chart i) z u)))).
  Qed.

  (** * 2. Smoothness *)

  Theorem chart_extend_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R)
    (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (sW : subset W (Vc i))
    (sB : subset (vec_closed_ball c r) W) (h : fvec (R := R) n -> R) (hh : IsSmoothOn W h)
    : IsSmoothFunction psi Vc (chart_extend Uc phi i c r h).
  Proof.
    pose proof (fun y k => sW y (sB y k)) as sBV.
    intro j. apply issmoothon_local. intros y vy.
    destruct (LEM (chart_ball psi i c r (psi j y)) _) as [b | nb].
    - pose proof (chart_open_image (IsChart := atlas_chart j) _
                    (chart_open_preimage (IsChart := atlas_chart i) W oW)) as oV.
      assert (wy : W (phi i (psi j y))).
      { strip_truncations. destruct b as [y' [k e]]. rewrite <- e.
        rewrite (chart_right (IsChart := atlas_chart i) y' (sBV y' k)). exact (sB y' k). }
      refine (tr (_; (oV, (vy, (chart_ball_sub Uc phi psi Vc i c r sBV _ b, wy)),
                      fun z hz => fst hz, _))).
      refine (issmoothon_ext _ _ _ (fun z hz => (chart_extend_on Uc phi i c r h _ (fst (snd hz)))^) _).
      refine (issmoothon_compose _ oV _ oW (fun z => phi i (psi j z))
                (fun y => ball_bump c r y * h y) (fun z hz => snd (snd hz)) _
                (issmoothon_mult W oW _ _ (ball_bump_smooth c r W) hh)).
      intro l. refine (issmoothon_subset _ _ _ _ (atlas_smooth j i l)).
      intros z hz. exact (fst hz, fst (snd hz)).
    - pose proof (chart_open_image (IsChart := atlas_chart j)
                    (complement (chart_ball psi i c r))
                    (chart_ball_closed Uc phi psi Vc i c r sBV)) as oV.
      refine (tr (_; (oV, (vy, nb), fun z hz => fst hz, _))).
      exact (issmoothon_ext _ _ _ (fun z hz => (chart_extend_zero Uc phi psi Vc i c r h _ (snd hz))^)
               (issmoothon_const _ oV 0)).
  Qed.

End ChartExtend.
