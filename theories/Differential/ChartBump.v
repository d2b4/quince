(** Michor's bump on a manifold. For a chart [i] of a smooth atlas on a
    Hausdorff space [M] and a closed ball [B̄(c, r)] inside [Vcᵢ], the
    function [ball_bump c r ∘ φᵢ] on [Ucᵢ], [0] off it ([chart_bump]),
    is a smooth function on [M] ([chart_bump_smooth]). The image
    [ψᵢ(B̄)] is compact in [M] ([chart_image_compact]: a cover of it
    pulls back through the chart to a cover of [B̄]), so closed
    ([chart_ball_closed], Topology/Hausdorff, under propositional
    resizing); the bump vanishes off it ([chart_bump_zero]). Read
    through a chart [j], near a point of [ψⱼ⁻¹(Ucᵢ)] the bump is
    [ball_bump] after the transition [φᵢ ∘ ψⱼ], and near a point off
    [Ucᵢ], so off [ψᵢ(B̄)], it is [0]; smoothness is local
    (Differential/SmoothLocal). It is [≥ 0] and positive at the point
    with chart value [c] when [0 < r] ([chart_bump_nonneg],
    [chart_bump_pos]). Examples: [ψᵢ(B̄)] unfolds to an image; off
    [Ucᵢ] the bump is [0].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4):
    [f_{α,x}(z) = h(ε² - |u(z)|²)] for [z ∈ U], [0] for [z ∉ U].

    Contents:
    1. The chart image of a compact set
    2. The bump
    3. Smoothness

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
From Quince.Topology Require Import Space FilterLimit Compact Hausdorff.
From Quince.Differential Require Import Chart Atlas SmoothOn SmoothLocal SmoothBump ClosedBall.

Local Open Scope hierarchy_scope.

Section ChartBump.

  (** * 1. The chart image of a compact set *)

  Theorem chart_image_compact `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (K : fvec (R := R) n -> HProp)
    (cK : @IsCompact _ (open_fvec n) K) (sK : subset K (Vc i))
    : IsCompact (subset_image (psi i) K).
  Proof.
    intros J V oV cov.
    pose proof (cK J (fun j => Vc i ⊓ preimage (psi i) (V j))
                  (fun j => chart_open_image (IsChart := atlas_chart i) _ (oV j))
                  (fun y k => Trunc_functor (-1) (fun jv => (jv.1; (sK y k, jv.2)))
                                (cov (psi i y) (tr (y; (k, idpath)))))) as a.
    strip_truncations. destruct a as [l a]. refine (tr (l; _)).
    intros z hz. strip_truncations. destruct hz as [y [k p]]. destruct p.
    exact (Trunc_functor (-1) (fun jv => (jv.1; (fst jv.2, snd (snd jv.2)))) (a y k)).
  Qed.

  (** [ψᵢ(B̄(c, r))], for a ball inside [Vcᵢ]. *)
  Definition chart_ball `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (i : I) (c : fvec (R := R) n) (r : R) : M -> HProp
    := subset_image (psi i) (vec_closed_ball c r).

  Example chart_ball_at `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (i : I) (c : fvec (R := R) n) (r : R) (z : M)
    : chart_ball psi i c r z
      = Build_HProp (merely {y : fvec (R := R) n & (vec_closed_ball c r y * (psi i y = z))%type})
    := idpath.

  Lemma chart_ball_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R)
    (sB : subset (vec_closed_ball c r) (Vc i))
    : closed (chart_ball psi i c r).
  Proof.
    exact (compact_closed_hausdorff _ (chart_image_compact Uc phi psi Vc i _ (vec_closed_ball_compact c r) sB)).
  Qed.

  Lemma chart_ball_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R)
    (sB : subset (vec_closed_ball c r) (Vc i))
    : subset (chart_ball psi i c r) (Uc i).
  Proof.
    intros z hz. strip_truncations. destruct hz as [y [k p]]. destruct p.
    exact (chart_maps_from (IsChart := atlas_chart i) y (sB y k)).
  Qed.

  (** * 2. The bump *)

  Definition chart_bump `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (z : M) : R
    := match LEM (Uc i z) _ with
       | inl _ => ball_bump c r (phi i z)
       | inr _ => 0
       end.

  Example chart_bump_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (z : M) (nu : ~ Uc i z)
    : chart_bump Uc phi i c r z = 0.
  Proof.
    unfold chart_bump. destruct (LEM (Uc i z) _) as [u | _]; [destruct (nu u) | reflexivity].
  Qed.

  Lemma chart_bump_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (z : M) (u : Uc i z)
    : chart_bump Uc phi i c r z = ball_bump c r (phi i z).
  Proof.
    unfold chart_bump. destruct (LEM (Uc i z) _) as [_ | nu]; [reflexivity | destruct (nu u)].
  Qed.

  Lemma chart_bump_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (c : fvec (R := R) n) (r : R) (z : M)
    : 0 ≤ (chart_bump Uc phi) i c r z.
  Proof.
    unfold chart_bump. destruct (LEM (Uc i z) _);
      [exact (ball_bump_nonneg _ _ _) | exact (Rle_refl 0)].
  Qed.

  (** Michor's [supp f_{α,x} ⊆ U_α], with [Ucᵢ] for [U ∩ U_α]: the bump
      is [0] off [ψᵢ(B̄)], a closed set inside [Ucᵢ]. *)
  Lemma chart_bump_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R) (z : M)
    (hz : ~ (chart_ball psi) i c r z)
    : chart_bump Uc phi i c r z = 0.
  Proof.
    unfold chart_bump. destruct (LEM (Uc i z) _) as [u | _]; [|reflexivity].
    apply ball_bump_zero.
    destruct (Rle_lt_dec (dot (phi i z - c) (phi i z - c)) (r * r)) as [h | h];
      [|exact (Rlt_le_incl _ _ h)].
    destruct (hz (tr (phi i z; (h, chart_left (IsChart := atlas_chart i) z u)))).
  Qed.

  Lemma chart_bump_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (i : I) (p : M) (u : Uc i p) (r : R) (pr : 0 < r)
    : 0 < (chart_bump Uc phi) i (phi i p) r p.
  Proof.
    rewrite (chart_bump_on Uc phi i _ r p u). apply ball_bump_pos.
    assert (e : phi i p - phi i p = 0).
    { apply path_forall; intro k. change (phi i p k + - phi i p k = 0). cring_paths. }
    rewrite e, dot_zero_l. exact (Rmult_lt_0_compat _ _ pr pr).
  Qed.

  (** * 3. Smoothness *)

  Theorem chart_bump_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R)
    (sB : subset (vec_closed_ball c r) (Vc i))
    : IsSmoothFunction psi Vc (chart_bump Uc phi i c r).
  Proof.
    intro j. apply issmoothon_local. intros y vy.
    destruct (LEM (Uc i (psi j y)) _) as [u | nu].
    - pose proof (chart_open_image (IsChart := atlas_chart j) _
                    (chart_open_dom (IsChart := atlas_chart i))) as oV.
      refine (tr (_; (oV, (vy, u), fun z hz => fst hz, _))).
      refine (issmoothon_ext _ _ _ (fun z hz => (chart_bump_on Uc phi i c r _ (snd hz))^)
                (issmoothon_compose _ oV _ isopenvec_full (fun z => phi i (psi j z))
                   (ball_bump c r) (fun _ _ => tt) (atlas_smooth j i) (ball_bump_smooth c r _))).
    - pose proof (chart_open_image (IsChart := atlas_chart j) (complement (chart_ball psi i c r))
                    (chart_ball_closed Uc phi psi Vc i c r sB)) as oV.
      refine (tr (_; (oV, (vy, fun k => nu (chart_ball_sub Uc phi psi Vc i c r sB _ k)), fun z hz => fst hz, _))).
      exact (issmoothon_ext _ _ _ (fun z hz => (chart_bump_zero Uc phi psi Vc i c r _ (snd hz))^)
               (issmoothon_const _ oV 0)).
  Qed.

End ChartBump.
