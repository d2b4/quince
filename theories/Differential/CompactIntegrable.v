(** A compactly supported continuous function on [Rⁿ] is integrable, and so
    is a smooth top form read in a chart, when it vanishes off a compact set of
    [M] inside the chart. Off the image of the compact set, closed by
    Heine-Borel, the function is [0], so the integrand cut off by the indicator
    of the chart's image is continuous on all of [Rⁿ]
    ([continuous_at_rind_compact]). [Measure/BoxContinuous] integrates it over a
    box containing that image ([integrable_rind_compact]).

    Original, over [Measure/BoxContinuous] and [Differential/ChartIntegral], the
    fact that Michor, *Topics in Differential Geometry* (2008), author's PDF,
    10.3 (p. 125), uses without comment for the finite sum there.

    Contents:
    1. Compact support on [Rⁿ]
    2. The image of a compact set under a chart
    3. The reading of a top form

    Layer: Differential.
    Dependencies: Chart, Atlas, ManifoldForm, FormChart, SmoothForm, CkOn, CkOnCompose,
    SmoothOn, ChartIntegral; Measure SigmaAlgebra, Borel, MeasurableReal, IndicatorReal, Integrable, VecSigma,
    LebesgueVec, BoxContinuous;
    Topology Space, Metric, InnerNorm, Compact, CompactBox, EuclideanCompact, SupContinuous;
    Analysis FrechetDerivative, ContinuityVec, OpenVec; LinearAlgebra DotProduct; Algebra
    FreeModule; Reals Axioms, Derived, Ring, Order, Abs; Numbers Linarith; Hierarchy FinSets,
    Operations, Notations, Subsets, Projective; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import Space Metric InnerNorm Compact CompactBox EuclideanCompact
  SupContinuous.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec OpenVec.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal IndicatorReal Integrable VecSigma
  LebesgueVec BoxContinuous.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn Chart Atlas ManifoldForm
  FormChart SmoothForm ChartIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Compact support on [Rⁿ] *)

Section CompactSupport.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}.

  (** A compact set of [IsOpenVec] is one of the Euclidean metric. *)
  Lemma compact_euclid (K : fvec (R := R) n -> HProp) (cK : @IsCompact _ (open_fvec n) K)
    : @IsCompact _ (open_metric (inner_dist dot)) K.
  Proof.
    refine (compact_of_coarser (open_fvec n) _ _ K cK).
    intros U oU. exact (snd (isopenvec_iff_open U) oU).
  Qed.

  (** A compact set lies in a box with [a ≤ b]. *)
  Lemma compact_in_box (K : fvec (R := R) n -> HProp) (cK : @IsCompact _ (open_fvec n) K)
    : merely {r : R & ((0 ≤ r) * subset K (vec_box (fun _ => - r) (fun _ => r)))%type}.
  Proof.
    pose proof (snd (fst (heine_borel_euclid n K) (compact_euclid K cK))) as b.
    strip_truncations. destruct b as [r hr].
    refine (tr (Rabs r; (Rabs_pos r, fun x kx i => _))).
    pose proof (vec_box_of_ball r x (inner_ball_in_sup_ball _ r x (hr x kx)) i) as [h1 h2].
    pose proof (Rle_abs r) as l. split; linarith.
  Qed.

  Context (W : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
    (hf : forall x, W x -> continuous_at_vec (fun z (_ : Fin 1) => f z) x)
    (oW : IsOpenVec W) (K : fvec (R := R) n -> HProp) (cK : @IsCompact _ (open_fvec n) K)
    (sK : subset K W) (hz : forall x, W x -> ~ K x -> f x = 0).

  Lemma continuous_at_rind_compact (x : fvec (R := R) n)
    : continuous_at_vec (fun z (_ : Fin 1) => rind W z * f z) x.
  Proof.
    destruct (LEM (W x) _) as [wx | nw].
    - pose proof (oW x wx) as b. strip_truncations. destruct b as [r [pr hr]].
      refine (continuous_at_vec_local _ _ x r pr (fun k hk => _) (hf x wx)).
      apply path_forall; intro a. rewrite (rind_in W _ (hr k hk)). ring_paths.
    - pose proof (fst (fst (heine_borel_euclid n K) (compact_euclid K cK))) as cl.
      pose proof (snd (isopenvec_iff_open _) cl x (fun k => nw (sK x k))) as b.
      strip_truncations. destruct b as [r [pr hr]].
      refine (continuous_at_vec_local _ _ x r pr (fun k hk => _) (continuous_at_vec_const (fun _ => 0) x)).
      apply path_forall; intro a.
      destruct (LEM (W (x + k)) _) as [wk | nk].
      + rewrite (hz _ wk (hr k hk)). cbn. ring_paths.
      + rewrite (rind_out W _ nk). cbn. ring_paths.
  Qed.

  Theorem integrable_rind_compact
    : IsIntegrable (lebesgue_vec n) (fun x => rind W x * f x).
  Proof.
    pose proof (compact_in_box K cK) as b. strip_truncations. destruct b as [r [pr hr]].
    pose (F := fun x => rind W x * f x).
    pose proof (iscontinuous_of_continuous_at_vec F continuous_at_rind_compact) as cF.
    pose proof (integrable_box_continuous n F (fun _ => - r) (fun _ => r)
                  (fun _ => ltac:(linarith))) as i.
    refine (transport (IsIntegrable (lebesgue_vec n)) (path_forall _ _ (fun x => _)) i).
    change (rind (vec_box (fun _ => - r) (fun _ => r)) x * F x = F x).
    destruct (LEM (K x) _) as [kx | nk].
    - rewrite (rind_in _ x (hr x kx)). ring_paths.
    - assert (z : F x = 0).
      { unfold F. destruct (LEM (W x) _) as [wx | nw].
        - rewrite (hz x wx nk). ring_paths.
        - rewrite (rind_out W x nw). ring_paths. }
      rewrite z. ring_paths.
  Qed.

End CompactSupport.

(** * 2. The image of a compact set under a chart *)

Lemma compact_chart_image {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
  `{!IsChart Uc phi psi Vc} (K : M -> HProp) (cK : IsCompact K) (sK : subset K Uc)
  : @IsCompact _ (open_fvec n) (subset_image phi K).
Proof.
  intros J U oU c.
  refine (Trunc_functor (-1) _ (cK J (fun j => Uc ⊓ preimage phi (U j))
            (fun j => chart_open_preimage _ (oU j)) _)).
  - intros [l hl]. refine (l; fun y ky => _). strip_truncations. destruct ky as [x [kx p]].
    destruct p. refine (Trunc_functor (-1) _ (hl x kx)). intros [j [ij [_ u]]]. exact (j; (ij, u)).
  - intros x kx. refine (Trunc_functor (-1) _ (c (phi x) (tr (x; (kx, idpath))))).
    intros [j u]. exact (j; (sK x kx, u)).
Qed.

(** * 3. The reading of a top form *)

Section ChartTop.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat}
    {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
    (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
    `{A : !IsSmoothAtlas Uc phi psi Vc}.

  (** A smooth top form vanishing off a compact set inside a chart is integrable
      through it. *)
  Theorem integrable_chart_top (u : manifold_form psi Vc n) (hs : IsSmoothForm Uc phi psi Vc u)
    (i : I) (K : M -> HProp) (cK : IsCompact K) (sK : subset K (Uc i))
    (hu : IsSupportedIn psi Vc u K)
    : IsIntegrable (lebesgue_vec n) (fun y => rind (Vc i) y * chart_top Uc phi psi Vc u i y).
  Proof.
    pose proof (atlas_chart i) as ci.
    refine (integrable_rind_compact (Vc i) _ _ (atlas_open_cod Uc phi psi Vc i)
              (subset_image (phi i) K) (compact_chart_image _ _ _ _ K cK sK) _ _).
    - exact (isckon_continuous _ (atlas_open_cod Uc phi psi Vc i) 0 _
               (issmoothon_isckon _ _ (hs i _) 1)).
    - intros y ky. strip_truncations. destruct ky as [x [kx p]]. destruct p.
      exact (chart_maps_to x (sK x kx)).
    - intros y hy nk. refine (chart_top_out Uc phi psi Vc u K hu i y _).
      intro k. apply nk. refine (tr (psi i y; (k, chart_right y hy))).
  Qed.

End ChartTop.
