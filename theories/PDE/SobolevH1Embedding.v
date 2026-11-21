(** The Sobolev embedding [H¹(0, 1) → C[0, 1]] for [PDE/SobolevH1]'s
    carrier: [|h1_fun p x| ≤ 3 ‖p‖₁] at every [x] ([h1_sup_bound]),
    [|h1_fun p x - h1_fun p y| ≤ ‖p‖₁ √|x - y|] ([h1_holder]), so
    [h1_fun p] restricted to [[0, 1]] is a point [h1_cmap p] of
    [Functional/ContinuousMaps]' [C([0, 1])], and [p ↦ h1_cmap p] is
    linear with sup norm at most [3 ‖p‖₁] ([isboundedlinear_h1_cmap]).

    Written here, following J. K. Hunter and B. Nachtergaele, Applied
    Analysis (2001), chapter 10, Theorem 10.25 (Sobolev embedding),
    p. 266: [H¹((0, 1)) ⊂ C([0, 1])] with [‖u‖_∞ ≤ C ‖u‖_{H¹}], (10.32).
    Their proof bounds [C^∞] functions and extends by density; here the
    continuous representative [c + ∫₀ˣ g] is data and the bound is
    proved for every point of [H¹] directly, with [C = 3]. The Hölder
    bound is J. K. Hunter, Notes on Partial Differential Equations (UC
    Davis, revised 2014-06-18), Example 4.8, p. 97, with [‖f'‖] replaced
    by the larger [‖p‖₁]. That the embedding is injective is not proved
    here.

    Contents:
    1. The pointwise bounds
    2. The map into [C([0, 1])]
    3. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import ContinuousMap.
From Quince.Topology Require Import CompactInterval.
From Quince.Topology Require Import CompactSubspace.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import ContinuousNormed.
From Quince.Functional Require Import ContinuousMaps.
From Quince.Functional Require Import ContinuousMapsComplete.
From Quince.Functional Require Import BoundedLinear.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH1Complete.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SobolevH1Embedding.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).
  Local Notation N1 := (inner_norm h1_inner).
  Local Notation I := {s : R & closed_interval 0 1 s}.
  Local Notation dI := (sub_dist Rdist (closed_interval 0 1)).
  Local Notation C01 := (CMap dI Rabs).

  (** * 1. The pointwise bounds *)

  Theorem h1_sup_bound `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) (x : R)
    : Rabs (h1_fun p x) ≤ 3 * N1 p.
  Proof.
    pose proof (Rabs_triang (fst p) (lint (snd p) x)) as t.
    pose proof (h1_const_le_norm p) as a.
    pose proof (lint_bound (snd p) x) as b.
    pose proof (h1_der_norm_le p) as d. change (h1_der p) with (snd p) in d.
    unfold h1_fun. linarith.
  Qed.

  Theorem h1_holder `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) (x y : R)
    : Rabs (h1_fun p x - h1_fun p y) ≤ N1 p * sqrt (Rabs (x - y)).
  Proof.
    assert (e : h1_fun p x - h1_fun p y = lint (snd p) x - lint (snd p) y)
      by (unfold h1_fun; cring_paths).
    rewrite e. refine (Rle_trans _ _ _ (lint_holder (snd p) x y) _).
    exact (Rmult_le_compat_r _ _ _ (sqrt_pos _) (h1_der_norm_le p)).
  Qed.

  (** * 2. The map into [C([0, 1])] *)

  Lemma continuous_h1_fun `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : @IsContinuous I R (open_metric dI) (open_metric (norm_dist Rabs)) (fun t => h1_fun p t.1).
  Proof.
    apply (snd (continuous_normed_iff Rabs dI Rabs _)). intros t e he.
    pose (K := N1 p).
    assert (hK : 0 ≤ K) by exact (inner_norm_nonneg h1_inner p).
    assert (K1 : 0 < K + 1) by linarith.
    pose (r := e / (K + 1)).
    assert (hr : 0 < r) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ K1)).
    refine (tr (r * r; (Rmult_lt_0_compat _ _ hr hr, fun u hu => _))).
    change (Rdist t.1 u.1 < r * r) in hu. unfold Rdist in hu.
    change (Rabs (h1_fun p t.1 - h1_fun p u.1) < e).
    refine (Rle_lt_trans _ _ _ (h1_holder p t.1 u.1) _).
    assert (s : sqrt (Rabs (t.1 - u.1)) ≤ r).
    { refine (Rle_trans _ _ _ (sqrt_le_mono _ _ (Rabs_pos _) (Rlt_le_incl _ _ hu)) _).
      rewrite (sqrt_square r (Rlt_le_incl _ _ hr)). exact (Rle_refl _). }
    refine (Rle_lt_trans _ (K * r) _ (Rmult_le_compat_l _ _ _ hK s) _).
    assert (e2 : K * r + r = e) by (unfold r; cfield_lra).
    linarith.
  Qed.

  Lemma h1_fun_plus `{lem : ExcludedMiddle} `{ua : Univalence} (p q : H1) (x : R)
    : h1_fun (p + q) x = h1_fun p x + h1_fun q x.
  Proof.
    unfold h1_fun. change (fst (p + q)) with (fst p + fst q).
    change (snd (p + q)) with (snd p + snd q).
    rewrite lint_plus. cring_paths.
  Qed.

  Lemma h1_fun_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (a : R) (p : H1) (x : R)
    : h1_fun (scalar a p) x = a * h1_fun p x.
  Proof.
    unfold h1_fun. change (fst (scalar a p)) with (a * fst p).
    change (snd (scalar a p)) with (scalar a (snd p)).
    rewrite lint_scalar. cring_paths.
  Qed.

  Definition h1_cmap `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) : C01
    := Build_ContinuousMap I R _ _ (fun t => h1_fun p t.1) (continuous_h1_fun p).

  (** Hunter and Nachtergaele's (10.32), with [C = 3]. *)
  Theorem h1_cmap_sup_le `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : sup_norm Rabs dI Rabs (compact_c_interval 0 1) (h1_cmap p) ≤ 3 * N1 p.
  Proof.
    apply sup_norm_least.
    - pose proof (inner_norm_nonneg h1_inner p). linarith.
    - intros t. exact (h1_sup_bound p t.1).
  Qed.

  Theorem isboundedlinear_h1_cmap `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsBoundedLinear (K := R) N1 (sup_norm Rabs dI Rabs (compact_c_interval 0 1)) h1_cmap.
  Proof.
    split.
    - split.
      + intros p q. apply path_cmap; try exact _. intros t. exact (h1_fun_plus p q t.1).
      + intros a p. apply path_cmap; try exact _. intros t. exact (h1_fun_scalar a p t.1).
    - refine (tr (3; (_, h1_cmap_sup_le))). linarith.
  Qed.

End SobolevH1Embedding.

(** * 3. Examples *)

Example h1_cmap_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (p : H1) (t : {s : R & closed_interval 0 1 s})
  : h1_cmap p t = fst p + lint (snd p) t.1
  := idpath.

(** At [0] the embedded function takes the value [c]. *)
Example h1_cmap_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (g : Lp (interval_measure 0 1) 2)
  : h1_cmap (c, g) (0; (Rle_refl 0, Rlt_le_incl _ _ Rlt_0_1)) = c.
Proof.
  change (c + lint g 0 = c). rewrite (lint_left g 0 (Rle_refl _)). cring_paths.
Qed.
