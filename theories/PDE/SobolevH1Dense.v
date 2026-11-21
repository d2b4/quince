(** [C¹] functions are dense in [H¹(0, 1)]. A [u] of
    [Differential/C1Interval]'s [C1ab 0 1] gives the point
    [(u 0, [u'])] of [H1] ([h1_of_c1]), whose function agrees with [u] on
    [[0, 1]] ([h1_fun_of_c1]), by the fundamental theorem of calculus.
    For [c] and [f] continuous, [x ↦ c + ∫₀ˣ f(clamp 0 1 t) dt] is such a
    [u] ([c1_primitive]), sent to [(c, [f])]. Every [(c, g)] of [H1] is
    within [ε] of one of these ([c1_dense_h1]), since
    [‖(0, h)‖_{H¹} ≤ 2 ‖h‖] and the continuous classes are dense in
    [L²(0, 1)].

    Written here, following J. K. Hunter and B. Nachtergaele, Applied
    Analysis (2001), chapter 10, Theorem 10.22, p. 264: [C^∞([0, 1])]
    is dense in [H^k((0, 1))]. This file proves the case [k = 1] with
    [C¹] in place of [C^∞], and not by their proof (stretching the
    interval and mollifying): here a point of [H¹] is a pair [(c, g)],
    and approximating [g] in [L²] by a continuous [f] gives a [C¹]
    function [c + ∫₀ˣ f]. The density of [C^∞] is not proved.

    Contents:
    1. [C¹] functions in [H¹]
    2. Density
    3. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import FTC.
From Quince.Analysis Require Import SubstitutionOn.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.Differential Require Import C1Interval.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH1Complete.
From Quince.PDE Require Import IntegrationByParts.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SobolevH1Dense.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. [C¹] functions in [H¹] *)

  (** [u ↦ (u 0, [u'])]. *)
  Definition h1_of_c1 `{lem : ExcludedMiddle} `{ua : Univalence} (u : C1ab 0 1) : H1
    := (c1_fun u 0, l2i_class (c1_der u) (snd (fst u.2))).

  (** The function of [h1_of_c1 u] is [u] on [[0, 1]]. *)
  Theorem h1_fun_of_c1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab 0 1) (x : R) (l : 0 ≤ x) (r : x ≤ 1)
    : h1_fun (h1_of_c1 u) x = c1_fun u x.
  Proof.
    unfold h1_fun, h1_of_c1. cbn [fst snd].
    rewrite (lint_riemann (c1_der u) (snd (fst u.2)) x l r
               (cont_integrable _ (snd (fst u.2)) 0 x l)).
    rewrite (FTC_Riemann (c1_fun u) (c1_der u) 0 x _ (fun y _ _ => fst (fst u.2) y)).
    cring_paths.
  Qed.

  (** [x ↦ c + ∫₀ˣ f(clamp 0 1 t) dt], with derivative [f] on [[0, 1]]
      and constant off it. *)
  Definition c1_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (f : R -> R) (hf : forall x, continuity_pt f x) : C1ab 0 1.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    pose (g := fun t => f (clamp 0 1 t)).
    pose (hg := continuity_pt_clamped f 0 1 h01 (fun x _ _ => hf x)).
    refine ((fun x => c + primitive g hg 0 x, g); (((fun x => _), hg), (fun x p => _, fun x p => _))).
    - refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_plus (fun _ => c)
                (primitive g hg 0) x 0 (g x) (derivable_pt_lim_const c x)
                (derivable_pt_lim_primitive g hg 0 x))).
      exact (Rplus_0_l (g x)).
    - exact (ap f (clamp_below 0 1 x p @ (clamp_below 0 1 0 (Rle_refl 0))^)).
    - exact (ap f (clamp_above 0 1 x h01 p @ (clamp_above 0 1 (1 : R) h01 (Rle_refl (1 : R)))^)).
  Defined. (* data: the function and its derivative are read by h1_of_c1 *)

  Lemma h1_of_c1_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (f : R -> R) (hf : forall x, continuity_pt f x)
    : h1_of_c1 (c1_primitive c f hf) = (c, l2i_class f hf).
  Proof.
    apply path_prod'.
    - exact (ap (fun z => c + z) (primitive_a _ _ 0) @ Rplus_0_r c).
    - apply l2i_class_agree. intros x l r. exact (ap f (clamp_id 0 1 x l r)).
  Qed.

  (** * 2. Density *)

  (** Hunter and Nachtergaele's Theorem 10.22 for [k = 1], with [C¹] in
      place of [C^∞]. *)
  Theorem c1_dense_h1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : H1) (eps : R) (he : 0 < eps)
    : merely {u : C1ab 0 1 & inner_norm h1_inner (p - h1_of_c1 u) < eps}.
  Proof.
    destruct p as [c g].
    assert (he2 : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ Rlt_0_2)).
    pose proof (l2i_dense g (eps / 2) he2) as d.
    strip_truncations. destruct d as [f [hf [_ fn]]].
    refine (tr (c1_primitive c f hf; _)). rewrite h1_of_c1_primitive.
    assert (e : ((c, g) : H1) - (c, l2i_class f hf) = (0, g - l2i_class f hf)).
    { change ((c + - c, g - l2i_class f hf) = (0, g - l2i_class f hf)).
      apply path_prod'; [cring_paths | reflexivity]. }
    rewrite e.
    pose proof (h1_norm_le (0, g - l2i_class f hf)) as b. cbn [fst snd] in b.
    rewrite Rabs_R0 in b.
    assert (e2 : 2 * (eps / 2) = eps) by (cfield_paths; apply Rlt_neq; linarith).
    linarith.
  Qed.

End SobolevH1Dense.

(** * 3. Examples *)

Example h1_of_c1_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (u : C1ab 0 1)
  : fst (h1_of_c1 u) = c1_fun u 0
  := idpath.

Example c1_primitive_der `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (f : R -> R) (hf : forall x, continuity_pt f x) (x : R)
  : c1_der (c1_primitive c f hf) x = f (clamp 0 1 x)
  := idpath.
