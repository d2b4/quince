(** [H¹₀(0, 1)]: the points of [PDE/SobolevH1]'s [H¹] whose continuous
    representative vanishes at [0] and at [1] ([h1_zero]), that is
    [c = 0] and [⟨g, 1⟩ = 0] for [(c, g)] ([h1_zero_iff]). Evaluation at
    a point is a bounded linear functional ([isbounded_h1_eval]), so
    [h1_zero] is a closed submodule and [H10] with [H¹]'s inner product
    is a Hilbert space ([ishilbert_h10]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), Example 4.8, p. 97, which
    states [H¹₀(0, 1) = {u ∈ H¹(0, 1) : u(0) = 0, u(1) = 0}] by the trace
    theorem; this file takes that description as the definition. Hunter
    defines [H¹₀(Ω)] elsewhere as a closure of test functions; that the
    two agree is not proved here.

    Contents:
    1. Evaluation at a point
    2. The submodule [h1_zero]
    3. The Hilbert space [H10]
    4. Examples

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
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import MetricClosed.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import LinearFunctional.
From Quince.Topology Require Import HilbertSubmodule.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH1Complete.
From Quince.PDE Require Import SobolevH1Embedding.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SobolevH10.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. Evaluation at a point *)

  Definition h1_eval `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (p : H1) : R
    := h1_fun p x.

  Global Instance ismodulehom_h1_eval `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : IsModuleHom (R := R) (h1_eval x).
  Proof.
    split.
    - intros p q. exact (h1_fun_plus p q x).
    - intros a p. exact (h1_fun_scalar a p x).
  Qed.

  Lemma isbounded_h1_eval `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : IsBounded h1_inner (h1_eval x).
  Proof.
    refine (tr (3; (_, fun p => h1_sup_bound p x))). linarith.
  Qed.

  (** * 2. The submodule [h1_zero] *)

  Definition h1_zero `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) : HProp
    := Build_HProp (kernel_hprop (h1_eval 0) p * kernel_hprop (h1_eval 1) p).

  Global Instance issubmodule_h1_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsSubmodule (R := R) h1_zero.
  Proof.
    exact (issubmodule_intersection (kernel_hprop (h1_eval 0)) (kernel_hprop (h1_eval 1))).
  Qed.

  Lemma closed_h1_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : closed (H0 := open_metric (inner_dist h1_inner)) h1_zero.
  Proof.
    exact (closed_and (inner_dist h1_inner) _ _
             (closed_kernel h1_inner (h1_eval 0) (isbounded_h1_eval 0))
             (closed_kernel h1_inner (h1_eval 1) (isbounded_h1_eval 1))).
  Qed.

  Lemma h1_zero_iff `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (g : Lp mu 2)
    : h1_zero (c, g) <-> (c = 0) * (l2_qinner mu g l2i_one = 0).
  Proof.
    assert (e0 : h1_eval 0 (c, g) = c).
    { unfold h1_eval, h1_fun. cbn [fst snd]. rewrite (lint_left g 0 (Rle_refl _)). cring_paths. }
    assert (e1 : h1_eval 1 (c, g) = c + l2_qinner mu g l2i_one).
    { unfold h1_eval, h1_fun. cbn [fst snd]. rewrite (lint_right g 1 (Rle_refl _)). reflexivity. }
    change ((h1_eval 0 (c, g) = 0) * (h1_eval 1 (c, g) = 0)
            <-> (c = 0) * (l2_qinner mu g l2i_one = 0)).
    rewrite e0, e1. split.
    - intros [a b]. refine (a, _). rewrite a in b. refine (_ @ b). cring_paths.
    - intros [a b]. refine (a, _). rewrite a, b. cring_paths.
  Qed.

  (** * 3. The Hilbert space [H10] *)

  Definition H10 `{lem : ExcludedMiddle} `{ua : Univalence} : Type := submodule_carrier h1_zero.

  Definition h10_inner `{lem : ExcludedMiddle} `{ua : Univalence} : H10 -> H10 -> R
    := sub_inner h1_inner h1_zero.

  Theorem ishilbert_h10 `{lem : ExcludedMiddle} `{ua : Univalence} : IsHilbert H10 h10_inner.
  Proof.
    exact (ishilbert_submodule h1_inner h1_zero closed_h1_zero (IsHilbert0 := ishilbert_h1)).
  Qed.

End SobolevH10.

(** * 4. Examples *)

Example h1_eval_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (x : R) (p : H1)
  : h1_eval x p = fst p + lint (snd p) x
  := idpath.

Example h1_zero_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (p : H1)
  : h1_zero p = Build_HProp ((h1_fun p 0 = 0) * (h1_fun p 1 = 0))
  := idpath.

(** [0] is in [H10]. *)
Example h1_zero_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  : h1_zero (0, 0)
  := snd (h1_zero_iff 0 0) (idpath, inner_zero_l _ _).

Example h10_inner_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (u v : H10)
  : h10_inner u v = h1_inner u.1 v.1
  := idpath.
