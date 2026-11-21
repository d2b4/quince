(** The Poincaré inequality on [(0, 1)] and the Dirichlet inner product
    on [H¹₀(0, 1)]: for [p] in [PDE/SobolevH1]'s [H¹] with
    [h1_fun p 0 = 0], [‖h1_class p‖ ≤ ‖h1_der p‖] ([poincare_interval]),
    which is Hunter's (4.11) with [C = 1]. Hence on [PDE/SobolevH10]'s
    [H10] the Dirichlet form [⟨u', v'⟩] ([h10_dirichlet]) satisfies
    [⟨u', u'⟩ ≤ ⟨u, u⟩₁ ≤ 2 ⟨u', u'⟩] ([h10_norm_equiv]), is an inner
    product ([isinnerproduct_h10_dirichlet]) and makes [H10] a Hilbert
    space ([ishilbert_h10_dirichlet]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18): Theorem 4.9, (4.11), p. 98,
    [∫ u² ≤ C ∫ |Du|²] on [H¹₀(Ω)] for [Ω] bounded in one direction,
    with [C = a²] for [Ω] of width [a]; and Corollary 4.10, (4.12), p. 99,
    [H¹₀(Ω)] with [(u, v)₀ = ∫ Du · Dv] is a Hilbert space, with
    [‖u‖₀ ≤ ‖u‖₁ ≤ (C + 1)^(1/2) ‖u‖₀]. Here [Ω = (0, 1)], [a = 1], and
    the Poincaré inequality is proved under [u(0) = 0] alone, through
    [PDE/IndefiniteIntegralRiemann]'s bound [‖∫₀ˣ g‖ ≤ ‖g‖] rather than
    Hunter's density argument. The Dirichlet inner product is stated as
    an explicit argument, not an instance, since [H10] already has
    [h10_inner].

    Contents:
    1. The Poincaré inequality
    2. The Dirichlet inner product
    3. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import CompleteEquiv.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH1Complete.
From Quince.PDE Require Import SobolevH10.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Poincare.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).

  (** * 1. The Poincaré inequality *)

  Theorem poincare_interval `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
      (h0 : h1_fun p 0 = 0)
    : N (h1_class p) ≤ N (h1_der p).
  Proof.
    destruct p as [c g].
    assert (c0 : c = 0).
    { refine (_ @ h0). unfold h1_fun. cbn [fst snd]. rewrite (lint_left g 0 (Rle_refl _)).
      cring_paths. }
    destruct c0^.
    pose proof (isleftmodule_l2 mu).
    assert (e : h1_class (0, g) = lint_l2 g).
    { change (scalar 0 l2i_one + lint_l2 g = lint_l2 g).
      rewrite scalar_zero_l. exact (monoid_unit_l _). }
    rewrite e. exact (lint_l2_norm g).
  Qed.

  (** Hunter's (4.11), squared, with [C = 1]. *)
  Corollary poincare_interval_sq `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
      (h0 : h1_fun p 0 = 0)
    : l2_qinner mu (h1_class p) (h1_class p) ≤ l2_qinner mu (h1_der p) (h1_der p).
  Proof.
    pose proof (isinnerproduct_l2 mu).
    rewrite <- (inner_norm_square (l2_qinner mu) (h1_class p)),
      <- (inner_norm_square (l2_qinner mu) (h1_der p)).
    pose proof (poincare_interval p h0) as k.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_class p)) as a.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_der p)) as b.
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ a k) (Rmult_le_compat_r _ _ _ b k)).
  Qed.

  (** * 2. The Dirichlet inner product *)

  Definition h10_dirichlet `{lem : ExcludedMiddle} `{ua : Univalence} (u v : H10) : R
    := l2_qinner mu (h1_der u.1) (h1_der v.1).

  Theorem h10_norm_equiv `{lem : ExcludedMiddle} `{ua : Univalence} (u : H10)
    : (h10_dirichlet u u ≤ h10_inner u u) * (h10_inner u u ≤ 2 * h10_dirichlet u u).
  Proof.
    destruct u as [p [z0 z1]].
    pose proof (poincare_interval_sq p z0) as k.
    pose proof (isinnerproduct_l2 mu).
    pose proof (inner_self_nonneg (l2_qinner mu) (h1_class p)) as a.
    change (h10_dirichlet (p; (z0, z1)) (p; (z0, z1))) with (l2_qinner mu (h1_der p) (h1_der p)).
    change (h10_inner (p; (z0, z1)) (p; (z0, z1)))
      with (l2_qinner mu (h1_class p) (h1_class p) + l2_qinner mu (h1_der p) (h1_der p)).
    split; linarith.
  Qed.

  Lemma isinnerproduct_h10_dirichlet `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsInnerProduct H10 h10_dirichlet.
  Proof.
    pose proof (isinnerproduct_l2 mu) as hl.
    pose proof (hilbert_inner (IsHilbert := ishilbert_h10)) as hh.
    split.
    - exact _.
    - intros u v. exact (inner_sym (l2_qinner mu) (h1_der u.1) (h1_der v.1)).
    - intros u v w. exact (inner_plus_l (l2_qinner mu) (h1_der u.1) (h1_der v.1) (h1_der w.1)).
    - intros r u v. exact (inner_scalar_l (l2_qinner mu) r (h1_der u.1) (h1_der v.1)).
    - intros u. exact (inner_self_nonneg (l2_qinner mu) (h1_der u.1)).
    - intros u z. apply (inner_self_zero h10_inner).
      pose proof (snd (h10_norm_equiv u)) as k.
      pose proof (inner_self_nonneg h10_inner u) as a.
      apply Rle_antisym; [| exact a]. rewrite z in k. linarith.
  Qed.

  Theorem ishilbert_h10_dirichlet `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsHilbert H10 h10_dirichlet.
  Proof.
    pose proof isinnerproduct_h10_dirichlet as hd.
    pose proof (hilbert_inner (IsHilbert := ishilbert_h10)) as hh.
    split; [exact hd |].
    refine (iscomplete_equiv_inner h10_inner h10_dirichlet 2 1 Rlt_0_2 Rlt_0_1
              (fun v => _) (fun v => _) (hilbert_complete (IsHilbert := ishilbert_h10))).
    - pose proof (h10_norm_equiv v) as [a b].
      pose proof (inner_norm_nonneg h10_dirichlet v) as n0.
      apply le_of_square_le; [linarith |].
      rewrite (inner_norm_square h10_inner).
      assert (e : 2 * inner_norm h10_dirichlet v * (2 * inner_norm h10_dirichlet v)
                  = 4 * (inner_norm h10_dirichlet v * inner_norm h10_dirichlet v)) by cring_paths.
      rewrite e, (inner_norm_square h10_dirichlet).
      pose proof (inner_self_nonneg h10_dirichlet v). linarith.
    - pose proof (h10_norm_equiv v) as [a b].
      rewrite (Rmult_1_l _).
      unfold inner_norm, ip_norm. exact (sqrt_le_mono _ _ (inner_self_nonneg h10_dirichlet v) a).
  Qed.

End Poincare.

(** * 3. Examples *)

Example h10_dirichlet_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (u v : H10)
  : h10_dirichlet u v = l2_qinner (interval_measure 0 1) (snd u.1) (snd v.1)
  := idpath.
