(** Classical and weak solutions of [−u'' = f], [u(0) = u(1) = 0], on
    [(0, 1)] for [f] continuous. The weak solution of PDE/DirichletWeak is
    a classical one: on [(0, 1)] it has a derivative [u'], and [u'] has
    the derivative [−f], while [u(0) = u(1) = 0] and [u] is continuous
    (PDE/SobolevH1's [continuity_pt_h1_fun]) ([dirichlet_classical]).
    Conversely a [U] with derivative [U'], where [U'] has derivative [−f],
    and [U(0) = U(1) = 0], agrees on [[0, 1]] with a weak solution
    ([classical_is_weak]), which is unique.

    Written here, following J. van Neerven, *Functional Analysis*,
    arXiv 2112.11166v8, p. 410: for [f ∈ C(D̄)] a classical solution is a
    [u ∈ C²(D) ∩ C(D̄)] with [−Δu = f] on [D] and [u = 0] on [∂D]; here
    [D = (0, 1)]. [classical_is_weak] asks more than van Neerven's
    classical solution: [U] and [U'] differentiable at every real number,
    [f] continuous on [R], so that the fundamental theorem of calculus
    applies on [[0, 1]]. J. K. Hunter and B. Nachtergaele, *Applied
    Analysis* (World Scientific, 2001), p. 258, state the existence of a
    unique [u ∈ C²([0, 1])] for [f ∈ C([0, 1])] when the homogeneous
    problem has only the zero solution. Pages rendered and read.

    Contents:
    1. Weak solutions are classical
    2. Classical solutions are weak

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import FTC.
From Quince.Algebra Require Import Module.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import IntegrationByParts.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH10.
From Quince.PDE Require Import DirichletWeak.
From Quince.PDE Require Import DirichletRegular.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DirichletClassical.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** [m · 1 − ∫₀ˣ g] is the class of [t ↦ m − ∫₀ᵗ g]. *)
  Lemma l2i_class_affine_lint `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : R) (g : Lp mu 2)
    : scalar m l2i_one - lint_l2 g
      = l2i_class (fun t => m - lint g t)
          (fun t => continuity_pt_minus _ _ t (continuity_pt_const m t) (continuity_pt_lint g t)).
  Proof. apply lp_class_eq. refine (ae_of_all mu _ (fun t => _)). cbn. cring_paths. Qed.

  (** * 1. Weak solutions are classical *)

  (** For [f] continuous the weak solution [u] has, on [(0, 1)], a
      derivative [u'] with derivative [−f]; and [u(0) = u(1) = 0]. *)
  Theorem dirichlet_classical `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi : R -> R) (hphi : forall x, continuity_pt phi x)
      (u : H10) (h : IsWeakSolution (l2i_class phi hphi) u)
    : {du : R -> R
       & ((forall x, 0 < x -> x < 1 -> derivable_pt_lim (h1_fun u.1) x (du x))
          * (forall x, 0 < x -> x < 1 -> derivable_pt_lim du x (- phi x))
          * (h1_fun u.1 0 = 0) * (h1_fun u.1 1 = 0))%type}.
  Proof.
    set (F := l2i_class phi hphi).
    set (m := l2_qinner mu (lint_l2 F) l2i_one).
    pose proof (dirichlet_weak_derivative F u h) as e.
    destruct u as [[c g] hu]. destruct (fst (h1_zero_iff c g) hu) as [c0 _].
    change (g = scalar m l2i_one - lint_l2 F) in e.
    rewrite l2i_class_affine_lint in e.
    refine (fun t => m - lint F t; (_, _, fst hu, snd hu)).
    - intros x l r. change (derivable_pt_lim (fun y => c + lint g y) x (m - lint F x)).
      rewrite c0, e.
      refine (derivable_pt_lim_ext _ _ x _ _ (derivable_lint (fun t => m - lint F t)
                (fun t => continuity_pt_minus _ _ t (continuity_pt_const m t) (continuity_pt_lint F t))
                x l r)).
      intros y. cring_paths.
    - intros x l r.
      assert (q : 0 - phi x = - phi x) by cring_paths. rewrite <- q.
      exact (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_const m x)
               (derivable_lint phi hphi x l r)).
  Qed.

  (** * 2. Classical solutions are weak *)

  (** [U(0) = U(1) = 0], [U' = u'], [U'' = −f]: then [(0, [U'])] is a weak
      solution, equal to [U] on [[0, 1]]. *)
  Theorem classical_is_weak `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi : R -> R) (hphi : forall x, continuity_pt phi x) (U dU : R -> R)
      (hU : forall x, derivable_pt_lim U x (dU x)) (hdU : forall x, derivable_pt_lim dU x (- phi x))
      (z0 : U 0 = 0) (z1 : U 1 = 0)
    : {u : H10 & (IsWeakSolution (l2i_class phi hphi) u
                  * (forall x, 0 ≤ x -> x ≤ 1 -> h1_fun u.1 x = U x))%type}.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    set (F := l2i_class phi hphi).
    assert (cdU : forall x, continuity_pt dU x)
      by (intros x; exact (derivable_continuous_pt _ x _ (hdU x))).
    set (G := l2i_class dU cdU).
    assert (ftc : forall x, 0 ≤ x -> x ≤ 1 -> lint G x = U x).
    { intros x l r. rewrite (lint_riemann dU cdU x l r (cont_integrable dU cdU 0 x l)).
      rewrite (FTC_Riemann U dU 0 x _ (fun t _ _ => hU t)), z0. cring_paths. }
    assert (hz : h1_zero (0, G)).
    { apply (snd (h1_zero_iff _ _)). refine (idpath, _).
      exact ((lint_right G 1 (Rle_refl _))^ @ ftc _ h01 (Rle_refl _) @ z1). }
    refine (((0, G); hz); (_, fun x l r => _)).
    - refine (isweaksolution_of_der F ((0, G); hz) (dU 0) _).
      change (G = scalar (dU 0) l2i_one - lint_l2 F). rewrite l2i_class_affine_lint.
      apply l2i_class_agree. intros t l r.
      assert (d : forall s, derivable_pt_lim (fun y => - dU y) s (phi s)).
      { intros s. assert (q : - - phi s = phi s) by cring_paths. rewrite <- q.
        exact (derivable_pt_lim_opp _ s _ (hdU s)). }
      rewrite (lint_riemann phi hphi t l r (cont_integrable phi hphi 0 t l)).
      rewrite (FTC_Riemann (fun y => - dU y) phi 0 t _ (fun s _ _ => d s)). cring_paths.
    - change (0 + lint G x = U x). rewrite (ftc x l r). cring_paths.
  Qed.

End DirichletClassical.
