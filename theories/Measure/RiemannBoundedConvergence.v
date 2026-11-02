(** Bounded convergence for Riemann integrals: if continuous functions
    [fₙ] on [R], all bounded by [B], converge pointwise to a continuous
    [g], then [∫_a^b fₙ → ∫_a^b g] ([riemann_bounded_convergence]). Each
    Riemann integral is the Lebesgue integral of the function on
    [[a, b)] (LebesgueContinuous), and those converge by dominated
    convergence, with [B] on [[a, b)] as the bound.

    Original; Folland, *Real Analysis*, section 2.3 (Theorem 2.24, the
    dominated convergence theorem) and section 2.4 (Theorem 2.28 a), for
    the statements it combines.

    Contents:
    1. Bounded convergence

    Layer: Measure.
    Dependencies: DominatedConvergence, LebesgueContinuous,
    LebesgueRiemann, LebesgueIntervals, LebesgueBorel, IndicatorReal,
    Integrable, MeasurableReal, Borel, SigmaAlgebra, MeasurableMap;
    Analysis LimitAlgebra, Sequences, Continuity, IntegralContinuous,
    Integral; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    Projective; HoTT
    Basics, Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Integral IntegralContinuous.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel LebesgueBorel MeasurableReal
  Integrable IndicatorReal LebesgueIntervals LebesgueRiemann LebesgueContinuous
  DominatedConvergence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Bounded convergence *)

Section BoundedConvergence.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Theorem riemann_bounded_convergence (f : nat -> R -> R) (g : R -> R)
    (cf : forall n x, continuity_pt (f n) x) (cg : forall x, continuity_pt g x)
    (B : R) (hb : forall n x, Rabs (f n x) ≤ B) (hl : forall x, Un_cv (fun n => f n x) (g x))
    (a b : R) (hab : a ≤ b)
    (pf : forall n, Riemann_integrable (f n) a b) (pg : Riemann_integrable g a b)
    : Un_cv (fun n => RiemannInt (f n) a b (pf n)) (RiemannInt g a b pg).
  Proof.
    assert (e : (fun n => RiemannInt (f n) a b (pf n))
                = (fun n => integral lebesgue (piece (f n) a b))).
    { apply path_forall; intro n.
      rewrite (RiemannInt_P_indep _ _ _ _
                 (continuity_implies_RiemannInt (f n) a b hab (fun x _ _ => cf n x))).
      exact (lebesgue_riemann_continuous (f n) (cf n) a b hab). }
    rewrite e,
      (RiemannInt_P_indep _ _ _ _ (continuity_implies_RiemannInt g a b hab (fun x _ _ => cg x))),
      (lebesgue_riemann_continuous g cg a b hab).
    pose proof (measurable_rind (ico a b) (measurable_ico a b)).
    pose proof (fun n => @borel_continuous_R _ (f n) (iscontinuous_of_pt (f n) (cf n))) as mf.
    assert (mu : forall n, IsMeasurableMap (piece (f n) a b)).
    { intro n. pose proof (mf n). unfold piece. exact _. }
    pose proof (integrable_piece (fun _ => B) (IsMeasurableMap0 := measurable_real_const B)
                  (fun c d _ => tr (Rabs B; fun _ _ _ => Rle_refl _)) a b) as ib.
    refine (dominated_convergence lebesgue (fun n => piece (f n) a b) mu (piece g a b) _
              (piece (fun _ => B) a b) _).
    - intro x. unfold piece. exact (CV_scal _ _ _ (hl x)).
    - intros n x. unfold piece. rewrite Rabs_mult, (Rabs_right _ (rind_nonneg _ x)).
      exact (Rmult_le_compat_l _ _ _ (rind_nonneg _ x) (hb n x)).
  Qed.

End BoundedConvergence.
