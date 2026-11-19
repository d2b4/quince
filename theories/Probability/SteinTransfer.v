(** Stein's method from the step to the bound. For a random variable
    [W] with [E |W|] finite, a bounded [h] with a derivative bounded by
    [H₁], and [c] the expectation of [h] under the standard normal law,
    a bound [K] on [|E g' (W) - E [W g (W)]|] over every [g] with the
    bounds SteinSolution proves for the Stein solution
    ([|g| ≤ 2 (H + |c|)], [|g'| ≤ 3 (H + |c|)],
    [|g''| ≤ 3 (2 (H + |c|) + H₁)]) is a bound on [|E h (W) - c|]
    ([stein_transfer]), since the solution has
    [g' (w) - w g (w) = h (w) - c].

    Original, following Ross, Fundamentals of Stein's method,
    Probability Surveys 8 (2011), arXiv 1109.1880v1, Theorem 3.1
    (page 10), which states the reduction for the Wasserstein distance;
    here it is for one test function [h], bounded as well as with a
    bounded derivative, and the bounds on [g] are SteinSolution's, not
    Ross's class [‖f‖, ‖f''‖ ≤ 2], [‖f'‖ ≤ √(2/π)].

    Contents:
    1. From the step to the bound

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Analysis Require Import Continuity Derivatives.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Density NormalDensity
  SteinSolution.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Transfer.

  Context {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 1. From the step to the bound *)

  (** A bound on [|E g' (W) - E [W g (W)]|] for every [g] with the
      Stein solution's bounds bounds [|E h (W) - c|]. *)
  Theorem stein_transfer (W : X -> R) `{!IsMeasurableMap W} `{!IsIntegrable (pmeasure P) W}
    (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c) (K : R)
    (st : forall g g1 g2 : R -> R,
          (forall w, derivable_pt_lim g w (g1 w)) -> (forall w, derivable_pt_lim g1 w (g2 w)) ->
          (forall w, Rabs (g w) ≤ 2 * (Hb + Rabs c)) -> (forall w, Rabs (g1 w) ≤ 3 * (Hb + Rabs c)) ->
          (forall w, Rabs (g2 w) ≤ 3 * (2 * (Hb + Rabs c) + Hd)) ->
          Rabs (expectation P (fun x => g1 (W x)) - expectation P (fun x => W x * g (W x))) ≤ K)
    : Rabs (expectation P (fun x => h (W x)) - c) ≤ K.
  Proof.
    pose proof (fun x => derivable_continuous_pt _ x _ (hd x)) as hcont.
    destruct (stein_solution h hcont Hb hb c hN h' hd Hd hb1) as [g [[d0 d1] [[b0 b1] b2]]].
    pose proof (st g _ _ d0 d1 b0 b1 b2) as stg.
    assert (B0p : 0 ≤ 2 * (Hb + Rabs c)) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
    pose proof (fun w => derivable_continuous_pt _ w _ (d0 w)) as cg.
    pose proof (measurable_real_continuous W g (IsContinuous0 := iscontinuous_of_pt g cg)).
    pose proof (measurable_real_continuous W h (IsContinuous0 := iscontinuous_of_pt h hcont)).
    pose proof (integrable_bounded P _ Hb (fun x => hb (W x))) as ihW.
    (* [|W g (W)| ≤ |g| |W|], so [W g (W)] is integrable. *)
    pose proof (integrable_abs (pmeasure P) W).
    pose proof (integrable_scal (pmeasure P) (2 * (Hb + Rabs c)) (fun x => Rabs (W x))) as idom.
    assert (iWg : IsIntegrable (pmeasure P) (fun x => W x * g (W x))).
    { refine (integrable_dominated (pmeasure P) _ _ (IsIntegrable0 := idom) _).
      intro x. rewrite Rabs_mult, (Rabs_mult (2 * _)), (Rabs_pos_eq (2 * _) B0p), Rabs_Rabsolu.
      rewrite (Rmult_comm (2 * _)). exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (b0 _)). }
    pose proof (integrable_const P (- c)) as ic.
    pose proof (integrable_plus (pmeasure P) _ _ (IsIntegrable0 := ihW) (IsIntegrable1 := ic)) as ihc.
    (* [E g' (W) = E [W g (W)] + E h (W) - c] for the Stein solution [g]. *)
    assert (e : expectation P (fun x => stein_d1 h c g (W x))
                = expectation P (fun x => W x * g (W x)) + (expectation P (fun x => h (W x)) - c)).
    { unfold stein_d1.
      rewrite (expectation_plus P _ _ (IsIntegrable0 := iWg) (IsIntegrable1 := ihc)).
      rewrite (expectation_plus P _ _ (IsIntegrable0 := ihW) (IsIntegrable1 := ic)),
        expectation_const.
      1: reflexivity. exact _. }
    rewrite e in stg.
    assert (e2 : expectation P (fun x => W x * g (W x)) + (expectation P (fun x => h (W x)) - c)
                 - expectation P (fun x => W x * g (W x))
                 = expectation P (fun x => h (W x)) - c) by cring_paths.
    rewrite e2 in stg. exact stg.
  Qed.

End Transfer.

End Classical.
