(** Gauss's formula at every regular point:
    [Γ x = lim nˣ n! / (x (x + 1) ⋯ (x + n))] for every [x] other than
    [0, -1, -2, ...], with [Γ] the extension [gamma_all] of
    [Analysis/GammaNegative]. Artin's
    [Γₙ x = (1 / x) ((x + n + 1) / n) Γₙ (x + 1)] ([gauss_seq_pred])
    carries [Analysis/GaussFormula]'s limit on [(0, ∞)] to the left,
    one unit at a time ([gauss_formula_shift]).

    Original. E. Artin, The Gamma Function (transl. M. Butler, 1964),
    (2.7), p. 15, at every [x] where [Γ] is defined; the proof is
    Artin's, p. 15.

    Contents:
    1. Gauss's formula at every regular point

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Rpower GammaReal RisingProduct GaussFormula GammaNegative
  Sequences LimitAlgebra LimitOrder.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section GaussFormulaAll.


  (** * 1. Gauss's formula at every regular point *)


  (** Artin's [Γₙ x = (1 / x) ((x + n + 1) / n) Γₙ (x + 1)], p. 15. *)
  Lemma gauss_seq_pred (x : R) (h : gamma_regular x) (k : nat)
    : gauss_seq x (S k)
      = / x * (gauss_seq (x + 1) (S k) * ((x + INR (S k) + 1) / INR (S k))).
  Proof.
    pose proof (INR_S_pos k) as hN.
    unfold gauss_seq.
    rewrite (rising_shift x (S k)).
    change (rising (x + 1) (S (S k))) with (rising (x + 1) (S k) * (x + 1 + INR (S k))).
    rewrite (Rpower_plus x 1), (Rpower_1 _ hN).
    pose proof (rising_neq (x + 1) (gamma_regular_succ x h) (S k)) as hr.
    pose proof (gamma_regular_neq (x + 1) (gamma_regular_succ x h) (S k)) as hD.
    pose proof (gamma_regular_neq x h 0) as hx. cbn [INR] in hx. rewrite Rplus_0_r in hx.
    cfield_paths.
    repeat split; first [ exact hD | exact hr
                        | exact (Rlt_neq _ hN) | exact hx ].
  Qed.

  Lemma cv_ratio_inv (x : R)
    : Un_cv (fun k => (x + INR (S k) + 1) / INR (S k)) 1.
  Proof.
    refine (Un_cv_ext (fun k => 1 + (x + 1) * / INR (S k)) _ _ _ _).
    - intro k. pose proof (INR_S_pos k) as hN. cfield_paths. exact (Rlt_neq _ hN).
    - assert (e : (1 : R) = 1 + (x + 1) * 0) by cring_paths.
      refine (transport (Un_cv _) e^ _).
      exact (CV_plus (fun _ => 1) _ 1 _ (Un_cv_const 1) (CV_scal _ _ _ Un_cv_inv_INR)).
  Qed.

  Lemma gauss_formula_shift `{Funext} (m : nat)
    : forall x : R, gamma_regular x -> 0 < x + INR m -> Un_cv (gauss_seq x) (gamma_all x).
  Proof.
    induction m as [| m IH]; intros x h hm.
    - cbn [INR] in hm. assert (hx : 0 < x) by linarith.
      rewrite (gamma_all_pos x hx). exact (gauss_formula x hx).
    - pose proof (IH (x + 1) (gamma_regular_succ x h) ltac:(cbn [INR] in hm; linarith)) as c.
      rewrite (gamma_all_succ x h) in c.
      apply Un_cv_unshift_S.
      refine (Un_cv_ext _ _ _ (fun k => (gauss_seq_pred x h k)^) _).
      pose proof (gamma_regular_neq x h 0) as hx. cbn [INR] in hx. rewrite Rplus_0_r in hx.
      assert (e : gamma_all x = / x * (x * gamma_all x * 1))
        by (cfield_paths; exact hx).
      refine (transport (Un_cv _) e^ _).
      exact (CV_scal _ _ _ (CV_mult _ _ _ _ (Un_cv_shift_S _ _ c) (cv_ratio_inv x))).
  Qed.

  (** Artin's (2.7) at every regular point. *)
  Theorem gauss_formula_all `{Funext} (x : R) (h : gamma_regular x)
    : Un_cv (gauss_seq x) (gamma_all x).
  Proof. exact (gauss_formula_shift (gamma_index x) x h (gamma_index_pos x)). Qed.

End GaussFormulaAll.

End Classical.
