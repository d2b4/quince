(** The integral of a uniform limit: if integrable [fn] converge uniformly to an
    integrable [f] on [[a, b]], their integrals converge to that of [f]
    ([RiemannInt_cvu]).

    Original. The integral of the difference is at most [eps (b - a)], by
    IntegralLinear's bounds. The limit's integrability is a hypothesis, not a
    conclusion.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Integral IntegralLinear ParamContinuity
  UniformConvergence.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Lemma RiemannInt_cvu (fn : nat -> R -> R) (f : R -> R) (a b : R) (hab : a ≤ b)
  (h : cvu fn f a b) (pn : forall n, Riemann_integrable (fn n) a b)
  (pf : Riemann_integrable f a b)
  : Un_cv (fun n => RiemannInt (fn n) a b (pn n)) (RiemannInt f a b pf).
Proof.
  intros eps he.
  assert (PL : 0 < b - a + 1) by (pose proof Rlt_0_1; linarith).
  assert (pe : 0 < eps / (b - a + 1)) by exact (Rdiv_pos _ _ he PL).
  refine (Trunc_rec _ (h _ pe)). intros [N HN]. apply tr. exists N. intros n Hn.
  pose proof (Riemann_integrable_minus (fn n) f a b (pn n) pf) as pm.
  pose proof (RiemannInt_minus _ _ a b (pn n) pf pm) as eM.
  assert (B : forall y, a ≤ y -> y ≤ b
    -> prod (- (eps / (b - a + 1)) ≤ fn n y - f y) (fn n y - f y ≤ eps / (b - a + 1))).
  { intros y y1 y2. pose proof (HN n y Hn y1 y2) as D. unfold Rdist in D.
    pose proof (Rle_abs (fn n y - f y)) as A1.
    pose proof (Rle_abs (- (fn n y - f y))) as A2.
    rewrite Rabs_Ropp in A2.
    split; linarith. }
  destruct (RiemannInt_bounds _ a b (- (eps / (b - a + 1))) (eps / (b - a + 1)) pm
              (fun y y1 y2 => fst (B y y1 y2)) (fun y y1 y2 => snd (B y y1 y2))) as [L1 L2].
  unfold Rdist. rewrite <- eM.
  assert (L3 : - (eps / (b - a + 1) * (b - a)) ≤ RiemannInt _ a b pm).
  { refine (Rle_rewrite_l _ L1). cring_paths. }
  pose proof (Rabs_le _ _ L3 L2) as K.
  refine (Rle_lt_trans _ _ _ K _).
  assert (Lt : b - a < b - a + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_lt_compat_l _ _ _ pe Lt) as Q.
  assert (e : eps / (b - a + 1) * (b - a + 1) = eps) by cfield_lra.
  rewrite e in Q. exact Q.
Qed.

Example RiemannInt_cvu_const (f : R -> R) (a b : R) (hab : a ≤ b)
  (pf : Riemann_integrable f a b)
  : Un_cv (fun _ => RiemannInt f a b pf) (RiemannInt f a b pf).
Proof.
  exact (RiemannInt_cvu (fun _ => f) f a b hab (cvu_const f a b) (fun _ => pf) pf).
Qed.

End Classical.
