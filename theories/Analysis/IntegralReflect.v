(** Reflection in Riemann integrals: for [f] continuous everywhere and
    [a < b], [∫ₐᵇ f (1 - t) dt = ∫_{1-b}^{1-a} f]
    ([riemann_reflect_continuous]), by IntegrationRules' substitution
    with [φ t = 1 - t], [φ' = -1].

    Original.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives Integral IntegralContinuous
  IntegralLinear Primitive IntegrationRules.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** The substitution [t ↦ 1 - t] for an everywhere continuous [f]. *)
Lemma riemann_reflect_continuous (f : R -> R)
  (hc : forall x, continuity_pt f x) (a b : R) (ab : a < b)
  (p : Riemann_integrable (fun t => f (1 - t)) a b) (q : Riemann_integrable f (1 - b) (1 - a))
  : RiemannInt (fun t => f (1 - t)) a b p = RiemannInt f (1 - b) (1 - a) q.
Proof.
  assert (hd : forall t, a ≤ t -> t ≤ b -> derivable_pt_lim (fun t => 1 - t) t (0 - 1))
    by (intros t _ _; exact (derivable_pt_lim_minus _ idmap t 0 1 (derivable_pt_lim_const 1 t)
                               (derivable_pt_lim_id t))).
  pose proof (fun t => continuity_pt_comp (fun t => 1 - t) f t
                         (continuity_pt_minus _ _ t (continuity_pt_const 1 t) (continuity_pt_id t))
                         (hc _)) as cr.
  pose proof (Rlt_le_incl _ _ ab) as ab'.
  pose (pm := continuity_implies_RiemannInt (fun t => f (1 - t) * (0 - 1)) a b ab'
                (fun t _ _ => continuity_pt_mult _ _ t (cr t) (continuity_pt_const _ t))).
  pose (pn := continuity_implies_RiemannInt (fun t => - f (1 - t)) a b ab'
                (fun t _ _ => continuity_pt_opp _ t (cr t))).
  pose proof (RiemannInt_substitution f hc (fun t => 1 - t) (fun _ => 0 - 1) a b hd pm) as e.
  cbn beta in e.
  rewrite (primitive_lt f hc (1 - a) (1 - b) ltac:(linarith) q),
    (RiemannInt_ext _ (fun t => - f (1 - t)) a b pm pn (fun t => ltac:(cbv beta; cring_paths))),
    (RiemannInt_opp _ a b p pn) in e.
  linarith.
Qed.

End Classical.
