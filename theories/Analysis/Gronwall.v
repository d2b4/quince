(** Gronwall's inequality with constant coefficients: if [φ t ≤ α + β ∫ₐᵗ φ] on [[a, b]], with
    [β ≥ 0], then [φ t ≤ α e^{β (t - a)}] there.

    The integral is section 5's [primitive] of a continuous [φ]. Write [ψ t = α + β ∫ₐᵗ φ], so
    [ψ' = β φ ≤ β ψ]. Then [e^{-β t} ψ t] has derivative [e^{-β t} β (φ t - ψ t) ≤ 0], so it
    decreases from its value [e^{-β a} α] at [a] ([gronwall_weighted]), and
    [φ t ≤ ψ t ≤ α e^{β (t - a)}] ([gronwall]). The weight avoids dividing by [β], so [β = 0]
    needs no separate case. For an affine integrand, [ψ t ≤ α + ∫ₐᵗ (β ψ + γ)] with [β > 0]
    gives [ψ t ≤ α e^{β (t - a)} + (γ/β) (e^{β (t - a)} - 1)] the same way, with
    [α + β ∫ₐᵗ ψ + γ (t - a) + γ/β] in place of [α + β ∫ₐᵗ φ] ([gronwall_affine]).

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, (2.37) and
    (2.38), p. 43, with [γ = 0] (the constant case of Lemma 2.7 (Generalized Gronwall's
    inequality), p. 42, whose proof uses the weight [exp (- ∫ β)]) and for [β > 0]; Teschl's
    limit [α + γ t] for [β = 0] is not proved here.

    Contents:
    1. The weighted function decreases
    2. Gronwall's inequality
    3. An affine integrand

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Continuity Derivatives MeanValue Primitive
  ImproperExp.

Local Open Scope hierarchy_scope.

Section Gronwall.

  Context (phi : R -> R) (a b alpha beta : R) (beta0 : 0 ≤ beta).

  Local Notation psi cphi := (fun s => alpha + beta * primitive phi cphi a s).

  (** * 1. The weighted function decreases *)

  Lemma gronwall_weighted `{lem : ExcludedMiddle} `{ua : Univalence}
      (cphi : forall x, continuity_pt phi x)
      (h : forall t, a ≤ t -> t ≤ b -> phi t ≤ alpha + beta * primitive phi cphi a t)
      (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : exp_decay beta t * (psi cphi) t ≤ exp_decay beta a * alpha.
  Proof.
    pose (g' := fun s => exp_decay beta s * - (beta * 1) * (psi cphi) s
                         + exp_decay beta s * (0 + beta * phi s)).
    assert (hd : forall s, derivable_pt_lim (fun s => exp_decay beta s * (psi cphi) s) s (g' s)).
    { intro s.
      exact (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_exp_decay beta s)
               (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_const alpha s)
                  (derivable_pt_lim_scal beta _ s _ (derivable_pt_lim_primitive phi cphi a s)))). }
    assert (hn : forall s, a < s -> s < t -> 0 ≤ - g' s).
    { intros s s1 s2.
      pose proof (h s (Rlt_le_incl _ _ s1) (Rle_trans _ _ _ (Rlt_le_incl _ _ s2) t2)) as hs.
      assert (q : 0 ≤ exp_decay beta s * (beta * ((psi cphi) s - phi s))).
      { refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_pos _)) (Rmult_le_pos _ _ beta0 _)).
        cbn beta. linarith. }
      assert (e : - g' s = exp_decay beta s * (beta * ((psi cphi) s - phi s))).
      { unfold g'. cbn beta. cring_paths. }
      rewrite e. exact q. }
    pose proof (increasing_of_deriv_on (fun s => - (exp_decay beta s * (psi cphi) s)) (fun s => - g' s)
                  a t (fun s _ _ => derivable_pt_lim_opp _ s _ (hd s)) hn t1) as k.
    cbn beta in k. rewrite (primitive_a phi cphi a) in k.
    assert (e : alpha + beta * 0 = alpha) by cring_paths. rewrite e in k. linarith.
  Qed.

  (** * 2. Gronwall's inequality *)

  Theorem gronwall `{lem : ExcludedMiddle} `{ua : Univalence}
      (cphi : forall x, continuity_pt phi x)
      (h : forall t, a ≤ t -> t ≤ b -> phi t ≤ alpha + beta * primitive phi cphi a t)
      (t : R) (t1 : a ≤ t) (t2 : t ≤ b) : phi t ≤ alpha * exp (beta * (t - a)).
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (beta * t)))
                  (gronwall_weighted cphi h t t1 t2)) as w.
    assert (l : exp (beta * t) * (exp_decay beta t * (psi cphi) t)
                = (exp (beta * t) * exp (- (beta * t))) * (psi cphi) t).
    { unfold exp_decay. cring_paths. }
    rewrite (exp_mult_opp (beta * t)) in l.
    assert (r : exp (beta * t) * (exp_decay beta a * alpha)
                = alpha * exp (beta * t + - (beta * a))).
    { unfold exp_decay. rewrite exp_plus. cring_paths. }
    assert (r' : beta * t + - (beta * a) = beta * (t - a)) by cring_paths.
    rewrite r' in r. rewrite l, r in w.
    pose proof (h t t1 t2) as ht. cbn beta in w. linarith.
  Qed.

End Gronwall.

(** * 3. An affine integrand

    Teschl's (2.38) for [β > 0]: [ψ t ≤ α + ∫ₐᵗ (β ψ + γ)] gives
    [ψ t ≤ α e^{β (t - a)} + (γ/β) (e^{β (t - a)} - 1)]. With [c = γ/β], the function
    [e^{-β s} (α + β ∫ₐˢ ψ + γ (s - a) + c)] decreases on [[a, t]]. *)

Lemma gronwall_affine_weighted `{lem : ExcludedMiddle} `{ua : Univalence}
    (psi : R -> R) (cpsi : forall x, continuity_pt psi x) (a b alpha beta gamma c : R)
    (beta0 : 0 ≤ beta) (bc : beta * c = gamma)
    (h : forall t, a ≤ t -> t ≤ b
         -> psi t ≤ alpha + beta * primitive psi cpsi a t + gamma * (t - a))
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : exp_decay beta t * (alpha + beta * primitive psi cpsi a t + gamma * (t - a) + c)
    ≤ exp_decay beta a * (alpha + c).
Proof.
  pose (Q' := fun s => exp_decay beta s * - (beta * 1)
                         * (alpha + beta * primitive psi cpsi a s + gamma * (s - a) + c)
                       + exp_decay beta s * (0 + beta * psi s + gamma * (1 - 0) + 0)).
  assert (hd : forall s,
             derivable_pt_lim (fun s => exp_decay beta s
                                 * (alpha + beta * primitive psi cpsi a s + gamma * (s - a) + c))
               s (Q' s)).
  { intro s.
    exact (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_exp_decay beta s)
             (derivable_pt_lim_plus _ _ s _ _
                (derivable_pt_lim_plus _ _ s _ _
                   (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_const alpha s)
                      (derivable_pt_lim_scal beta _ s _ (derivable_pt_lim_primitive psi cpsi a s)))
                   (derivable_pt_lim_scal gamma _ s _
                      (derivable_pt_lim_minus _ _ s _ _ (derivable_pt_lim_id s)
                         (derivable_pt_lim_const a s))))
                (derivable_pt_lim_const c s))). }
  assert (hn : forall s, a < s -> s < t -> 0 ≤ - Q' s).
  { intros s s1 s2.
    pose proof (h s (Rlt_le_incl _ _ s1) (Rle_trans _ _ _ (Rlt_le_incl _ _ s2) t2)) as hs.
    assert (e : - Q' s = exp_decay beta s
                         * (beta * (alpha + beta * primitive psi cpsi a s + gamma * (s - a)
                                    - psi s))).
    { unfold Q'. rewrite <- bc. cring_paths. }
    rewrite e.
    refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_pos _)) (Rmult_le_pos _ _ beta0 _)).
    linarith. }
  pose proof (increasing_of_deriv_on _ (fun s => - Q' s) a t
                (fun s _ _ => derivable_pt_lim_opp _ s _ (hd s)) hn t1) as k.
  cbn beta in k. rewrite (primitive_a psi cpsi a) in k.
  assert (e : alpha + beta * 0 + gamma * (a - a) + c = alpha + c) by cring_paths.
  rewrite e in k. linarith.
Qed.

(** Teschl's (2.38) for [β > 0]. *)
Theorem gronwall_affine `{lem : ExcludedMiddle} `{ua : Univalence}
    (psi : R -> R) (cpsi : forall x, continuity_pt psi x) (a b alpha beta gamma : R)
    (beta0 : 0 < beta)
    (h : forall t, a ≤ t -> t ≤ b
         -> psi t ≤ alpha + beta * primitive psi cpsi a t + gamma * (t - a))
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : psi t ≤ alpha * exp (beta * (t - a)) + gamma / beta * (exp (beta * (t - a)) - 1).
Proof.
  assert (bc : beta * (gamma / beta) = gamma)
    by (cfield_paths; intro z; rewrite z in beta0; exact (Rlt_irrefl _ beta0)).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (beta * t)))
                (gronwall_affine_weighted psi cpsi a b alpha beta gamma (gamma / beta)
                   (Rlt_le_incl _ _ beta0) bc h t t1 t2)) as w.
  set (c := gamma / beta) in *.
  set (Y := alpha + beta * primitive psi cpsi a t + gamma * (t - a)) in *.
  assert (l : exp (beta * t) * (exp_decay beta t * (Y + c))
              = (exp (beta * t) * exp (- (beta * t))) * (Y + c)).
  { unfold exp_decay. cring_paths. }
  rewrite (exp_mult_opp (beta * t)) in l.
  assert (r : exp (beta * t) * (exp_decay beta a * (alpha + c))
              = (alpha + c) * exp (beta * t + - (beta * a))).
  { unfold exp_decay. rewrite exp_plus. cring_paths. }
  assert (r' : beta * t + - (beta * a) = beta * (t - a)) by cring_paths.
  rewrite r' in r. rewrite l, r in w.
  pose proof (h t t1 t2) as ht. fold Y in ht. linarith.
Qed.

(** With [γ = 0], (2.38) is [gronwall]'s bound. *)
Example gronwall_affine_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (psi : R -> R) (cpsi : forall x, continuity_pt psi x) (a b alpha beta : R) (beta0 : 0 < beta)
    (h : forall t, a ≤ t -> t ≤ b -> psi t ≤ alpha + beta * primitive psi cpsi a t + 0 * (t - a))
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : psi t ≤ alpha * exp (beta * (t - a)).
Proof.
  pose proof (gronwall_affine psi cpsi a b alpha beta 0 beta0 h t t1 t2) as k.
  assert (e : 0 / beta * (exp (beta * (t - a)) - 1) = 0)
    by (cfield_paths; intro z; rewrite z in beta0; exact (Rlt_irrefl _ beta0)).
  rewrite e in k. linarith.
Qed.

(** The case [α = 0]: [φ ≤ β ∫ₐᵗ φ] forces [φ ≤ 0] on [[a, b]]. *)
Example gronwall_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (phi : R -> R) (cphi : forall x, continuity_pt phi x)
  (a b beta : R) (beta0 : 0 ≤ beta)
  (h : forall t, a ≤ t -> t ≤ b -> phi t ≤ 0 + beta * primitive phi cphi a t)
  (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : phi t ≤ 0.
Proof.
  pose proof (gronwall phi a b 0 beta beta0 cphi h t t1 t2) as k.
  assert (e : 0 * exp (beta * (t - a)) = 0) by cring_paths. rewrite e in k. exact k.
Qed.
