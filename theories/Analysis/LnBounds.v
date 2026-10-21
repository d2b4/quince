(** Two bounds on [ln (1 + t)] for [t ≥ 0], a rational one below and
    the cubic Taylor polynomial above:
    [2 t / (2 + t) ≤ ln (1 + t) ≤ t - t² / 2 + t³ / 3].
    Each is the sign of a derivative on [[0, t]]: [ln (1 + x) + 4 / (2 + x)]
    has derivative [x² / ((1 + x) (2 + x)²)] and
    [x - x² / 2 + x³ / 3 - ln (1 + x)] has derivative [x³ / (1 + x)],
    both non-negative for [x ≥ 0], and both functions vanish (up to the
    constant [2]) at [0]. At [t = 1 / n] they bound the steps of the
    Stirling sequence ([Analysis/StirlingSequence]).

    Original; textbook inequalities, proved fresh.

    Contents:
    1. The derivatives
    2. The two bounds

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities; Analysis
    Exp, Ln, Continuity, Derivatives, ChainRule, LnDerivative,
    Reciprocal, ExtremeValue, MeanValue; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, OrderedRing, Field; HoTT Basics,
    Types, Truncations, ExcludedMiddle; Stdlib Setoid, Morphisms, Ring,
    Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Field.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import Exp Ln Continuity Derivatives ChainRule LnDerivative
  Reciprocal ExtremeValue MeanValue.
From Quince.Numbers Require Import Linarith.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The derivatives *)

Definition ln_lower_gap (x : R) : R := ln (1 + x) + 4 * / (2 + x).

Definition ln_upper_gap (x : R) : R := x - x * x / 2 + x * x * x / 3 - ln (1 + x).

Example ln_lower_gap_0 : ln_lower_gap 0 = 2.
Proof.
  unfold ln_lower_gap. rewrite Rplus_0_r, ln_1. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Example ln_upper_gap_0 : ln_upper_gap 0 = 0.
Proof.
  unfold ln_upper_gap. rewrite Rplus_0_r, ln_1. assert (h3 : (0 : R) < 3) by linarith.
  field_paths. split; [exact (Rlt_Req_neq' _ h3) | exact (Rlt_Req_neq' _ Rlt_0_2)].
Qed.

Lemma derivable_ln_lower_gap (x : R) (hx : 0 ≤ x)
  : derivable_pt_lim ln_lower_gap x (x * x * / ((1 + x) * ((2 + x) * (2 + x)))).
Proof.
  assert (h1 : 0 < 1 + x) by linarith.
  assert (h2 : 0 < 2 + x) by linarith.
  assert (d0 : forall c, derivable_pt_lim (fun y => c + y) x (0 + 1))
    by (intro c; exact (derivable_pt_lim_plus _ _ x _ _ (derivable_pt_lim_const c x)
                          (derivable_pt_lim_id x))).
  pose proof (derivable_pt_lim_ln_comp (fun y => 1 + y) x _ h1 (d0 1)) as dl.
  pose proof (derivable_pt_lim_inv (fun y => 2 + y) x _
    (fun p => Rlt_not_le _ _ h2 (transport (fun w => w ≤ 0) p^ (Rle_refl 0))) (d0 2)) as di.
  pose proof (derivable_pt_lim_plus _ _ x _ _ dl (derivable_pt_lim_scal 4 _ x _ di)) as d.
  refine (transport (derivable_pt_lim ln_lower_gap x) _ d).
  field_paths. split; [exact (Rlt_Req_neq' _ h2) | exact (Rlt_Req_neq' _ h1)].
Qed.

Lemma derivable_ln_upper_gap (x : R) (hx : 0 ≤ x)
  : derivable_pt_lim ln_upper_gap x (x * x * x * / (1 + x)).
Proof.
  assert (h1 : 0 < 1 + x) by linarith.
  assert (h3 : (0 : R) < 3) by linarith.
  pose proof (derivable_pt_lim_id x) as di.
  pose proof (derivable_pt_lim_mult _ _ x _ _ di di) as d2.
  pose proof (derivable_pt_lim_mult _ _ x _ _ d2 di) as d3.
  pose proof (derivable_pt_lim_ln_comp (fun y => 1 + y) x _ h1
    (derivable_pt_lim_plus _ _ x _ _ (derivable_pt_lim_const 1 x) di)) as dl.
  pose proof (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_plus _ _ x _ _
    (derivable_pt_lim_minus _ _ x _ _ di (derivable_pt_lim_scal (/ 2) _ x _ d2))
    (derivable_pt_lim_scal (/ 3) _ x _ d3)) dl) as d.
  refine (transport (derivable_pt_lim ln_upper_gap x) _
    (derivable_pt_lim_ext _ ln_upper_gap x _ (fun y => _) d)).
  - simpl. field_paths.
    split; [exact (Rlt_Req_neq' _ h1)
           | split; [exact (Rlt_Req_neq' _ h3) | exact (Rlt_Req_neq' _ Rlt_0_2)]].
  - unfold ln_upper_gap. simpl. field_paths.
    split; [exact (Rlt_Req_neq' _ h3) | exact (Rlt_Req_neq' _ Rlt_0_2)].
Qed.

(** * 2. The two bounds *)

Section Bounds.

  Context `{ExcludedMiddle}.

  (** A function with a non-negative derivative on [[0, ∞)] is at
      least its value at [0] there. *)
  Lemma increasing_from_0 (f f' : R -> R) (hd : forall x, 0 ≤ x -> derivable_pt_lim f x (f' x))
    (hn : forall x, 0 ≤ x -> 0 ≤ f' x) (t : R) (ht : 0 ≤ t)
    : f 0 ≤ f t.
  Proof.
    exact (derive_increasing_interv f 0 t (fun x p _ => derivable_continuous_pt _ x _ (hd x p))
             (fun x p _ => (f' x; (hd x (Rlt_le_incl _ _ p), hn x (Rlt_le_incl _ _ p))))
             0 t (Rle_refl 0) (Rle_refl t) ht).
  Qed.

  Theorem ln_one_plus_lower (t : R) (ht : 0 ≤ t) : 2 * t / (2 + t) ≤ ln (1 + t).
  Proof.
    assert (hn : forall x, 0 ≤ x -> 0 ≤ x * x * / ((1 + x) * ((2 + x) * (2 + x)))).
    { intros x hx. assert (h1 : 0 < 1 + x) by linarith. assert (h2 : 0 < 2 + x) by linarith.
      exact (Rmult_le_pos _ _ (Rle_0_sqr x) (Rlt_le_incl _ _ (Rinv_pos _
               (Rmult_lt_0_compat _ _ h1 (Rmult_lt_0_compat _ _ h2 h2))))). }
    pose proof (increasing_from_0 _ _ derivable_ln_lower_gap hn t ht) as hg.
    rewrite ln_lower_gap_0 in hg. unfold ln_lower_gap in hg.
    assert (h2 : 0 < 2 + t) by linarith.
    assert (e : 2 * t / (2 + t) = 2 - 4 * / (2 + t)).
    { field_paths. exact (Rlt_Req_neq' _ h2). }
    rewrite e. linarith.
  Qed.

  Theorem ln_one_plus_upper (t : R) (ht : 0 ≤ t)
    : ln (1 + t) ≤ t - t * t / 2 + t * t * t / 3.
  Proof.
    assert (hn : forall x, 0 ≤ x -> 0 ≤ x * x * x * / (1 + x)).
    { intros x hx. assert (h1 : 0 < 1 + x) by linarith.
      exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rle_0_sqr x) hx)
               (Rlt_le_incl _ _ (Rinv_pos _ h1))). }
    pose proof (increasing_from_0 _ _ derivable_ln_upper_gap hn t ht) as hg.
    rewrite ln_upper_gap_0 in hg. unfold ln_upper_gap in hg.
    linarith.
  Qed.

End Bounds.
