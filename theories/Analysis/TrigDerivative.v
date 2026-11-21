(** The derivatives of sine and cosine: [sin' = cos] and
    [cos' = - sin]. Termwise, [(k + 1) / (k + 1)! = 1 / k!] and the
    signs of [TrigSeries] satisfy [c_{k+1} = - s_k] and
    [s_{k+1} = c_k], so the derived series of [sin] is the series of
    [cos] and that of [cos] the series of [- sin]. [PowerSeries] then
    gives the derivatives under [ExcludedMiddle], and continuity
    without it.

    Original; textbook statements.

    Contents:
    1. The derived coefficients
    2. Continuity
    3. Derivatives

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Series Radius TaylorPoly ExpSeries PowerSeriesTerms
  PowerSeries Derivatives Continuity TrigSeries.

Local Open Scope hierarchy_scope.

(** * 1. The derived coefficients *)

Lemma exp_coef_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : INR (S k) * exp_coef (S k) = exp_coef k.
Proof.
  unfold exp_coef. rewrite Rfact_S.
  pose proof (Rfact_pos k) as p. pose proof (INR_S_pos k) as q.
  cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.

Lemma cos_ps_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : ps_deriv cos_coef k = - sin_coef k.
Proof.
  unfold ps_deriv, cos_coef, sin_coef. rewrite cos_sign_S, <- (exp_coef_deriv k). cring_paths.
Qed.

Lemma sin_ps_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : ps_deriv sin_coef k = cos_coef k.
Proof.
  unfold ps_deriv, sin_coef, cos_coef. rewrite sin_sign_S, <- (exp_coef_deriv k). cring_paths.
Qed.

(** * 2. Continuity *)

Theorem continuity_pt_cos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : continuity_pt cos x.
Proof.
  exact (ps_continuity cos_coef _ (cos_bounded _ (fst (exp_radius x))) cos (fun y _ => cos_sum y)
           x (snd (exp_radius x))).
Qed.

Theorem continuity_pt_sin `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : continuity_pt sin x.
Proof.
  exact (ps_continuity sin_coef _ (sin_bounded _ (fst (exp_radius x))) sin (fun y _ => sin_sum y)
           x (snd (exp_radius x))).
Qed.

(** * 3. Derivatives *)

Section Derivatives.

  Theorem derivable_pt_lim_sin `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : derivable_pt_lim sin x (cos x).
  Proof.
    refine (ps_derivative sin_coef _ (sin_bounded _ (fst (exp_radius x))) sin
              (fun y _ => sin_sum y) cos _ x (snd (exp_radius x))).
    intros y _. refine (infinite_sum_ext _ _ _ _ (cos_sum y)).
    intro k. exact (ap (fun c => c * _) (sin_ps_deriv k)^).
  Qed.

  Theorem derivable_pt_lim_cos `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : derivable_pt_lim cos x (- sin x).
  Proof.
    refine (ps_derivative cos_coef _ (cos_bounded _ (fst (exp_radius x))) cos
              (fun y _ => cos_sum y) (fun y => - sin y) _ x (snd (exp_radius x))).
    intros y _. refine (infinite_sum_ext _ _ _ _ (infinite_sum_opp _ _ (sin_sum y))).
    intro k. rewrite cos_ps_deriv. cring_paths.
  Qed.

End Derivatives.
