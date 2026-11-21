(** The logarithm as the inverse of the series exponential, a model of
    the law of Analysis/Ln, which defines [ln] as [lns]. From the
    functional equation and [1 + x ≤ exps x], [exps] is positive and
    strictly increasing; as a
    power series it is continuous everywhere. For [x > 0],
    [exps (- / x) ≤ x ≤ exps x], so the intermediate value theorem gives
    [lns x] with [exps (lns x) = x]; off the positive reals [lns] is
    [0], by the decidable order. Strict monotonicity makes [exps]
    injective, so [lns (exps x) = x]. The record [LnModel] over an
    [ExpModel] lists the axioms; [ln_series_model] inhabits it over
    [exp_series_model], under [ExcludedMiddle].

    Original; Rocq Stdlib's Rpower.v gave the statement list only.

    Contents:
    1. Positivity and monotonicity of the series exponential
    2. Continuity
    3. The logarithm
    4. The model

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Analysis Require Import Continuity ExtremeValue IntermediateValue Radius PowerSeries
  ExpSeries ExpModel.
Local Open Scope hierarchy_scope.

(** * 1. Positivity and monotonicity of the series exponential *)

Lemma exps_mult_opp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exps x * exps (- x) = 1.
Proof.
  refine ((exps_plus x (- x))^ @ ap exps _ @ exps_0). cring_paths.
Qed.

Lemma exps_ne_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exps x <> 0.
Proof.
  intro h. apply R1_neq_R0. refine ((exps_mult_opp x)^ @ _).
  rewrite h. cring_paths.
Qed.

Lemma exps_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < exps x.
Proof.
  refine (Rlt_rewrite_r (exps_square x)^ _). exact (Rsqr_pos _ (exps_ne_0 (x / 2))).
Qed.

Lemma exps_opp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exps (- x) = / exps x.
Proof.
  pose proof (exps_pos x) as p.
  refine (_ @ ap (mult (/ exps x)) (exps_mult_opp x) @ Rmult_1_r _).
  cfield_paths. exact (Rlt_neq _ p).
Qed.

Lemma exps_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : x < y -> exps x < exps y.
Proof.
  intro h.
  assert (p : exps y = exps x * exps (y - x)).
  { refine (ap exps _ @ exps_plus _ _). cring_paths. }
  refine (Rlt_rewrite_r p^ (Rlt_rewrite_l (Rmult_1_r (exps x)) _)).
  apply (Rmult_lt_compat_l _ _ _ (exps_pos x)).
  exact (Rlt_le_trans _ _ _ (Rlt_plus_pos 1 (y - x) (Rlt_minus_pos x y h))
           (exps_ineq1_le (y - x))).
Qed.

Lemma exps_inj `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : exps x = exps y -> x = y.
Proof.
  intro e. destruct (Rlt_trichotomy x y) as [[h | h] | h].
  - exact (Empty_rec (Rlt_irrefl _ (Rlt_rewrite_l e (exps_increasing x y h)))).
  - exact h.
  - exact (Empty_rec (Rlt_irrefl _ (Rlt_rewrite_r e (exps_increasing y x h)))).
Qed.

(** * 2. Continuity *)

Theorem exps_continuity `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : continuity_pt exps x.
Proof.
  exact (ps_continuity exp_coef (Rabs x + 1) (exp_bounded _ (fst (exp_radius x))) exps
           (fun y _ => exps_sum y) x (snd (exp_radius x))).
Qed.

Example exps_continuous_on `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : continuous_on exps a b
  := fun y _ _ => exps_continuity y.

(** * 3. The logarithm *)

Lemma exps_upper `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x ≤ exps x.
Proof. exact (Rle_trans _ _ _ (Rlt_le_incl _ _ (Rlt_plus_pos x 1 Rlt_0_1))
                (Rle_rewrite_l (Rplus_comm 1 x) (exps_ineq1_le x))). Qed.

Lemma exps_lower `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) : exps (- / x) ≤ x.
Proof.
  pose proof (Rinv_pos x hx) as i0.
  rewrite exps_opp.
  refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ i0 (exps_upper (/ x)))).
  pose proof Rlt_0_1 as one. cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.

Definition ln_spec `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x)
  : {c : R & ((- / x ≤ c) * (c ≤ x) * (exps c = x))%type}
  := ivt_value exps (- / x) x x
       (Rlt_le_incl _ _ (Rlt_trans _ _ _ (Ropp_0_lt _ (Rinv_pos x hx)) hx))
       (exps_continuous_on _ _) (exps_lower x hx) (exps_upper x).

Definition lns `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R :=
  match Rle_lt_dec x 0 with
  | inl _ => 0
  | inr hx => (ln_spec x hx).1
  end.

Example lns_nonpos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h : x ≤ 0) : lns x = 0.
Proof. unfold lns. destruct (Rle_lt_dec x 0) as [_ | hx]; [reflexivity |].
       exact (Empty_rec (Rlt_not_le _ _ hx h)). Qed.

Theorem exps_lns `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) : exps (lns x) = x.
Proof.
  unfold lns. destruct (Rle_lt_dec x 0) as [h | h].
  - exact (Empty_rec (Rlt_not_le _ _ hx h)).
  - exact (snd (ln_spec x h).2).
Qed.

Theorem lns_exps `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : lns (exps x) = x.
Proof. exact (exps_inj _ _ (exps_lns _ (exps_pos x))). Qed.

(** * 4. The model *)

Record LnModel (e : ExpModel) := Build_LnModel {
  lm_ln : R -> R ;
  lm_exp_ln : forall x : R, 0 < x -> em_exp e (lm_ln x) = x }.

Definition ln_series_model `{lem : ExcludedMiddle} `{ua : Univalence} : LnModel exp_series_model
  := Build_LnModel exp_series_model lns exps_lns.

Example ln_series_model_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  : lm_ln _ ln_series_model = lns := idpath.
