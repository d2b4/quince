(** The exponential function: the series [exps] of Analysis/ExpSeries,
    with the three laws exp 0 = 1, exp (x + y) = exp x * exp y and
    1 + x ≤ exp x that Analysis/ExpModel proves of it. Positivity,
    monotonicity, injectivity, exp (- x) = / exp x, the tangent line
    below exp, exp (- / x) ≤ x for x > 0, x e^{-x} ≤ 1, 1 - x ≤ e^{-x}
    and |t| ≤ e^t + e^{-t} are derived from the three laws alone.

    Original. The lemma names follow Rocq Stdlib's Exp_prop.v and
    Rpower.v where one exists, nothing is copied. Until 2026-10-21
    [exp] and its three laws were axioms (known defect S5-8); they are
    now [exp_series_model]'s fields, with their statements unchanged.
    [exp] is made opaque to tactics after its definition, so proofs
    use the laws and never unfold the series.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Abs.
From Quince.Analysis Require Import ExpSeries ExpModel.
Local Open Scope hierarchy_scope.

(** * The definition and its three laws *)

Definition exp `{lem : ExcludedMiddle} `{ua : Univalence} : R -> R := em_exp exp_series_model.

Example exp_is_series `{lem : ExcludedMiddle} `{ua : Univalence} : exp = exps := idpath.

Global Opaque exp.

Lemma exp_0 `{lem : ExcludedMiddle} `{ua : Univalence} : exp 0 = 1.
Proof. exact (em_exp_0 exp_series_model). Qed.

Lemma exp_plus `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : exp (x + y) = exp x * exp y.
Proof. exact (em_exp_plus exp_series_model x y). Qed.

Lemma exp_ineq1_le `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 1 + x ≤ exp x.
Proof. exact (em_exp_ineq1_le exp_series_model x). Qed.

Example exp_double `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : exp (x + x) = exp x * exp x := exp_plus x x.

(** * Positivity *)

Lemma exp_mult_opp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exp x * exp (- x) = 1.
Proof.
  assert (p : x + - x = 0) by cring_paths.
  exact ((exp_plus x (- x))^ @ ap exp p @ exp_0).
Qed.

Lemma exp_ne_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exp x <> 0.
Proof.
  intro H.
  assert (p : exp x * exp (- x) = 0) by (rewrite H; cring_paths).
  exact (R1_neq_R0 ((exp_mult_opp x)^ @ p)).
Qed.

Lemma exp_half `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : exp x = exp (x / 2) * exp (x / 2).
Proof.
  assert (p : x = x / 2 + x / 2).
  { pose proof Rlt_0_2. cfield_lra. }
  exact (ap exp p @ exp_plus _ _).
Qed.

Lemma exp_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < exp x.
Proof.
  refine (Rlt_rewrite_r (exp_half x)^ _).
  exact (Rsqr_pos _ (exp_ne_0 (x / 2))).
Qed.

Example exp_0_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < exp 0 := exp_pos 0.

(** * The inverse *)

Lemma exp_Ropp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exp (- x) = / exp x.
Proof.
  pose proof (exp_pos x) as H.
  assert (p : exp (- x) = / exp x * (exp x * exp (- x))) by cfield_lra.
  exact (p @ ap (mult (/ exp x)) (exp_mult_opp x) @ Rmult_1_r _).
Qed.

(** * Monotonicity and injectivity *)

Lemma exp_increasing `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : x < y -> exp x < exp y.
Proof.
  intro H.
  assert (p : exp y = exp x * exp (y - x)).
  { assert (q : y = x + (y - x)) by cring_paths.
    exact (ap exp q @ exp_plus _ _). }
  refine (Rlt_rewrite_r p^ _).
  refine (Rlt_rewrite_l (Rmult_1_r (exp x)) _).
  apply (Rmult_lt_compat_l (exp x) 1 (exp (y - x)) (exp_pos x)).
  exact (Rlt_le_trans 1 (1 + (y - x)) (exp (y - x))
           (Rlt_plus_pos 1 (y - x) (Rlt_minus_pos x y H))
           (exp_ineq1_le (y - x))).
Qed.

Lemma exp_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : x ≤ y -> exp x ≤ exp y.
Proof.
  intros [H | H].
  - left. exact (exp_increasing x y H).
  - right. exact (ap exp H).
Qed.

Lemma exp_lt_inv `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : exp x < exp y -> x < y.
Proof.
  intro H.
  destruct (Rlt_trichotomy x y) as [[Hlt | Heq] | Hgt].
  - exact Hlt.
  - destruct Heq. exact (Empty_rec (Rlt_irrefl _ H)).
  - exact (Empty_rec (Rlt_asym _ _ H (exp_increasing y x Hgt))).
Qed.

Lemma exp_le_inv `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : exp x ≤ exp y -> x ≤ y.
Proof.
  intros [H | H].
  - left. exact (exp_lt_inv x y H).
  - destruct (Rlt_trichotomy x y) as [[Hlt | Heq] | Hgt].
    + left. exact Hlt.
    + right. exact Heq.
    + exact (Empty_rec (Rlt_irrefl _
               (Rlt_rewrite_r H (exp_increasing y x Hgt)))).
Qed.

Lemma exp_inv `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : exp x = exp y -> x = y.
Proof.
  intro H. apply Rle_antisym.
  - exact (exp_le_inv x y (inr H)).
  - exact (exp_le_inv y x (inr H^)).
Qed.

(** * The tangent line *)

(** The tangent of [exp] at [m] lies below it:
    [exp x = exp m * exp (x - m)] and [1 + (x - m) ≤ exp (x - m)]. *)
Lemma exp_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
  (m x : R) : exp m * (1 + (x - m)) ≤ exp x.
Proof.
  assert (e : exp x = exp m * exp (x - m)).
  { rewrite <- exp_plus. refine (ap exp _). cring_paths. }
  rewrite e. apply Rmult_le_compat_l.
  - exact (Rlt_le_incl _ _ (exp_pos m)).
  - exact (exp_ineq1_le _).
Qed.

(** * Small values *)

Lemma exp_upper `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x ≤ exp x.
Proof. exact (Rle_trans _ _ _ (Rlt_le_incl _ _ (Rlt_plus_pos x 1 Rlt_0_1))
                (Rle_rewrite_l (Rplus_comm 1 x) (exp_ineq1_le x))). Qed.

(** [exp] takes values below any [x > 0]: [exp (- / x) = / exp (/ x)
    ≤ / (/ x)]. *)
Lemma exp_lower `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) : exp (- / x) ≤ x.
Proof.
  pose proof (Rinv_pos x hx) as i0.
  rewrite exp_Ropp.
  refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ i0 (exp_upper (/ x)))).
  pose proof Rlt_0_1 as one. cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.

Example exp_lower_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  : exp (- / 1) ≤ 1 := exp_lower 1 Rlt_0_1.

(** * Elementary bounds *)

(** [1 - x ≤ e^{-x}]: the third law at [- x]. *)
Lemma one_minus_le_exp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 1 - x ≤ exp (- x).
Proof. exact (exp_ineq1_le (- x)). Qed.

(** [x e^{-x} ≤ 1]: [x ≤ e^x], times [e^{-x}]. *)
Lemma mul_exp_neg_le_one `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x * exp (- x) ≤ 1.
Proof.
  pose proof (exp_upper x) as u. pose proof (exp_pos (- x)) as p.
  rewrite <- (exp_mult_opp x).
  apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ p) | exact u].
Qed.

(** [|t| ≤ e^t + e^{-t}]: [t ≤ e^t] and [- t ≤ e^{-t}]. *)
Lemma abs_le_exp_plus_exp_neg `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : Rabs t ≤ exp t + exp (- t).
Proof.
  pose proof (Rlt_le_incl _ _ (exp_pos t)) as p. pose proof (Rlt_le_incl _ _ (exp_pos (- t))) as q.
  apply Rabs_le.
  - refine (Rle_rewrite_r (Ropp_involutive t) (Ropp_le_contravar _ _ _)).
    refine (Rle_trans _ _ _ (exp_upper (- t)) _).
    exact (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg _ _ p)).
  - exact (Rle_trans _ _ _ (exp_upper t) (Rle_plus_nonneg _ _ q)).
Qed.

Example abs_le_exp_plus_exp_neg_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  : Rabs 0 ≤ exp 0 + exp (- 0) := abs_le_exp_plus_exp_neg 0.
