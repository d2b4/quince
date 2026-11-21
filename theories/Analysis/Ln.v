(** The natural logarithm: [lns] of Analysis/LnModel, the inverse of
    the series exponential on the positive reals, with the law
    exp (ln x) = x for x > 0 that LnModel proves of it. That it is a
    left inverse everywhere, ln 1 = 0, the product, quotient and
    reciprocal laws, monotonicity, injectivity, ln x ≤ x - 1 and ln of
    a power are derived from that law and Analysis/Exp.

    Original. The lemma names follow Rocq Stdlib's Rpower.v where one
    exists; nothing is copied. Until 2026-10-21 [ln] and [exp_ln] were
    axioms (known defect S5-8); they are now [ln_series_model]'s
    fields, with their statements unchanged. [ln] is [0] on the
    non-positive reals, and is made opaque to tactics after its
    definition, so proofs use the law and never unfold it.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Pow.
From Quince.Analysis Require Import ExpSeries LnModel Exp.
Local Open Scope hierarchy_scope.

(** * The definition and its law *)

Definition ln `{lem : ExcludedMiddle} `{ua : Univalence} : R -> R := lm_ln _ ln_series_model.

Example ln_is_series `{lem : ExcludedMiddle} `{ua : Univalence} : ln = lns := idpath.

Global Opaque ln.

Lemma exp_ln `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> exp (ln x) = x.
Proof.
  intro hx.
  exact (transport (fun f => f (ln x) = x) exp_is_series^
           (transport (fun g => exps (g x) = x) ln_is_series^ (exps_lns x hx))).
Qed.

Example exp_ln_1 `{lem : ExcludedMiddle} `{ua : Univalence} : exp (ln 1) = 1 := exp_ln 1 Rlt_0_1.

(** * Inversion *)

Lemma ln_exp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : ln (exp x) = x.
Proof.
  exact (exp_inv _ _ (exp_ln (exp x) (exp_pos x))).
Qed.

Lemma ln_1 `{lem : ExcludedMiddle} `{ua : Univalence} : ln 1 = 0.
Proof.
  exact (ap ln exp_0^ @ ln_exp 0).
Qed.

(** * Products, quotients, reciprocals *)

Lemma ln_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> ln (x * y) = ln x + ln y.
Proof.
  intros Hx Hy. apply exp_inv.
  exact (exp_ln _ (Rmult_lt_0_compat x y Hx Hy)
         @ (ap011 mult (exp_ln x Hx) (exp_ln y Hy))^
         @ (exp_plus _ _)^).
Qed.

Lemma ln_Rinv `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> ln (/ x) = - ln x.
Proof.
  intro Hx. apply exp_inv.
  exact (exp_ln _ (Rinv_pos x Hx)
         @ ap inv (exp_ln x Hx)^
         @ (exp_Ropp (ln x))^).
Qed.

Lemma ln_div `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> ln (x / y) = ln x - ln y.
Proof.
  intros Hx Hy.
  exact (ln_mult x (/ y) Hx (Rinv_pos y Hy)
         @ ap (plus (ln x)) (ln_Rinv y Hy)).
Qed.

Lemma ln_pow `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) : 0 < x -> ln (pow x n) = INR n * ln x.
Proof.
  intro Hx. induction n as [| n IH].
  - refine (ln_1 @ _). cbn. cring_paths.
  - refine (ln_mult x _ Hx (pow_lt x n Hx) @ ap (plus (ln x)) IH @ _).
    cbn. cring_paths.
Qed.

(** * Monotonicity and injectivity *)

Lemma ln_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> x < y -> ln x < ln y.
Proof.
  intros Hx H. apply exp_lt_inv.
  exact (Rlt_rewrite_l (exp_ln x Hx)^
           (Rlt_rewrite_r (exp_ln y (Rlt_trans 0 x y Hx H))^ H)).
Qed.

Lemma ln_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : 0 < x -> x ≤ y -> ln x ≤ ln y.
Proof.
  intros Hx [H | H].
  - left. exact (ln_increasing x y Hx H).
  - right. exact (ap ln H).
Qed.

Lemma ln_lt_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> ln x < ln y -> x < y.
Proof.
  intros Hx Hy H.
  exact (Rlt_rewrite_l (exp_ln x Hx)
           (Rlt_rewrite_r (exp_ln y Hy) (exp_increasing _ _ H))).
Qed.

Lemma ln_le_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> ln x ≤ ln y -> x ≤ y.
Proof.
  intros Hx Hy H. rewrite <- (exp_ln x Hx), <- (exp_ln y Hy). exact (exp_le _ _ H).
Qed.

Lemma ln_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> ln x = ln y -> x = y.
Proof.
  intros Hx Hy H.
  exact ((exp_ln x Hx)^ @ ap exp H @ exp_ln y Hy).
Qed.

(** * Bounds *)

Lemma ln_le_sub1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> ln x ≤ x - 1.
Proof.
  intro Hx. apply exp_le_inv.
  pose proof (exp_ineq1_le (x - 1)) as H.
  assert (p : 1 + (x - 1) = exp (ln x)).
  { refine (_ @ (exp_ln x Hx)^). cring_paths. }
  exact (transport (fun w => w ≤ exp (x - 1)) p H).
Qed.

Lemma ln_le_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> x ≤ 1 -> ln x ≤ 0.
Proof.
  intros Hx H.
  exact (transport (fun w => ln x ≤ w) ln_1 (ln_le x 1 Hx H)).
Qed.

Lemma ln_lt_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> x < 1 -> ln x < 0.
Proof.
  intros Hx H.
  exact (transport (fun w => ln x < w) ln_1 (ln_increasing x 1 Hx H)).
Qed.
