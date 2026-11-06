(** The trigonometric system, orthonormal in [L²] of the circle. A code is a
    pair of a whole number and a Boolean: [(k, true)] is [sin ((k + 1) x)/√π],
    [(k, false)] is [cos (k x)/√π], and [(0, false)] is the constant [1/√(2π)],
    whose normalising factor is the one that differs. [trig_half] enumerates the
    codes without repetition, so [trig] is one sequence of functions, and its
    classes [trig_class] an orthonormal family in [Lp circle_measure 2].

    Original over [Fourier/CircleMeasure] and [LinearAlgebra/Orthonormal].
    S. Axler, Measure, Integration & Real Analysis (GTM 282, 2020), author's PDF
    dated 12 June 2026, 11.1 and the paragraph after it, p. 340, states the
    family and leaves the computation to the product formulas. The enumeration
    follows the [trigonometric_set] of L. Paulson's Isabelle AFP entry [Fourier],
    for its shape.

    Contents:
    1. The codes and their enumeration
    2. The functions
    3. Orthonormality of the codes
    4. The sequence and its classes
    5. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigBounds Pi Sqrt.
From Quince.LinearAlgebra Require Import Orthonormal.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear LpIntegrable
  LpSpace L2Inner L2Hilbert.
From Quince.Fourier Require Import CircleMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The codes and their enumeration *)

Definition trig_step (c : nat * Bool) : nat * Bool
  := if snd c then (S (fst c), false) else (fst c, true).

Fixpoint trig_half (n : nat) : nat * Bool
  := match n with
     | O => (O, false)
     | S m => trig_step (trig_half m)
     end.

Lemma trig_step_injective (c d : nat * Bool) (e : trig_step c = trig_step d) : c = d.
Proof.
  destruct c as [a []], d as [b []]; unfold trig_step in e; cbn in e.
  - exact (ap (fun k => (k, true)) (path_nat_succ _ _ (ap fst e))).
  - exact (Empty_rec (false_ne_true (ap snd e))).
  - exact (Empty_rec (true_ne_false (ap snd e))).
  - exact (ap (fun k => (k, false)) (ap fst e)).
Qed.

Lemma trig_step_ne_start (c : nat * Bool) : trig_step c <> (O, false).
Proof.
  destruct c as [a []]; unfold trig_step; cbn; intros e.
  - exact (neq_nat_zero_succ a (ap fst e)^).
  - exact (true_ne_false (ap snd e)).
Qed.

Lemma trig_half_injective (m n : nat) (e : trig_half m = trig_half n) : m = n.
Proof.
  revert n e. induction m as [| m IH]; intros n e; destruct n as [| n].
  - reflexivity.
  - elim (trig_step_ne_start _ e^).
  - elim (trig_step_ne_start _ e).
  - exact (ap S (IH n (trig_step_injective _ _ e))).
Qed.

Section TrigSystem.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 2. The functions *)

  Definition trig_norm (k : nat) : R
    := match k with
       | O => / sqrt (2 * pi)
       | S _ => / sqrt pi
       end.

  Definition trig_code (c : nat * Bool) (x : R) : R
    := if snd c then / sqrt pi * sin (INR (S (fst c)) * x)
       else trig_norm (fst c) * cos (INR (fst c) * x).

  Definition trig (n : nat) : R -> R := trig_code (trig_half n).

  Lemma continuity_pt_trig_code (c : nat * Bool) (x : R) : continuity_pt (trig_code c) x.
  Proof.
    destruct c as [a []]; unfold trig_code; cbn;
      apply continuity_pt_scal; [apply continuity_pt_sin_freq | apply continuity_pt_cos_freq].
  Qed.

  Lemma continuity_pt_trig (n : nat) (x : R) : continuity_pt (trig n) x.
  Proof. exact (continuity_pt_trig_code _ x). Qed.

  Global Instance measurable_trig (n : nat) : IsMeasurableMap (trig n)
    := measurable_of_continuity_pt _ (continuity_pt_trig n).

  Lemma inv_sqrt_pos (y : R) (hy : 0 < y) : 0 < / sqrt y.
  Proof. exact (Rinv_pos _ (sqrt_lt_pos y hy)). Qed.

  Lemma two_pi_pos : 0 < 2 * pi.
  Proof. pose proof pi_pos. linarith. Qed.

  Lemma trig_norm_bound (k : nat) : trig_norm k ≤ / sqrt pi.
  Proof.
    destruct k as [| k]; cbn; [| exact (Rle_refl _)].
    apply (Rinv_le_contravar _ _ (sqrt_lt_pos _ pi_pos)).
    apply (sqrt_le_mono _ _ (Rlt_le_incl _ _ pi_pos)).
    pose proof pi_pos. linarith.
  Qed.

  Lemma trig_norm_nonneg (k : nat) : 0 ≤ trig_norm k.
  Proof.
    destruct k as [| k]; apply Rlt_le_incl; [exact (inv_sqrt_pos _ two_pi_pos)
                                            | exact (inv_sqrt_pos _ pi_pos)].
  Qed.

  Lemma trig_bound (n : nat) (x : R) : Rabs (trig n x) ≤ / sqrt pi.
  Proof.
    unfold trig. destruct (trig_half n) as [a []]; unfold trig_code; cbn; rewrite Rabs_mult.
    - rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos))).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos))
                    (sin_abs_le (INR a.+1 * x))) as l.
      exact (transport (fun t => _ ≤ t) (Rmult_1_r _) l).
    - rewrite (Rabs_pos_eq _ (trig_norm_nonneg a)).
      pose proof (Rmult_le_compat_l _ _ _ (trig_norm_nonneg a) (cos_abs_le (INR a * x))) as l.
      exact (Rle_trans _ _ _ (transport (fun t => _ ≤ t) (Rmult_1_r _) l) (trig_norm_bound a)).
  Qed.

  (** * 3. Orthonormality of the codes *)

  Local Lemma circle_scale_product (k l : R) (f g : R -> R)
    (hf : forall x, continuity_pt f x) (hg : forall x, continuity_pt g x)
    : integral circle_measure (fun x => k * f x * (l * g x))
      = k * l * integral circle_measure (fun x => f x * g x).
  Proof.
    pose proof (measurable_of_continuity_pt (fun x => f x * g x)
                  (fun x => continuity_pt_mult _ _ x (hf x) (hg x))).
    rewrite <- (integral_scal circle_measure (k * l) (fun x => f x * g x)).
    apply ap. apply path_forall. intros x. ring_paths.
  Qed.

  Local Lemma circle_cos_sum_S (a b : nat)
    : integral circle_measure (fun x => cos ((INR (S a) + INR b) * x)) = 0.
  Proof.
    refine (_ @ circle_cos_S (a + b)%nat). apply ap. apply path_forall. intros x. apply ap.
    apply (ap (fun t => t * x)). cbn. rewrite INR_add. ring_paths.
  Qed.

  Local Lemma circle_cos_sum_ne (a b : nat) (ne : a <> b)
    : integral circle_measure (fun x => cos ((INR a + INR b) * x)) = 0.
  Proof.
    destruct a as [| a]; [| exact (circle_cos_sum_S a b)].
    destruct b as [| b]; [elim (ne idpath) |].
    refine (_ @ circle_cos_S b). apply ap. apply path_forall. intros x. apply ap.
    apply (ap (fun t => t * x)). cbn. ring_paths.
  Qed.

  Local Lemma circle_sin_sum (a b : nat)
    : integral circle_measure (fun x => sin ((INR a + INR b) * x)) = 0.
  Proof.
    refine (_ @ circle_sin_INR (a + b)%nat). apply ap. apply path_forall. intros x.
    rewrite INR_add. reflexivity.
  Qed.

  Local Lemma inv_sqrt_square (y : R) (hy : 0 < y) : / sqrt y * / sqrt y * y = 1.
  Proof.
    pose proof (sqrt_lt_pos y hy) as s.
    pose proof (sqrt_sqrt y (Rlt_le_incl _ _ hy)) as e.
    refine (ap (fun t => / sqrt y * / sqrt y * t) e^ @ _).
    assert (r : / sqrt y * / sqrt y * (sqrt y * sqrt y)
                = (/ sqrt y * sqrt y) * (/ sqrt y * sqrt y)) by ring_paths.
    rewrite r, (Rinv_l_left _ (Rlt_neq _ s)). ring_paths.
  Qed.

  Local Lemma trig_code_sin_cos (a b : nat) (k l : R)
    : integral circle_measure (fun x => k * sin (INR (S a) * x) * (l * cos (INR b * x))) = 0.
  Proof.
    rewrite (circle_scale_product _ _ _ _ (continuity_pt_sin_freq _) (continuity_pt_cos_freq _)).
    rewrite circle_sin_cos, circle_sin_sum, circle_sin_difference. ring_paths.
  Qed.

  Lemma trig_code_inner_ne (c d : nat * Bool) (ne : c <> d)
    : integral circle_measure (fun x => trig_code c x * trig_code d x) = 0.
  Proof.
    destruct c as [a []], d as [b []]; unfold trig_code; cbn [fst snd].
    - assert (nab : a.+1%nat <> b.+1%nat).
      { intros e. apply ne. exact (ap (fun k => (k, true)) (path_nat_succ _ _ e)). }
      rewrite (circle_scale_product _ _ _ _ (continuity_pt_sin_freq _) (continuity_pt_sin_freq _)).
      rewrite circle_sin_sin, (circle_cos_difference_ne _ _ nab), (circle_cos_sum_ne _ _ nab).
      ring_paths.
    - exact (trig_code_sin_cos a b _ _).
    - refine (_ @ trig_code_sin_cos b a (/ sqrt pi) (trig_norm a)).
      apply ap. apply path_forall. intros x. ring_paths.
    - assert (nab : a <> b).
      { intros e. apply ne. exact (ap (fun k => (k, false)) e). }
      rewrite (circle_scale_product _ _ _ _ (continuity_pt_cos_freq _) (continuity_pt_cos_freq _)).
      rewrite circle_cos_cos, (circle_cos_difference_ne _ _ nab), (circle_cos_sum_ne _ _ nab).
      ring_paths.
  Qed.

  Lemma trig_code_inner_eq (c : nat * Bool)
    : integral circle_measure (fun x => trig_code c x * trig_code c x) = 1.
  Proof.
    destruct c as [a []]; unfold trig_code; cbn [fst snd].
    - rewrite (circle_scale_product _ _ _ _ (continuity_pt_sin_freq _) (continuity_pt_sin_freq _)).
      rewrite circle_sin_sin, circle_cos_difference_eq, circle_cos_sum_S.
      refine (_ @ inv_sqrt_square pi pi_pos). pose proof Rlt_0_2. apply ap. field_lra.
    - rewrite (circle_scale_product _ _ _ _ (continuity_pt_cos_freq _) (continuity_pt_cos_freq _)).
      rewrite circle_cos_cos, circle_cos_difference_eq.
      destruct a as [| a].
      + assert (e : INR 0%nat + INR 0%nat = INR 0%nat - INR 0%nat) by (cbn; ring_paths).
        rewrite e, circle_cos_difference_eq.
        refine (_ @ inv_sqrt_square (2 * pi) two_pi_pos). cbn [trig_norm]. pose proof Rlt_0_2.
        apply ap. field_lra.
      + rewrite circle_cos_sum_S.
        refine (_ @ inv_sqrt_square pi pi_pos). cbn [trig_norm]. pose proof Rlt_0_2.
        apply ap. field_lra.
  Qed.

  (** * 4. The sequence and its classes *)

  Theorem trig_orthonormal (m n : nat)
    : l2_inner circle_measure (trig m) (trig n) = if dec (m = n) then 1 else 0.
  Proof.
    rewrite l2_inner_at. destruct (dec (m = n)) as [e | ne].
    - destruct e. exact (trig_code_inner_eq _).
    - exact (trig_code_inner_ne _ _ (fun e => ne (trig_half_injective _ _ e))).
  Qed.

  Global Instance islp_trig (n : nat) : IsLp circle_measure 2 (trig n).
  Proof.
    apply islp_two_of_square; [exact _ |].
    exact (integrable_circle_continuous (fun x => trig n x * trig n x)
             (fun x => continuity_pt_mult _ _ x (continuity_pt_trig n x) (continuity_pt_trig n x))).
  Qed.

  Definition trig_class (n : nat) : Lp circle_measure 2
    := lp_class circle_measure 2 (Build_LpFun circle_measure 2 (trig n) _).

  Corollary trig_class_orthonormal : orthonormal (l2_qinner circle_measure) trig_class.
  Proof.
    intros m n. unfold trig_class. rewrite l2_qinner_class. exact (trig_orthonormal m n).
  Qed.

End TrigSystem.

(** * 5. Examples *)

Example trig_half_three : trig_half 3%nat = (1%nat, true) := idpath.

Example trig_half_four : trig_half 4%nat = (2%nat, false) := idpath.

Example trig_step_at (k : nat) : trig_step (k, true) = (S k, false) := idpath.

Example trig_norm_at `{ExcludedMiddle} : trig_norm 1%nat = / sqrt pi := idpath.

Example trig_zero_at `{ExcludedMiddle} (x : R)
  : trig 0%nat x = / sqrt (2 * pi) * cos (INR 0%nat * x)
  := idpath.

Example trig_one_at `{ExcludedMiddle} (x : R) : trig 1%nat x = / sqrt pi * sin (INR 1%nat * x)
  := idpath.

Example trig_two_at `{ExcludedMiddle} (x : R) : trig 2%nat x = / sqrt pi * cos (INR 1%nat * x)
  := idpath.

Example trig_class_at `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  : trig_class n = lp_class circle_measure 2 (Build_LpFun circle_measure 2 (trig n) _)
  := idpath.

Example trig_code_at `{ExcludedMiddle} (k : nat) (x : R)
  : trig_code (k, true) x = / sqrt pi * sin (INR (S k) * x)
  := idpath.
