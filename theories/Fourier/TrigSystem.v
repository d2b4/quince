(** The trigonometric system, orthonormal in [L²] of the circle: the functions [trig]
    of [Fourier/TrigFunctions], and their classes [trig_class], an orthonormal family
    in [Lp circle_measure 2].

    Original over [Fourier/TrigFunctions], [Fourier/CircleMeasure] and
    [LinearAlgebra/Orthonormal]. S. Axler, Measure, Integration & Real Analysis
    (GTM 282, 2020), author's PDF dated 12 June 2026, 11.1 and the paragraph after it,
    p. 340, states the family and leaves the computation to the product formulas.

    Contents:
    1. Orthonormality of the codes
    2. The sequence and its classes
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Continuity TrigSeries TrigBounds Pi Sqrt.
From Quince.LinearAlgebra Require Import Orthonormal.
From Quince.Measure Require Import MeasurableReal Borel Integrable IntegralLinear LpIntegrable
  LpSpace L2Inner L2Hilbert.
From Quince.Fourier Require Import CircleMeasure TrigFunctions.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section TrigSystem.

  Context `{HasTrChoice 0 nat}.

  (** * 1. Orthonormality of the codes *)

  Local Lemma circle_scale_product `{lem : ExcludedMiddle} `{ua : Univalence}
      (k l : R) (f g : R -> R)
    (hf : forall x, continuity_pt f x) (hg : forall x, continuity_pt g x)
    : integral circle_measure (fun x => k * f x * (l * g x))
      = k * l * integral circle_measure (fun x => f x * g x).
  Proof.
    pose proof (measurable_of_continuity_pt (fun x => f x * g x)
                  (fun x => continuity_pt_mult _ _ x (hf x) (hg x))).
    rewrite <- (integral_scal circle_measure (k * l) (fun x => f x * g x)).
    apply ap. apply path_forall. intros x. cring_paths.
  Qed.

  Local Lemma circle_cos_sum_S `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat)
    : integral circle_measure (fun x => cos ((INR (S a) + INR b) * x)) = 0.
  Proof.
    refine (_ @ circle_cos_S (a + b)%nat). apply ap. apply path_forall. intros x. apply ap.
    apply (ap (fun t => t * x)). cbn. rewrite INR_add. cring_paths.
  Qed.

  Local Lemma circle_cos_sum_ne `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat) (ne : a <> b)
    : integral circle_measure (fun x => cos ((INR a + INR b) * x)) = 0.
  Proof.
    destruct a as [| a]; [| exact (circle_cos_sum_S a b)].
    destruct b as [| b]; [elim (ne idpath) |].
    refine (_ @ circle_cos_S b). apply ap. apply path_forall. intros x. apply ap.
    apply (ap (fun t => t * x)). cbn. cring_paths.
  Qed.

  Local Lemma circle_sin_sum `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat)
    : integral circle_measure (fun x => sin ((INR a + INR b) * x)) = 0.
  Proof.
    refine (_ @ circle_sin_INR (a + b)%nat). apply ap. apply path_forall. intros x.
    rewrite INR_add. reflexivity.
  Qed.

  Local Lemma inv_sqrt_square `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : 0 < y) : / sqrt y * / sqrt y * y = 1.
  Proof.
    pose proof (sqrt_lt_pos y hy) as s.
    pose proof (sqrt_sqrt y (Rlt_le_incl _ _ hy)) as e.
    refine (ap (fun t => / sqrt y * / sqrt y * t) e^ @ _).
    assert (r : / sqrt y * / sqrt y * (sqrt y * sqrt y)
                = (/ sqrt y * sqrt y) * (/ sqrt y * sqrt y)) by cring_paths.
    rewrite r, (Rinv_l_left _ (Rlt_neq _ s)). cring_paths.
  Qed.

  Local Lemma trig_code_sin_cos `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat) (k l : R)
    : integral circle_measure (fun x => k * sin (INR (S a) * x) * (l * cos (INR b * x))) = 0.
  Proof.
    rewrite (circle_scale_product _ _ _ _ (continuity_pt_sin_freq _) (continuity_pt_cos_freq _)).
    rewrite circle_sin_cos, circle_sin_sum, circle_sin_difference. cring_paths.
  Qed.

  Lemma trig_code_inner_ne `{lem : ExcludedMiddle} `{ua : Univalence}
      (c d : nat * Bool) (ne : c <> d)
    : integral circle_measure (fun x => trig_code c x * trig_code d x) = 0.
  Proof.
    destruct c as [a []], d as [b []]; unfold trig_code; cbn [fst snd].
    - assert (nab : a.+1%nat <> b.+1%nat).
      { intros e. apply ne. exact (ap (fun k => (k, true)) (path_nat_succ _ _ e)). }
      rewrite (circle_scale_product _ _ _ _ (continuity_pt_sin_freq _) (continuity_pt_sin_freq _)).
      rewrite circle_sin_sin, (circle_cos_difference_ne _ _ nab), (circle_cos_sum_ne _ _ nab).
      cring_paths.
    - exact (trig_code_sin_cos a b _ _).
    - refine (_ @ trig_code_sin_cos b a (/ sqrt pi) (trig_norm a)).
      apply ap. apply path_forall. intros x. cring_paths.
    - assert (nab : a <> b).
      { intros e. apply ne. exact (ap (fun k => (k, false)) e). }
      rewrite (circle_scale_product _ _ _ _ (continuity_pt_cos_freq _) (continuity_pt_cos_freq _)).
      rewrite circle_cos_cos, (circle_cos_difference_ne _ _ nab), (circle_cos_sum_ne _ _ nab).
      cring_paths.
  Qed.

  Lemma trig_code_inner_eq `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat * Bool)
    : integral circle_measure (fun x => trig_code c x * trig_code c x) = 1.
  Proof.
    destruct c as [a []]; unfold trig_code; cbn [fst snd].
    - rewrite (circle_scale_product _ _ _ _ (continuity_pt_sin_freq _) (continuity_pt_sin_freq _)).
      rewrite circle_sin_sin, circle_cos_difference_eq, circle_cos_sum_S.
      refine (_ @ inv_sqrt_square pi pi_pos). pose proof Rlt_0_2. apply ap. cfield_lra.
    - rewrite (circle_scale_product _ _ _ _ (continuity_pt_cos_freq _) (continuity_pt_cos_freq _)).
      rewrite circle_cos_cos, circle_cos_difference_eq.
      destruct a as [| a].
      + assert (e : INR 0%nat + INR 0%nat = INR 0%nat - INR 0%nat) by (cbn; cring_paths).
        rewrite e, circle_cos_difference_eq.
        refine (_ @ inv_sqrt_square (2 * pi) two_pi_pos). cbn [trig_norm]. pose proof Rlt_0_2.
        apply ap. cfield_lra.
      + rewrite circle_cos_sum_S.
        refine (_ @ inv_sqrt_square pi pi_pos). cbn [trig_norm]. pose proof Rlt_0_2.
        apply ap. cfield_lra.
  Qed.

  (** * 2. The sequence and its classes *)

  Theorem trig_orthonormal `{lem : ExcludedMiddle} `{ua : Univalence} (m n : nat)
    : l2_inner circle_measure (trig m) (trig n) = if dec (m = n) then 1 else 0.
  Proof.
    rewrite l2_inner_at. destruct (dec (m = n)) as [e | ne].
    - destruct e. exact (trig_code_inner_eq _).
    - exact (trig_code_inner_ne _ _ (fun e => ne (trig_half_injective _ _ e))).
  Qed.

  Lemma islp_circle_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (hc : forall x, continuity_pt h x)
    : IsLp circle_measure 2 h.
  Proof.
    pose proof (measurable_of_continuity_pt h hc) as mh.
    apply (islp_two_of_square circle_measure); [exact mh |].
    exact (integrable_circle_continuous (fun x => h x * h x)
             (fun x => continuity_pt_mult _ _ x (hc x) (hc x))).
  Qed.

  Global Instance islp_trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : IsLp circle_measure 2 (trig n)
    := islp_circle_continuous _ (continuity_pt_trig n).

  Global Instance islp_trig_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (M : nat) : IsLp circle_measure 2 (trig_sum a M)
    := islp_circle_continuous _ (continuity_pt_trig_sum a M).

  Definition trig_class `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : Lp circle_measure 2
    := lp_class circle_measure 2 (Build_LpFun circle_measure 2 (trig n) _).

  Corollary trig_class_orthonormal `{lem : ExcludedMiddle} `{ua : Univalence}
      : orthonormal (l2_qinner circle_measure) trig_class.
  Proof.
    intros m n. unfold trig_class. rewrite l2_qinner_class. exact (trig_orthonormal m n).
  Qed.

End TrigSystem.

(** * 3. Examples *)

Example trig_class_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (n : nat)
  : trig_class n = lp_class circle_measure 2 (Build_LpFun circle_measure 2 (trig n) _)
  := idpath.
