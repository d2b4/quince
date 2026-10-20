(** The real indicator of a subset. [rind A x] is [1] on [A] and [0] off
    it, decided by excluded middle, so it lies in [[0, 1]], equals its
    square, and multiplies as the meet of sets; [of_real] of it is the
    [[0, ∞]]-valued indicator of SimpleIntegral. For measurable [A] it is
    measurable, by the ray criterion: the set where it is at most [t] is
    empty, the complement of [A], or everything. Its integral is the
    measure of [A], so it is integrable when that is finite, and then so
    is the product of [rind A] with a measurable function bounded on [A].

    Original; Folland, *Real Analysis*, sections 2.1 and 2.2 (characteristic
    functions and their integrals), for the statements.

    Contents:
    1. The real indicator
    2. Measurability
    3. The integral of an indicator

    Layer: Measure.
    Dependencies: IntegralLinear, Integrable, IntegralScaling,
    IntegralAdditive, Integral, SimpleIntegral, SimpleRep, SimpleFunction,
    MeasurableReal, MeasurableExtended, LebesgueHalfLine, Borel, Measure,
    SigmaAlgebra, MeasurableMap, ExtendedReal, ExtendedSeries; Numbers
    Linarith; Reals Axioms, Ring, Order, Inequalities, Abs; Hierarchy
    Operations, Notations, Orders, OrderedRing, Subsets; HoTT Basics,
    Types, ExcludedMiddle, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  Measure LebesgueHalfLine MeasurableReal MeasurableExtended SimpleFunction SimpleIntegral
  SimpleRep Integral IntegralAdditive IntegralScaling Integrable IntegralLinear.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

Section Indicator.

  Context `{Univalence} `{ExcludedMiddle} {X : Type}.

  (** * 1. The real indicator *)

  Definition rind (A : X -> HProp) (x : X) : R
    := match LEM (A x) _ with inl _ => 1 | inr _ => 0 end.

  Example rind_at (A : X -> HProp) (x : X)
    : rind A x = match LEM (A x) _ with inl _ => 1 | inr _ => 0 end := idpath.

  Lemma rind_in (A : X -> HProp) (x : X) (a : A x) : rind A x = 1.
  Proof. unfold rind. destruct (LEM (A x) _) as [_ | n]; [reflexivity | elim (n a)]. Qed.

  Lemma rind_out (A : X -> HProp) (x : X) (n : ~ A x) : rind A x = 0.
  Proof. unfold rind. destruct (LEM (A x) _) as [a | _]; [elim (n a) | reflexivity]. Qed.

  Lemma rind_nonneg (A : X -> HProp) (x : X) : 0 ≤ rind A x.
  Proof.
    unfold rind. destruct (LEM (A x) _); [exact (Rlt_le_incl _ _ Rlt_0_1) | exact (Rle_refl 0)].
  Qed.

  Lemma rind_le_one (A : X -> HProp) (x : X) : rind A x ≤ 1.
  Proof.
    unfold rind. destruct (LEM (A x) _); [exact (Rle_refl _) | exact (Rlt_le_incl _ _ Rlt_0_1)].
  Qed.

  Lemma rind_abs (A : X -> HProp) (x : X) : Rabs (rind A x) ≤ 1.
  Proof. rewrite (Rabs_pos_eq _ (rind_nonneg A x)). exact (rind_le_one A x). Qed.

  Lemma rind_square (A : X -> HProp) (x : X) : rind A x * rind A x = rind A x.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (rind_in A x a). ring_paths.
    - rewrite (rind_out A x na). ring_paths.
  Qed.

  Lemma rind_meet (A B : X -> HProp) (x : X) : rind A x * rind B x = rind (A ⊓ B) x.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - destruct (LEM (B x) _) as [b | nb].
      + rewrite (rind_in A x a), (rind_in B x b), (rind_in (A ⊓ B) x (a, b)). ring_paths.
      + rewrite (rind_in A x a), (rind_out B x nb), (rind_out (A ⊓ B) x (fun ab => nb (snd ab))). ring_paths.
    - rewrite (rind_out A x na), (rind_out (A ⊓ B) x (fun ab => na (fst ab))). ring_paths.
  Qed.

  Lemma of_real_rind (A : X -> HProp) (x : X) : of_real (rind A x) = indicator A x.
  Proof.
    unfold rind, indicator. destruct (LEM (A x) _).
    - exact (of_real_fin 1 _).
    - exact of_real_zero.
  Qed.

  (** * 2. Measurability *)

  Context `{Measurable X} `{!IsSigmaAlgebra X}.

  Lemma measurable_rind (A : X -> HProp) (mA : is_measurable A) : IsMeasurableMap (rind A).
  Proof.
    apply measurable_real_of_le. intros t.
    destruct (Rle_lt_dec 1 t) as [l1 | l1].
    { refine (measurable_ext ⊤ _ _ _ measurable_top); [| intros x _; exact tt].
      intros x _. change (rind A x ≤ t). unfold rind.
      destruct (LEM (A x) _); [exact l1 | linarith]. }
    destruct (Rle_lt_dec 0 t) as [l0 | l0].
    - refine (measurable_ext (complement A) _ _ _ (measurable_compl A mA)).
      + intros x n. change (rind A x ≤ t). rewrite (rind_out A x n). exact l0.
      + intros x p a. change (rind A x ≤ t) in p. rewrite (rind_in A x a) in p. linarith.
    - refine (measurable_ext ⊥ _ _ _ measurable_bot); [intros x [] |].
      intros x p. change (rind A x ≤ t) in p.
      exact (Empty_rec (Rlt_not_le _ _ l0 (Rle_trans _ _ _ (rind_nonneg A x) p))).
  Qed.

  (** * 3. The integral of an indicator *)

  Context (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  Lemma lintegral_rind (A : X -> HProp) (mA : is_measurable A)
    : lintegral mu (fun x => of_real (rind A x)) = mu A.
  Proof.
    rewrite (lintegral_ext mu _ (srep_value (((1; Rlt_le_incl _ _ Rlt_0_1) : nonneg_real, A) :: nil))).
    - rewrite (lintegral_indicator mu _ A mA). exact (ennreal_mult_one_l _).
    - intros x. rewrite of_real_rind. cbn [srep_value].
      rewrite ennreal_plus_zero_r. exact (ennreal_mult_one_l _)^.
  Qed.

  Lemma integrable_rind (A : X -> HProp) (mA : is_measurable A) (h : mu A <> infty)
    : IsIntegrable mu (rind A).
  Proof.
    pose proof (measurable_rind A mA). split; [exact _ |].
    rewrite (lintegral_ext mu _ (fun x => of_real (rind A x))).
    - rewrite (lintegral_rind A mA). exact h.
    - intros x. rewrite (Rabs_pos_eq _ (rind_nonneg A x)). reflexivity.
  Qed.

  Lemma integral_rind (A : X -> HProp) (mA : is_measurable A)
    : integral mu (rind A) = to_real (mu A).
  Proof. rewrite (integral_nonneg_eq mu _ (rind_nonneg A)). exact (ap to_real (lintegral_rind A mA)). Qed.

  Lemma integrable_rind_mult (A : X -> HProp) (mA : is_measurable A) (h : mu A <> infty)
    (f : X -> R) `{!IsMeasurableMap f} (B : R) (hB : forall x, A x -> Rabs (f x) ≤ B)
    : IsIntegrable mu (fun x => rind A x * f x).
  Proof.
    pose proof (measurable_rind A mA). pose proof (integrable_rind A mA h).
    refine (integrable_dominated mu _ (fun x => B * rind A x) _). intros x.
    destruct (LEM (A x) _) as [a | n].
    - rewrite (rind_in A x a). refine (Rle_trans _ _ _ _ (Rle_abs _)).
      assert (e : 1 * f x = f x) by ring_paths. assert (e' : B * 1 = B) by ring_paths.
      rewrite e, e'. exact (hB x a).
    - rewrite (rind_out A x n). assert (e : 0 * f x = 0) by ring_paths. rewrite e, Rabs_R0.
      exact (Rabs_pos _).
  Qed.

End Indicator.
