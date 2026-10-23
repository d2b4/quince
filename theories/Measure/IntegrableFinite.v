(** The real value of a function into [[0, ∞]] with finite integral.
    For measurable [h : X -> [0, ∞]] the map [x ↦ to_real (h x)], which
    is [0] where [h] is infinite, is measurable: below [t ≥ 0] it is
    where [h ≤ t] or [h = ∞], and [h = ∞] where [h] exceeds every
    natural number. If [∫ h] is finite then [h] is finite almost
    everywhere (Measure/AELimit), so [to_real ∘ h] has the same
    integral as [h], and is integrable with real integral
    [to_real (∫ h)].

    Original; Folland, *Real Analysis*, sections 2.2 and 2.3, for the
    statements.

    Contents:
    1. Measurability of the real value
    2. Integrals of the real value

    Layer: Measure.
    Dependencies: SigmaAlgebra, MeasurableMap, Borel, ExtendedReal,
    ExtendedSeries, Measure, MeasurableReal, MeasurableExtended,
    SimpleRep, Integral, IntegralAdditive, IntegralScaling, Integrable,
    AlmostEverywhere, IntegralAE, AELimit; Reals Axioms, Derived, Order,
    Inequalities, Abs; Hierarchy Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  Measure MeasurableReal MeasurableExtended SimpleRep Integral IntegralAdditive IntegralScaling
  Integrable AlmostEverywhere IntegralAE AELimit.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** [to_real a] is at most [a]. *)
Lemma of_real_to_real_le (a : ennreal) : of_real (to_real a) ≤ a.
Proof.
  destruct a as [[s hs] | []].
  - rewrite (of_real_to_real (inl (s; hs)) (fun e => inl_ne_inr _ _ e)). exact (Rle_refl s).
  - exact (le_infty _).
Qed.

Section IntegrableFinite.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  (** * 1. Measurability of the real value *)

  (** Where [h] is infinite. *)
  Definition infinite_set (h : X -> ennreal) : X -> HProp
    := inf_seq (fun n => level_above h (inl (nat_level n))).

  Example infinite_set_at (h : X -> ennreal) (x : X)
    : infinite_set h x = Build_HProp (forall n, level_above h (inl (nat_level n)) x) := idpath.

  Lemma infinite_set_iff (h : X -> ennreal) (x : X) : infinite_set h x <-> h x = infty.
  Proof.
    unfold infinite_set, inf_seq, level_above, complement. cbn. split.
    - destruct (h x) as [[s hs] | []]; intros w; [| reflexivity].
      apply Empty_rec. refine (Trunc_rec _ (archimedes s)). intros [n hn].
      exact (w n (Rlt_le_incl _ _ hn)).
    - intros e n. rewrite e. exact idmap.
  Qed.

  Lemma measurable_infinite_set (h : X -> ennreal) `{!IsMeasurableMap h}
    : is_measurable (infinite_set h).
  Proof. apply measurable_inf_seq. intros n. exact (measurable_level_above h _). Qed.

  Global Instance measurable_to_real (h : X -> ennreal) `{!IsMeasurableMap h}
    : IsMeasurableMap (fun x => to_real (h x)).
  Proof.
    apply measurable_real_of_le. intros t.
    destruct (Rle_lt_dec 0 t) as [t0 | t0].
    - refine (measurable_ext ((fun x => Build_HProp (h x ≤ inl (t; t0))) ⊔ infinite_set h) _ _ _
                (measurable_join _ _ (measurable_le_e h _) (measurable_infinite_set h))).
      + intros x w. change (to_real (h x) ≤ t). strip_truncations. destruct w as [w | w].
        * revert w. cbn. destruct (h x) as [s | []]; intros w; [exact w | destruct w].
        * rewrite (fst (infinite_set_iff h x) w). exact t0.
      + intros x w. change (to_real (h x) ≤ t) in w. apply tr.
        destruct (LEM (h x = infty) _) as [e | ne].
        * right. exact (snd (infinite_set_iff h x) e).
        * left. revert w ne. cbn. destruct (h x) as [s | []]; intros w ne;
            [exact w | destruct (ne idpath)].
    - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
      intros x w. change (to_real (h x) ≤ t) in w.
      exact (Rlt_not_le _ _ t0 (Rle_trans _ _ _ (to_real_nonneg (h x)) w)).
  Qed.

  (** * 2. Integrals of the real value *)

  Context (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  Theorem lintegral_to_real (h : X -> ennreal) `{!IsMeasurableMap h}
    (hf : lintegral mu h <> infty)
    : lintegral mu (fun x => of_real (to_real (h x))) = lintegral mu h.
  Proof.
    refine (lintegral_ae_eq mu _ _ _).
    exact (ae_mono mu _ _ (fun x ne => of_real_to_real (h x) ne) (ae_finite_of_lintegral mu h hf)).
  Qed.

  Lemma integrable_to_real (h : X -> ennreal) `{!IsMeasurableMap h}
    (hf : lintegral mu h <> infty)
    : IsIntegrable mu (fun x => to_real (h x)).
  Proof.
    constructor; [exact (measurable_to_real h) |].
    rewrite (lintegral_ext mu _ _ (fun x => ap of_real (Rabs_pos_eq _ (to_real_nonneg (h x))))).
    rewrite (lintegral_to_real h hf). exact hf.
  Qed.

  Theorem integral_to_real (h : X -> ennreal) `{!IsMeasurableMap h}
    (hf : lintegral mu h <> infty)
    : integral mu (fun x => to_real (h x)) = to_real (lintegral mu h).
  Proof.
    rewrite (integral_nonneg_eq mu _ (fun x => to_real_nonneg (h x))).
    exact (ap to_real (lintegral_to_real h hf)).
  Qed.

End IntegrableFinite.
