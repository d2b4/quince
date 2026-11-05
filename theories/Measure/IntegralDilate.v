(** Dilations of Lebesgue measure on [R] and of the integral. The map
    [x ↦ c x] is continuous, so Borel measurable ([measurable_scale]).
    For [c ≠ 0] the dilate [cB] is the preimage of [B] under
    [x ↦ c⁻¹ x], and [0 B] is [{0}] or empty, so every dilate of a Borel
    subset is Borel ([measurable_R_dilate]). The preimage of [V] under
    [x ↦ c x] is [c⁻¹ V] ([preimage_scale]), so by
    Measure/LebesgueTranslate the image of Lebesgue measure under
    [x ↦ c x] is [|c|⁻¹] times Lebesgue measure
    ([epushforward_dilate]). By Measure/ChangeOfVariables and the
    integral against a scaled measure (Measure/Integrable),
    [∫ g(c x) dx = |c|⁻¹ ∫ g] ([integral_dilate]; for [[0, ∞]]-valued
    [g], [∫ g = |c| ∫ g(c x) dx], [lintegral_undilate]), and [x ↦ g(c x)] is
    integrable when [g] is ([integrable_dilate]); for [c = -1] the
    integral is invariant under reflection ([integral_reflect]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Exercises 2B.8 (p. 38) and 3A.15(b) (p. 86), read on the rendered
    pages. Axler's [f] in 3A.15 takes values in [[-∞, ∞]] and has an
    integral; here [g] is real and measurable.

    Contents:
    1. Dilates of Borel subsets
    2. Lebesgue measure and the integral
    3. Examples

    Layer: Measure.
    Dependencies: LebesgueTranslate, ExtendedReal, SigmaAlgebra,
    MeasurableMap, Borel, MeasurableReal, MeasurableExtended, Measure,
    Integral, Integrable, IntegralScaling,
    ChangeOfVariables, LebesgueBorel; Analysis Continuity; Topology
    CompactInterval; Reals Axioms, Derived, Ring, Order, Abs, AbsTriangle;
    Hierarchy Operations, Notations, Subsets, HPropLattice, Projective;
    HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets HPropLattice Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Abs AbsTriangle.
From Quince.Analysis Require Import Continuity.
From Quince.Topology Require Import CompactInterval.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel MeasurableReal
  Measure MeasurableExtended Integral Integrable IntegralScaling ChangeOfVariables
  LebesgueBorel LebesgueTranslate.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Dilates of Borel subsets *)

Section Dilate.

  Context `{Univalence} `{ExcludedMiddle}.

  Global Instance measurable_scale (c : R) : IsMeasurableMap (fun x : R => c * x)
    := borel_continuous_R _ (IsContinuous0 := iscontinuous_of_pt _
         (fun x => continuity_pt_scal c _ x (continuity_pt_id x))).

  Lemma preimage_scale (c : R) (hc : c <> 0) (V : R -> HProp)
    : preimage (fun x => c * x) V = dilate (/ c) V.
  Proof.
    apply path_subset.
    - intros x v. apply tr. exists (c * x). split; [exact v |].
      refine (_ @ ap (fun t => t * x) (Rinv_l_left c hc)^ @ _); ring_paths.
    - intros x d. strip_truncations. destruct d as [a [v e]].
      change (V (c * x)). rewrite e.
      refine (transport V (_ @ ap (fun t => t * a) (Rinv_l c hc) @ _)^ v); ring_paths.
  Qed.

  Lemma dilate_preimage (c : R) (hc : c <> 0) (B : R -> HProp)
    : dilate c B = preimage (fun x => / c * x) B.
  Proof.
    apply path_subset.
    - intros x d. strip_truncations. destruct d as [a [v e]].
      change (B (/ c * x)). rewrite e.
      refine (transport B (_ @ ap (fun t => t * a) (Rinv_l_left c hc) @ _)^ v); ring_paths.
    - intros x v. apply tr. exists (/ c * x). split; [exact v |].
      refine (_ @ ap (fun t => t * x) (Rinv_l c hc)^ @ _); ring_paths.
  Qed.

  (** Axler's Exercise 2B.8: a dilate of a Borel subset is Borel. *)
  Theorem measurable_R_dilate (c : R) (B : R -> HProp) (b : is_measurable B)
    : is_measurable (dilate c B).
  Proof.
    destruct (LEM (c = 0) _) as [e | ne].
    2: rewrite (dilate_preimage c ne B); exact (measurable_preimage (f := fun x => / c * x) B b).
    (* [0 B] is [{0}] when [B] is inhabited, and empty otherwise. *)
    rewrite e. destruct (LEM (merely {a : R & B a}) _) as [i | ni].
    - assert (p : dilate 0 B = closed_interval 0 0).
      { apply path_subset.
        - intros x d. strip_truncations. destruct d as [a [v q]].
          assert (z : x = 0) by (rewrite q; ring_paths). rewrite z. exact (Rle_refl 0, Rle_refl 0).
        - intros x [l u]. strip_truncations. destruct i as [a v].
          apply tr. exists a. split; [exact v |].
          refine (Rle_antisym _ _ u l @ _). ring_paths. }
      rewrite p. exact (borel_closed_interval 0 0).
    - assert (p : dilate 0 B = ⊥).
      { apply path_subset.
        - intros x d. strip_truncations. destruct d as [a [v q]]. destruct (ni (tr (a; v))).
        - intros x []. }
      rewrite p. exact measurable_bot.
  Qed.

End Dilate.

(** * 2. Lebesgue measure and the integral *)

Section DilateIntegral.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The image of Lebesgue measure under [x ↦ c x], for [c ≠ 0], is
      [|c⁻¹|] times Lebesgue measure. *)
  Lemma epushforward_dilate (c : R) (hc : c <> 0)
    : epushforward (fun x => c * x) lebesgue
      = (fun V => fin (Rabs (/ c)) (Rabs_pos _) * lebesgue V).
  Proof.
    apply path_forall. intro V. unfold epushforward. rewrite (preimage_scale c hc V).
    exact (lebesgue_outer_dilate (/ c) V).
  Qed.

  (** Axler's Exercise 3A.15(b): [∫ g(c x) dx = |c|⁻¹ ∫ g] for [c ≠ 0]. *)
  Theorem integral_dilate (c : R) (hc : c <> 0) (g : R -> R) `{!IsMeasurableMap g}
    : integral lebesgue (fun x => g (c * x)) = / Rabs c * integral lebesgue g.
  Proof.
    refine ((integral_pushforward (fun x => c * x) lebesgue g)^ @ _).
    rewrite (epushforward_dilate c hc).
    refine (integral_measure_scale lebesgue (Rabs (/ c); Rabs_pos _) g @ _).
    exact (ap (fun t => t * _) (Rabs_inv c hc)).
  Qed.

  (** [∫ g = |c| ∫ g(c x) dx]: Lebesgue measure is [|c|] times its
      image under [x ↦ c⁻¹ x]. *)
  Theorem lintegral_undilate (c : R) (hc : c <> 0) (g : R -> ennreal) `{!IsMeasurableMap g}
    : lintegral lebesgue g = fin (Rabs c) (Rabs_pos c) * lintegral lebesgue (fun x => g (c * x)).
  Proof.
    pose proof (epushforward_dilate (/ c) (DecField.decfield_inv_nonzero _ hc)) as e.
    rewrite (DecField.decfield_inv_inv _ hc) in e.
    assert (mg : IsMeasurableMap (fun x => g (c * x)))
      by exact (measurable_compose (fun x => c * x) g).
    rewrite <- (lintegral_measure_scale lebesgue (Rabs c; Rabs_pos c) (fun x => g (c * x))).
    change (fun A => inl (Rabs c; Rabs_pos c) * lebesgue A)
      with (fun V => fin (Rabs c) (Rabs_pos c) * lebesgue V).
    rewrite <- e, (lintegral_pushforward (fun x => / c * x) lebesgue (fun x => g (c * x))).
    apply ap. apply path_forall. intros x. apply ap.
    field_paths. exact (neq_not_Req _ _ hc).
  Qed.

  Lemma integrable_dilate (c : R) (hc : c <> 0) (g : R -> R) `{!IsIntegrable lebesgue g}
    : IsIntegrable lebesgue (fun x => g (c * x)).
  Proof.
    pose proof (integrable_measure_scale lebesgue (Rabs (/ c); Rabs_pos _) g) as i.
    pose proof (transport (fun mu => IsIntegrable mu g) (epushforward_dilate c hc)^ i) as j.
    cbv beta in j.    exact (integrable_of_pushforward (fun x => c * x) lebesgue g).
  Qed.

  (** The reflection [x ↦ -x] keeps the integral. *)
  Corollary integral_reflect (g : R -> R) `{!IsMeasurableMap g}
    : integral lebesgue (fun x => g (- x)) = integral lebesgue g.
  Proof.
    assert (n : (-1 : R) <> 0).
    { intro e. apply R1_neq_R0. refine (_ @ ap (fun t => - t) e @ _); ring_paths. }
    assert (e : (fun x => g (- x)) = (fun x => g (-1 * x))).
    { apply path_forall. intro x. apply ap. ring_paths. }
    rewrite e, (integral_dilate (-1) n g), Rabs_Ropp, Rabs_R1.
    pose proof (Rinv_l 1 R1_neq_R0) as i.
    refine (ap (fun t => t * _) (_ @ i) @ _); ring_paths.
  Qed.

End DilateIntegral.

(** * 3. Examples *)

Example epushforward_scale_at (c : R) (mu : (R -> HProp) -> ennreal) (V : R -> HProp)
  : epushforward (fun x : R => c * x) mu V = mu (fun x => V (c * x))
  := idpath.
