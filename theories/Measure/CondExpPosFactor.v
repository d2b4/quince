(** A [G]-measurable factor comes out of the conditional expectation of
    a non-negative function, in integral form. For [g] a conditional
    expectation of [f] given [G] (CondExpPos) and a [G]-measurable
    [h : X → [0, ∞]], [∫ g h = ∫ f h]: on the indicators of the sets of
    [G] this is the defining property, it passes to finite combinations
    of them by additivity and scaling of the integral, and to [h] by the
    simple approximants and monotone convergence. Only the equality of
    the integrals of [f] and [g] over the sets of [G] is used, not that
    [g] is [G]-measurable, so the factor law is stated first for any two
    measurable maps with that equality ([lintegral_factor_of_sets]), as
    [Measure/CondExpRealFactor] needs for the parts of a real function.
    Hence a conditional expectation bounded by [c] almost everywhere
    gives [∫ f h ≤ c ∫ h], and [c g] is a conditional expectation of
    [c f] for a constant [c]. The same approximants make the product of two
    measurable maps to [[0, ∞]] measurable.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([NonNegCondexp_factor_out], lines 6032-6075 read; the module names
    no author; IBM's FormalML project).
    Changes: the integrals of the two sides against [h] in place of the
    equation of conditional expectations; [h] valued in [[0, ∞]];
    proved from the defining property directly rather than from the
    uniqueness of the conditional expectation.

    Contents:
    1. Products with representations, and products of measurable maps
    2. Equal integrals over the sets of [G]
    3. The factor

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`NonNegCondexp_factor_out`, lines 6032-6075 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal Measure MeasurableExtended SimpleFunction SimpleIntegral
  SimpleApproximation SimpleRep SimpleStandard Integral IntegralAdditive IntegralScaling
  AlmostEverywhere ExtendedSup ExtendedSeries ExtendedScaling ExtendedSets SigmaFinite
  IteratedIntegral CondExpPos.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section Factor.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  (** * 1. Products with representations *)

  Lemma mult_srep_cons `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : X -> ennreal) (c : nonneg_real) (A : X -> HProp) (l : srep X) (x : X)
    : g x * srep_value ((c, A) :: l) x = inl c * (g x * indicator A x) + g x * srep_value l x.
  Proof.
    cbn [srep_value]. rewrite ennreal_mult_plus_distr_l. apply (ap (fun w => w + _)).
    rewrite ennreal_mult_assoc, (ennreal_mult_comm (g x) (inl c)). exact (ennreal_mult_assoc _ _ _)^.
  Qed.

  Lemma measurable_mult_srep `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : X -> ennreal) `{!IsMeasurableMap g} (l : srep X)
    (ml : srep_measurable l) : IsMeasurableMap (fun x => g x * srep_value l x).
  Proof.
    induction l as [| [c A] l IH].
    - refine (transport IsMeasurableMap (path_forall _ _ (fun x => (ennreal_mult_zero_r (g x))^)) _).
    - refine (transport IsMeasurableMap (path_forall _ _ (fun x => (mult_srep_cons g c A l x)^)) _).
      pose proof (measurable_mult_indicator g A (fst ml)). pose proof (IH (snd ml)).
      pose proof (measurable_ennreal_scale c (fun x => g x * indicator A x)).
      exact (measurable_ennreal_plus _ _).
  Qed.

  (** The product of two measurable maps to [[0, ∞]] is measurable: the second is the supremum
      of its simple approximants. *)
  Lemma measurable_ennreal_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (k h : X -> ennreal) `{!IsMeasurableMap k} `{!IsMeasurableMap h}
    : IsMeasurableMap (fun x => k x * h x).
  Proof.
    assert (e : forall x, k x * h x = sup_seq (fun n => k x * of_real (approx (h x) n))).
    { intros x. refine (ap (mult (k x)) (sup_seq_approx (h x))^ @ ennreal_mult_comm _ _ @ _).
      refine ((sup_seq_mult_r _ _)^ @ _). apply ap. apply path_forall. intros n.
      exact (ennreal_mult_comm _ _). }
    refine (transport IsMeasurableMap (path_forall _ _ (fun x => (e x)^)) _).
    refine (measurable_sup_seq (fun n x => k x * of_real (approx (h x) n)) (fun n => _)).
    pose proof (simple_srep (fun x => approx (h x) n)) as r. strip_truncations.
    destruct r as [l [ml el]].
    exact (transport IsMeasurableMap (path_forall _ _ (fun x => ap (mult (k x)) (el x)))
             (measurable_mult_srep k l ml)).
  Qed.

  Lemma srep_measurable_of_sub (l : srep X) (ml : @srep_measurable X G l) : srep_measurable l.
  Proof.
    induction l as [| [c A] l IH]; [exact tt |].
    exact (sub A (fst ml), IH (snd ml)).
  Qed.

  (** * 2. Equal integrals over the sets of [G] *)

  (** Two measurable maps to [[0, ∞]] with the same integral over every
      set of [G] have the same integral against every [G]-measurable
      factor; neither need be [G]-measurable. *)
  Section Sets.

  Context (f g : X -> ennreal).

  (** Finite combinations of indicators of sets of [G]. *)
  Lemma lintegral_srep_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{IsMeasurableMap1 : !IsMeasurableMap g}
      (hs : forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                         = lintegral mu (fun x => f x * indicator A x))
      (l : srep X) (ml : @srep_measurable X G l)
    : lintegral mu (fun x => g x * srep_value l x) = lintegral mu (fun x => f x * srep_value l x).
  Proof.
    induction l as [| [c A] l IH].
    - apply (ap (lintegral mu)). apply path_forall. intros x. cbn.
      exact (ennreal_mult_zero_r _ @ (ennreal_mult_zero_r _)^).
    - pose proof (sub A (fst ml)) as mA. pose proof (srep_measurable_of_sub l (snd ml)) as ml'.
      pose proof (measurable_mult_indicator g A mA). pose proof (measurable_mult_indicator f A mA).
      pose proof (measurable_mult_srep g l ml'). pose proof (measurable_mult_srep f l ml').
      pose proof (measurable_ennreal_scale c (fun x => g x * indicator A x)).
      pose proof (measurable_ennreal_scale c (fun x => f x * indicator A x)).
      rewrite (lintegral_ext mu _ _ (mult_srep_cons g c A l)), (lintegral_ext mu _ _ (mult_srep_cons f c A l)).
      rewrite (lintegral_plus mu (fun x => inl c * (g x * indicator A x))),
        (lintegral_plus mu (fun x => inl c * (f x * indicator A x))).
      2-5: assumption.
      rewrite (lintegral_scale mu c (fun x => g x * indicator A x)),
        (lintegral_scale mu c (fun x => f x * indicator A x)).
      rewrite (hs A (fst ml)), (IH (snd ml)). reflexivity.
  Qed.

  Theorem lintegral_factor_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{IsMeasurableMap1 : !IsMeasurableMap g}
      (hs : forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                         = lintegral mu (fun x => f x * indicator A x))
      (h : X -> ennreal) (mh : @IsMeasurableMap X ennreal G _ h)
    : lintegral mu (fun x => g x * h x) = lintegral mu (fun x => f x * h x).
  Proof.
    assert (e : forall (k : X -> ennreal) x,
               k x * h x = sup_seq (fun n => k x * of_real (approx (h x) n))).
    { intros k x. refine (ap (mult (k x)) (sup_seq_approx (h x))^ @ ennreal_mult_comm _ _ @ _).
      refine ((sup_seq_mult_r _ _)^ @ _). apply ap. apply path_forall. intros n.
      exact (ennreal_mult_comm _ _). }
    pose proof (measurable_of_sub G sub h mh).
    assert (mk : forall (k : X -> ennreal) `{!IsMeasurableMap k} n,
               IsMeasurableMap (fun x => k x * of_real (approx (h x) n))).
    { intros k mk n. pose proof (simple_srep (fun x => approx (h x) n)) as r. strip_truncations.
      destruct r as [l [ml el]].
      exact (transport IsMeasurableMap (path_forall _ _ (fun x => ap (mult (k x)) (el x)))
               (measurable_mult_srep k l ml)). }
    assert (inc : forall (k : X -> ennreal) n x,
               k x * of_real (approx (h x) n) ≤ k x * of_real (approx (h x) (S n))).
    { intros k n x. exact (ennreal_mult_le_compat_l _ _ _ (approx_succ_e (h x) n)). }
    rewrite (lintegral_ext mu _ _ (e g)), (lintegral_ext mu _ _ (e f)).
    rewrite (lintegral_sup_seq mu _ (mk g _) (inc g)), (lintegral_sup_seq mu _ (mk f _) (inc f)).
    apply ap. apply path_forall. intros n.
    pose proof (@simple_srep X G sG _ _ (fun x => approx (h x) n)
                  (issimple_approx (H := G) (IsSigmaAlgebra0 := sG) h (IsMeasurableMap0 := mh) n)) as r. strip_truncations.
    destruct r as [l [ml el]].
    rewrite <- (lintegral_ext mu _ _ (fun x => ap (mult (g x)) (el x))),
      <- (lintegral_ext mu _ _ (fun x => ap (mult (f x)) (el x))).
    exact (lintegral_srep_of_sets hs l ml).
  Qed.

  End Sets.

  (** * 3. The factor *)

  Context (f g : X -> ennreal).

  Local Instance measurable_cond_exp_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : is_cond_exp_pos mu G f g) : IsMeasurableMap g
    := measurable_of_sub G sub g (fst hg).

  (** The defining property, for finite combinations of indicators of sets of [G]. *)
  Lemma cond_exp_pos_srep `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap f}
      (hg : is_cond_exp_pos mu G f g) (l : srep X) (ml : @srep_measurable X G l)
    : lintegral mu (fun x => g x * srep_value l x) = lintegral mu (fun x => f x * srep_value l x).
  Proof. pose proof (measurable_cond_exp_pos hg). exact (lintegral_srep_of_sets f g (snd hg) l ml). Qed.

  Theorem cond_exp_pos_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap f}
      (hg : is_cond_exp_pos mu G f g) (h : X -> ennreal) (mh : @IsMeasurableMap X ennreal G _ h)
    : lintegral mu (fun x => g x * h x) = lintegral mu (fun x => f x * h x).
  Proof. pose proof (measurable_cond_exp_pos hg). exact (lintegral_factor_of_sets f g (snd hg) h mh). Qed.

  (** A conditional expectation below [c] almost everywhere. *)
  Corollary cond_exp_pos_factor_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap f}
      (hg : is_cond_exp_pos mu G f g) (h : X -> ennreal) (mh : @IsMeasurableMap X ennreal G _ h)
    (c : nonneg_real) (hc : ae mu (fun x => g x ≤ inl c))
    : lintegral mu (fun x => f x * h x) ≤ inl c * lintegral mu h.
  Proof.
    pose proof (measurable_of_sub G sub h mh). pose proof (measurable_cond_exp_pos hg).
    rewrite <- (cond_exp_pos_factor hg h mh), <- (lintegral_scale mu c h).
    exact (lintegral_ae_le mu _ _
             (ae_mono mu _ _ (fun x w => ennreal_mult_le_compat_r _ _ _ w) hc)).
  Qed.

  (** A constant comes out: [c g] is a conditional expectation of [c f]. *)
  Corollary cond_exp_pos_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasurableMap0 : !IsMeasurableMap f}
      (hg : is_cond_exp_pos mu G f g) (c : nonneg_real)
    : is_cond_exp_pos mu G (fun x => inl c * f x) (fun x => inl c * g x).
  Proof.
    refine (@measurable_ennreal_scale X G sG _ _ c g (fst hg), fun A gA => _).
    pose proof (sub A gA) as mA. pose proof (measurable_cond_exp_pos hg).
    pose proof (measurable_mult_indicator g A mA). pose proof (measurable_mult_indicator f A mA).
    rewrite <- !(lintegral_ext mu _ _ (fun x => ennreal_mult_assoc (inl c) _ (indicator A x))).
    rewrite (lintegral_scale mu c (fun x => g x * indicator A x)),
      (lintegral_scale mu c (fun x => f x * indicator A x)).
    exact (ap (mult (inl c)) (snd hg A gA)).
  Qed.

End Factor.

(** The indicator of a set of [G] as the factor gives back the defining property. *)
Example cond_exp_pos_factor_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  (G : (X -> HProp) -> Type) (f g : X -> ennreal) (hg : is_cond_exp_pos mu G f g) (A : X -> HProp)
  (gA : G A)
  : lintegral mu (fun x => g x * indicator A x) = lintegral mu (fun x => f x * indicator A x)
  := snd hg A gA.
