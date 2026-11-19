(** The freezing lemma. Let [f] be an independent sequence of
    variables in a measurable space [Z] (real random variables are the
    case [Z := R]), [s] a selection of its first [n] terms that leaves out
    [f j], and [W : X -> Y] a map measurable for the σ-algebra those
    selected terms generate. Then under [HasTrChoice 0 nat] the law of
    the pair [(W, f j)] is the product of the laws of [W] and [f j]
    ([freeze_law]), and for a measurable [φ] on [Y * Z] with
    [φ (W, f j)] integrable,
    [E φ (W, f j) = E_x E_w φ (W x, f j w)] ([freeze]): the value of
    [W] may be frozen while [f j] is integrated out alone. On rectangles
    the law of the pair is a product by IndependentSelection's
    [generated_select_independent]; ProductUnique's
    [prod_measure_unique_sub] extends this, without choice, to the sets
    the rectangles generate ([law_prod], for any map into a product),
    MeasureAgree turns it into equal integrals, and Fubini integrates
    over [f j]'s law first. The uniqueness runs on the product sets with
    measurable preimage, so [Y]'s σ-algebra may sit in a universe above
    [X]'s, as a sequence space measured through a generated σ-algebra
    of [X] does. The pair in the other order, [(f j, W)], has the
    product law too, and Fubini over [f j]'s law first gives
    [E φ (W, f j) = E_w E_x φ (W x, f j w)] ([freeze_r]); Fubini in
    the other order would take choice and put [Y] below [X] again.

    Original; van Handel, Probability in High Dimension (APC 550 notes,
    Princeton, version of 2016-12-21), section 3.2, uses this step
    without stating it, in the proof of McDiarmid's inequality
    (Theorem 3.11, p. 52): his bounds on the increments of the Doob
    martingale of [f (X₁, ..., Xₙ)] use that [Xₖ] is independent of the
    other variables.

    Contents:
    1. The law of a pair
    2. The law of [(W, f j)]
    3. Freezing
    4. Integrating the frozen term first

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  SigmaGenerated ExtendedReal ExtendedSeries ExtendedToReal Measure Integrable SigmaFinite
  ProductSigma ProductMeasure ProductUnique Fubini ChangeOfVariables MeasureAgree
  SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSelection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. The law of a pair *)

(** A map [h] into [S × T] whose law is [λ_S λ_T] on rectangles has the
    product law. The uniqueness runs on the product sets whose preimage
    under [h] is measurable: a σ-algebra on which both the law of [h]
    and the product are measures, whose universe is above those of [Z],
    [S] and [T]. So [S] may sit above [Z], as a sequence space read
    through a generated σ-algebra of [Z] does, and no choice is used. *)
Section PairLaw.

  Definition law_measurable
      {Z S T : Type} {H : Measurable Z} {H1 : Measurable S} {H3 : Measurable T} (h : Z -> S * T)
      : Measurable (S * T)
    := fun E => (is_measurable (preimage h E) * measurable_prod E)%type.

  Example law_measurable_at
      {Z S T : Type} {H : Measurable Z} {H1 : Measurable S} {H3 : Measurable T} (h : Z -> S * T)
      (E : S * T -> HProp)
    : law_measurable h E = (is_measurable (preimage h E) * measurable_prod E)%type
    := idpath.

  Definition issigmaalgebra_law `{ua : Univalence}
      {Z S T : Type} {H : Measurable Z} `{H0 : !IsSigmaAlgebra Z} {H1 : Measurable S}
      {H3 : Measurable T} (h : Z -> S * T) : @IsSigmaAlgebra (S * T) (law_measurable h).
  Proof.
    snapply Build_IsSigmaAlgebra.
    - intros U. exact _.
    - exact (measurable_bot, @measurable_bot _ measurable_prod issigmaalgebra_prod).
    - intros U V [m1 m2] c.
      exact (measurable_complement_of _ _ m1 (fun x => c (h x)),
             @measurable_complement_of _ measurable_prod issigmaalgebra_prod _ _ m2 c).
    - intros U mU.
      exact (measurable_sup _ (fun n => fst (mU n)),
             @measurable_sup _ measurable_prod issigmaalgebra_prod _ (fun n => snd (mU n))).
  Qed.

  Lemma law_rect
      {Z S T : Type} {H : Measurable Z} {H1 : Measurable S} {H3 : Measurable T} (h : Z -> S * T)
      (mh : forall U V, is_measurable U -> is_measurable V -> is_measurable (preimage h (rect U V)))
      (U : S -> HProp) (V : T -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : law_measurable h (rect U V).
  Proof. exact (mh U V mU mV, measurable_rect U V mU mV). Qed.

  Definition ismeasure_law `{ua : Univalence}
      {Z S T : Type} {H : Measurable Z} {H1 : Measurable S} {H3 : Measurable T}
      (m : (Z -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure m} (h : Z -> S * T)
      : IsMeasure (X := (S * T)) (H := law_measurable h) (epushforward h m)
    := ismeasure_epushforward (X := Z) (Y := S * T) (H0 := law_measurable h) h
       (IsMeasurableMap0 := fun E mE => fst mE) m (IsMeasure0 := _).

  (** [h] is measurable for the product σ-algebra read above
      [law_measurable], through it. *)
  Lemma measurable_law_map `{ua : Univalence}
      {Z S T : Type} {H : Measurable Z} `{H0 : !IsSigmaAlgebra Z} {H1 : Measurable S}
      {H3 : Measurable T} (h : Z -> S * T)
      (mh : forall U V, is_measurable U -> is_measurable V -> is_measurable (preimage h (rect U V)))
      : IsMeasurableMap h.
  Proof.
    intros E mE. refine (fst (@generated_least _ _ (law_measurable h) (issigmaalgebra_law h) _ E mE)).
    intros W [U [V [mU [mV p]]]]. destruct p. exact (law_rect h mh U V mU mV).
  Qed.

  Theorem law_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      {Z S T : Type} {H : Measurable Z} `{H0 : !IsSigmaAlgebra Z} {H1 : Measurable S}
      `{H2 : !IsSigmaAlgebra S} {H3 : Measurable T} `{H4 : !IsSigmaAlgebra T}
      (m : (Z -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure m} (h : Z -> S * T)
      (mh : forall U V, is_measurable U -> is_measurable V -> is_measurable (preimage h (rect U V)))
      (ls : (S -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure ls}
      (hls : forall U, is_measurable U -> ls U <> infty) (lt : (T -> HProp) -> ennreal)
      `{IsMeasure2 : !IsMeasure lt} (hlt : forall V, is_measurable V -> lt V <> infty)
      (hrect : forall U V, is_measurable U -> is_measurable V
             -> epushforward h m (rect U V) = ls U * lt V)
      (E : S * T -> HProp) (mE : measurable_prod E)
    : epushforward h m E = prod_measure ls lt E.
  Proof.
    exact (prod_measure_unique_sub ls hls lt hlt (law_measurable h) (issigmaalgebra_law h)
             (fun E mE => snd mE) (law_rect h mh) (epushforward h m) (ismeasure_law m h) hrect E mE).
  Qed.

End PairLaw.

Section Freezing.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) {Z : Type}
    `{IsSigmaAlgebra Z} (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentSeq P f) (s : nat -> Bool) (n j : nat) (hj : LeavesOut s n j) {Y : Type}
    `{IsSigmaAlgebra Y} (W : X -> Y)
    (mW : @IsMeasurableMap X Y (measurable_generated (select_event f s n)) _ W).

  Local Notation mu := (pmeasure P).

  (** * 2. The law of [(W, f j)] *)

  Local Instance measurable_freeze_map `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap W.
  Proof.
    intros A mA. exact (generated_least _ (measurable_select_event f hm s n) _ (mW A mA)).
  Qed.

  Local Instance measurable_freeze_var : IsMeasurableMap (f j) := hm j.

  Definition freeze_pair (x : X) : Y * Z := (W x, f j x).

  Example freeze_pair_snd (x : X) : snd (freeze_pair x) = f j x := idpath.


  Lemma law_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {T : Type} (g : X -> T) (V : T -> HProp) : epushforward g mu V <> infty.
  Proof. exact (of_real_ne_infty _). Qed.

  Lemma freeze_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (A : Y -> HProp) (B : Z -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : epushforward freeze_pair mu (rect A B) = epushforward W mu A * epushforward (f j) mu B.
  Proof.
    unfold epushforward, pmeasure.
    rewrite (of_real_mult_nonneg _ _ (probability_nonneg P _ (measurable_freeze_map A mA))).
    apply ap.
    exact (generated_select_independent P f hm hi s n j hj B mB (preimage W A) (mW A mA)).
  Qed.

  Lemma measurable_freeze_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : Y -> HProp) (B : Z -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : is_measurable (preimage freeze_pair (rect A B)).
  Proof. exact (measurable_pair W (f j) (rect A B) (measurable_rect A B mA mB)). Qed.

  Local Instance measurable_freeze_pair `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap freeze_pair
    := measurable_law_map freeze_pair measurable_freeze_rect.

  Theorem freeze_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (E : Y * Z -> HProp) (mE : measurable_prod E)
    : epushforward freeze_pair mu E
      = prod_measure (epushforward W mu) (epushforward (f j) mu) E.
  Proof.
    exact (law_prod mu freeze_pair measurable_freeze_rect (epushforward W mu) (fun U _ => law_finite W U)
             (epushforward (f j) mu) (fun V _ => law_finite (f j) V) freeze_rect E mE).
  Qed.

  (** * 3. Freezing *)

  Theorem freeze `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (phi : Y * Z -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : integral mu (fun x => phi (W x, f j x))
      = integral mu (fun x => integral mu (fun w => phi (W x, f j w))).
  Proof.
    set (lw := epushforward W mu). set (lv := epushforward (f j) mu).
    pose proof (integrable_pushforward freeze_pair mu phi (IsIntegrable0 := iphi)) as i1.
    pose proof (integrable_agree _ _ freeze_law phi) as i2.
    pose proof (fubini_integrable_l lw lv (exhaustion_finite lv (law_finite (f j) ⊤)) phi) as i3.
    assert (ms : forall y, IsMeasurableMap (fun z => phi (y, z)))
      by (intros y V mV; exact (measurable_section_l _ (mphi V mV) y)).
    refine ((integral_pushforward freeze_pair mu phi)^ @ _).
    refine (integral_agree _ _ freeze_law phi @ _).
    refine ((fubini_l lw lv (exhaustion_finite lv (law_finite (f j) ⊤)) phi)^ @ _).
    refine (integral_pushforward W mu (fun y => integral lv (fun z => phi (y, z))) @ _).
    apply ap. apply path_forall. intros x.
    exact (integral_pushforward (f j) mu (fun z => phi (W x, z))).
  Qed.

  (** The same in the notation of expectations. *)
  Corollary freeze_expectation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (phi : Y * Z -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : expectation P (fun x => phi (W x, f j x))
      = expectation P (fun x => expectation P (fun w => phi (W x, f j w))).
  Proof. exact (freeze phi mphi iphi). Qed.

  (** * 4. Integrating the frozen term first *)

  (** The pair in the other order, [(f j, W)], has the product law too,
      and Fubini over [f j]'s law first, which needs no choice, then
      integrates the frozen term last. *)
  Definition freeze_pair_swap (x : X) : Z * Y := swap_pair (freeze_pair x).

  Example freeze_pair_swap_at (x : X) : freeze_pair_swap x = (f j x, W x) := idpath.

  Lemma measurable_freeze_rect_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      (B : Z -> HProp) (A : Y -> HProp) (mB : is_measurable B)
    (mA : is_measurable A)
    : is_measurable (preimage freeze_pair_swap (rect B A)).
  Proof. exact (measurable_pair (f j) W (rect B A) (measurable_rect B A mB mA)). Qed.

  Local Instance measurable_freeze_pair_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap freeze_pair_swap
    := measurable_law_map freeze_pair_swap measurable_freeze_rect_swap.

  Lemma freeze_rect_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (B : Z -> HProp) (A : Y -> HProp) (mB : is_measurable B)
    (mA : is_measurable A)
    : epushforward freeze_pair_swap mu (rect B A)
      = epushforward (f j) mu B * epushforward W mu A.
  Proof.
    change (epushforward freeze_pair mu (preimage swap_pair (rect B A))
            = epushforward (f j) mu B * epushforward W mu A).
    rewrite (rect_swap B A), (freeze_rect A B mA mB). exact (ennreal_mult_comm _ _).
  Qed.

  Theorem freeze_law_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (E : Z * Y -> HProp) (mE : measurable_prod E)
    : epushforward freeze_pair_swap mu E
      = prod_measure (epushforward (f j) mu) (epushforward W mu) E.
  Proof.
    exact (law_prod mu freeze_pair_swap measurable_freeze_rect_swap
             (epushforward (f j) mu) (fun V _ => law_finite (f j) V)
             (epushforward W mu) (fun U _ => law_finite W U) freeze_rect_swap E mE).
  Qed.

  (** [E φ (W, f j) = E_w E_x φ (W x, f j w)]: the frozen term
      integrated over last. *)
  Theorem freeze_r `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (phi : Y * Z -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : integral mu (fun x => phi (W x, f j x))
      = integral mu (fun w => integral mu (fun x => phi (W x, f j w))).
  Proof.
    set (lw := epushforward W mu). set (lv := epushforward (f j) mu).
    set (psi := fun q : Z * Y => phi (swap_pair q)).
    assert (mpsi : IsMeasurableMap psi) by exact (measurable_compose swap_pair phi).
    change (integral mu (fun x => psi (freeze_pair_swap x))
            = integral mu (fun w => integral mu (fun x => phi (W x, f j w)))).
    pose proof (integrable_pushforward freeze_pair_swap mu psi (IsIntegrable0 := iphi)) as i1.
    pose proof (integrable_agree _ _ freeze_law_swap psi) as i2.
    pose proof (fubini_integrable_l lv lw (exhaustion_finite lw (law_finite W ⊤)) psi) as i3.
    assert (ms : forall z, IsMeasurableMap (fun y => psi (z, y)))
      by (intros z V mV; exact (measurable_section_l _ (mpsi V mV) z)).
    refine ((integral_pushforward freeze_pair_swap mu psi)^ @ _).
    refine (integral_agree _ _ freeze_law_swap psi @ _).
    refine ((fubini_l lv lw (exhaustion_finite lw (law_finite W ⊤)) psi)^ @ _).
    refine (integral_pushforward (f j) mu (fun z => integral lw (fun y => psi (z, y))) @ _).
    apply ap. apply path_forall. intros w.
    exact (integral_pushforward W mu (fun y => phi (y, f j w))).
  Qed.

  (** The two iterated integrals agree. *)
  Corollary freeze_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (phi : Y * Z -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : integral mu (fun x => integral mu (fun w => phi (W x, f j w)))
      = integral mu (fun w => integral mu (fun x => phi (W x, f j w))).
  Proof. exact ((freeze phi mphi iphi)^ @ freeze_r phi mphi iphi). Qed.

End Freezing.
