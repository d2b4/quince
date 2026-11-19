(** Iterated integrals of non-negative functions. Let [g : X -> Y -> Z]
    pair points so that each slice [y ↦ V (g x y)] of a measurable
    [V ⊆ Z] is measurable, and let [ρ] be a measure on [Z] such that,
    for every measurable [E], the map [x ↦ ν(y ↦ E (g x y))] is
    measurable with integral [ρ(E)] against [μ]. Then for every
    measurable [f : Z -> [0, ∞]] the map [x ↦ ∫ f(g x y) dν(y)] is
    measurable and its integral against [μ] is [∫ f dρ]. The functions
    with both properties contain the indicators of measurable sets by
    hypothesis, are closed under finite multiples, sums and increasing
    suprema (by the scaling, additivity and monotone convergence
    theorems for both integrals), so contain every simple
    representation, and so every measurable [f], the supremum of its
    simple approximants. On [Z = X × Y], [g x y = (x, y)] integrates
    over [Y] first and [g y x = (x, y)] over [X] first, with no swap of
    the factors; a swap would move the product σ-algebra, generated
    over the universe below, up a universe.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.37 a),
    for the statement and the proof's order.

    Contents:
    1. Measurable maps into [[0, ∞]]
    2. Slices of measurable maps
    3. The iterated integral

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries ExtendedScaling Measure MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation
  SimpleIntegral SimpleRep SimpleStandard Integral IntegralAdditive IntegralScaling.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.

(** * 1. Measurable maps into [[0, ∞]] *)

(** The non-negative real [1], so that [inl one_nn] is [1]. *)
Definition one_nn `{ua : Univalence} : nonneg_real := (1; Rlt_le_incl _ _ Rlt_0_1).

Example inl_one_nn `{ua : Univalence} : inl one_nn = (1 : ennreal) := idpath.

Section Measurable.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  Theorem measurable_ennreal_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : nonneg_real) (f : X -> ennreal) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => inl c * f x).
  Proof.
    assert (e : forall x, sup_seq (fun n => of_real (c.1 * approx (f x) n)) = inl c * f x).
    { intros x. refine (_ @ ap (mult (inl c)) (sup_seq_approx (f x))).
      rewrite <- sup_seq_mult_l. apply ap. apply path_forall. intros n.
      exact (of_real_scale c _). }
    exact (transport IsMeasurableMap (path_forall _ _ e)
             (measurable_sup_seq (fun n x => of_real (c.1 * approx (f x) n)) (fun n => _))).
  Qed.

  Lemma measurable_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (mA : is_measurable A)
    : IsMeasurableMap (indicator A).
  Proof.
    exact (transport IsMeasurableMap
             (path_forall _ _ (fun x => ennreal_mult_one_l (indicator A x)))
             (measurable_scaled_indicator one_nn A mA)).
  Qed.

  Lemma lintegral_indicator_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (A : X -> HProp) (mA : is_measurable A)
    : lintegral mu (indicator A) = mu A.
  Proof.
    refine (_ @ lintegral_indicator mu one_nn A mA @ ennreal_mult_one_l _).
    apply lintegral_ext. intros x. cbn [srep_value].
    exact (ap (fun t => t + 0) (ennreal_mult_one_l _) @ ennreal_plus_zero_r _)^.
  Qed.

End Measurable.

(** * 2. Slices of measurable maps *)

(** Slices along a pairing [g : X -> Y -> Z] whose slices of measurable
    subsets are measurable, as [(x, y)] is for the product σ-algebra. *)
Lemma measurable_slice_map {X Y Z W : Type} `{Measurable Y} `{Measurable Z} `{Measurable W}
  (g : X -> Y -> Z) (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
  (f : Z -> W) `{!IsMeasurableMap f} (x : X)
  : IsMeasurableMap (fun y => f (g x y)).
Proof. intros V mV. exact (hg (preimage f V) (measurable_preimage V mV) x). Qed.

(** * 3. The iterated integral *)

(** The integral of [f(g(x, ·))] against [ν]. *)
Definition slice_lintegral `{lem : ExcludedMiddle} `{ua : Univalence} {X Y Z : Type} `{Measurable Y}
  (nu : (Y -> HProp) -> ennreal) (g : X -> Y -> Z) (f : Z -> ennreal) (x : X) : ennreal
  := lintegral nu (fun y => f (g x y)).

Example slice_lintegral_at `{lem : ExcludedMiddle} `{ua : Univalence} {X Y Z : Type} `{Measurable Y}
  (nu : (Y -> HProp) -> ennreal) (g : X -> Y -> Z) (f : Z -> ennreal) (x : X)
  : slice_lintegral nu g f x = lintegral nu (fun y => f (g x y)) := idpath.

(** For [g x y = (x, y)] the hypotheses below say that [ρ] is the
    product measure [E ↦ ∫ ν(E_x) dμ]; for [g y x = (x, y)] that it is
    [E ↦ ∫ μ(E^y) dν]. *)
Section Iterated.

  Context {X Y Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y} `{IsSigmaAlgebra Z} (g : X -> Y -> Z)
    (mu : (X -> HProp) -> ennreal) (nu : (Y -> HProp) -> ennreal) (rho : (Z -> HProp) -> ennreal).

  (** The functions for which the theorem holds. *)
  Local Notation good f := (prod (prod (IsMeasurableMap f)
                                       (IsMeasurableMap (slice_lintegral nu g f)))
                                 (lintegral mu (slice_lintegral nu g f) = lintegral rho f)).

  Local Instance ishprop_good `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Z -> ennreal) : IsHProp (good f).
  Proof. exact _. Qed.

  Lemma good_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (f f' : Z -> ennreal) (h : forall p, f p = f' p) (gf : good f) : good f'.
  Proof. destruct (path_forall _ _ h). exact gf. Qed.

  Lemma good_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      : good (fun _ : Z => (0 : ennreal)).
  Proof.
    refine (measurable_const_e 0, _, _).
    - refine (transport IsMeasurableMap _ (measurable_const_e 0)).
      apply path_forall. intros x. exact (lintegral_zero nu)^.
    - refine (_ @ lintegral_zero mu @ (lintegral_zero rho)^).
      apply (lintegral_ext mu). intros x. exact (lintegral_zero nu).
  Qed.

  Lemma good_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
      (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
      (E : Z -> HProp) (mE : is_measurable E) : good (indicator E).
  Proof.
    assert (e : slice_lintegral nu g (indicator E) = fun x => nu (fun y => E (g x y))).
    { apply path_forall. intros x.
      exact (lintegral_indicator_one nu (fun y => E (g x y)) (hg E mE x)). }
    refine (measurable_indicator E mE, _, _); rewrite e.
    - exact (hsec E mE).
    - exact (hrho E mE @ (lintegral_indicator_one rho E mE)^).
  Qed.

  Lemma good_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (c : nonneg_real) (f : Z -> ennreal) (gf : good f)
    : good (fun p => inl c * f p).
  Proof.
    destruct gf as [[mf ms] ef].
    assert (e : slice_lintegral nu g (fun p => inl c * f p)
                = fun x => inl c * slice_lintegral nu g f x).
    { apply path_forall. intros x. pose proof (measurable_slice_map g hg f x).
      exact (lintegral_scale nu c (fun y => f (g x y))). }
    refine (measurable_ennreal_scale c f, _, _); rewrite e.
    - exact (measurable_ennreal_scale c (slice_lintegral nu g f)).
    - rewrite (lintegral_scale mu c (slice_lintegral nu g f)), (lintegral_scale rho c f).
      rewrite ef. reflexivity.
  Qed.

  Lemma good_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (f h : Z -> ennreal) (gf : good f) (gh : good h)
    : good (fun p => f p + h p).
  Proof.
    destruct gf as [[mf sf] ef], gh as [[mh sh] eh].
    assert (e : slice_lintegral nu g (fun p => f p + h p)
                = fun x => slice_lintegral nu g f x + slice_lintegral nu g h x).
    { apply path_forall. intros x.
      pose proof (measurable_slice_map g hg f x). pose proof (measurable_slice_map g hg h x).
      exact (lintegral_plus nu (fun y => f (g x y)) (fun y => h (g x y))). }
    refine (measurable_ennreal_plus f h, _, _); rewrite e.
    - exact (measurable_ennreal_plus (slice_lintegral nu g f) (slice_lintegral nu g h)).
    - rewrite (lintegral_plus mu (slice_lintegral nu g f) (slice_lintegral nu g h)),
        (lintegral_plus rho f h).
      rewrite ef, eh. reflexivity.
  Qed.

  Lemma good_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (u : nat -> Z -> ennreal) (gu : forall n, good (u n))
    (inc : forall n p, u n p ≤ u (S n) p)
    : good (fun p => sup_seq (fun n => u n p)).
  Proof.
    pose proof (fun n => fst (fst (gu n))) as mu'. pose proof (fun n => snd (fst (gu n))) as su.
    assert (e : slice_lintegral nu g (fun p => sup_seq (fun n => u n p))
                = fun x => sup_seq (fun n => slice_lintegral nu g (u n) x)).
    { apply path_forall. intros x.
      exact (lintegral_sup_seq nu (fun n y => u n (g x y))
               (fun n => measurable_slice_map g hg (u n) x) (fun n y => inc n (g x y))). }
    refine (measurable_sup_seq u mu', _, _); rewrite e.
    - exact (measurable_sup_seq (fun n => slice_lintegral nu g (u n)) su).
    - rewrite (lintegral_sup_seq mu (fun n => slice_lintegral nu g (u n)) su
                 (fun n x => lintegral_mono nu _ _ (fun y => inc n (g x y)))).
      rewrite (lintegral_sup_seq rho u mu' inc).
      apply ap. apply path_forall. intros n. exact (snd (gu n)).
  Qed.

  Lemma good_srep `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
      (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
      (l : srep Z) (ml : srep_measurable l) : good (srep_value l).
  Proof.
    induction l as [| [c A] l IH]; [exact good_zero |].
    destruct ml as [mA ml].
    apply (good_plus hg); [apply (good_scale hg); exact (good_indicator hg hsec hrho A mA) | exact (IH ml)].
  Qed.

  Theorem good_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
      (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
      (f : Z -> ennreal) `{!IsMeasurableMap f} : good f.
  Proof.
    assert (ga : forall n, good (fun p => of_real (approx (f p) n))).
    { intros n. pose proof (simple_srep (fun p => approx (f p) n)) as r.
      strip_truncations. destruct r as [l [ml el]].
      exact (good_ext _ _ el (good_srep hg hsec hrho l ml)). }
    refine (good_ext _ _ (fun p => sup_seq_approx (f p)) (good_sup hg _ ga _)).
    intros n p. exact (approx_succ_e (f p) n).
  Qed.

  Theorem measurable_slice_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
      (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
      (f : Z -> ennreal) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => lintegral nu (fun y => f (g x y))).
  Proof. exact (snd (fst (good_measurable hg hsec hrho f))). Qed.

  Theorem lintegral_iterated `{lem : ExcludedMiddle} `{ua : Univalence}
      (hg : forall V, is_measurable V -> forall x, is_measurable (fun y => V (g x y)))
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{IsMeasure2 : !IsMeasure rho}
      (hsec : forall E : Z -> HProp, is_measurable E
            -> IsMeasurableMap (fun x => nu (fun y => E (g x y))))
      (hrho : forall E : Z -> HProp, is_measurable E
            -> lintegral mu (fun x => nu (fun y => E (g x y))) = rho E)
      (f : Z -> ennreal) `{!IsMeasurableMap f}
    : lintegral mu (fun x => lintegral nu (fun y => f (g x y))) = lintegral rho f.
  Proof. exact (snd (good_measurable hg hsec hrho f)). Qed.

End Iterated.
