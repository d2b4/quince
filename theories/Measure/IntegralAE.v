(** Integrals and almost-everywhere equality. Markov's inequality in
    [[0, ∞]]: [t · mu {f > t} ≤ ∫ f]. So a measurable [f] into [[0, ∞]]
    with zero integral exceeds no [1/(n + 1)] off a countable union of
    null sets, and vanishes almost everywhere. Conversely the real
    integral, integrability, [Lᵖ] membership and the [Lᵖ] integral and
    norm all respect almost-everywhere equality. Together: for [0 < p],
    [‖f‖ₚ = 0] exactly when [f = 0] almost everywhere, and a
    non-negative integrable map of integral [0] vanishes almost
    everywhere.

    Original; Folland, *Real Analysis*, Proposition 2.16 and Theorem
    6.7 (the identification of functions equal almost everywhere), for
    the statements.

    Contents:
    1. Markov's inequality in [[0, ∞]]
    2. A zero integral vanishes almost everywhere
    3. Real integrals of almost everywhere equal functions
    4. A zero [Lᵖ] norm

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries Measure MeasureLimits MeasurableReal MeasurableExtended
  SimpleFunction SimpleIntegral SimpleRep Integral IntegralScaling Integrable LpIntegrable
  AlmostEverywhere.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section IntegralAE.

  (** * 1. Markov's inequality in [[0, ∞]] *)

  Definition level_above `{ua : Univalence} {X : Type} (f : X -> ennreal) (c : ennreal) : X -> HProp
    := complement (fun x => Build_HProp (f x ≤ c)).

  Example level_above_at `{ua : Univalence} {X : Type} (f : X -> ennreal) (c : ennreal) (x : X)
    : level_above f c x = Build_HProp (~ (f x ≤ c)) := idpath.

  Lemma measurable_level_above `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (f : X -> ennreal) `{!IsMeasurableMap f} (t : nonneg_real)
    : is_measurable (level_above f (inl t)).
  Proof. exact (measurable_compl _ (measurable_le_e f (inl t))). Qed.

  Theorem markov_e `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (f : X -> ennreal) `{!IsMeasurableMap f} (t : nonneg_real)
    : inl t * mu (level_above f (inl t)) ≤ lintegral mu f.
  Proof.
    pose (A := level_above f (inl t)).
    pose proof (measurable_level_above f t) as mA.
    assert (hv : forall x, srep_value ((t, A) :: nil) x ≤ f x).
    { intros x. cbn [srep_value]. rewrite ennreal_plus_zero_r.
      destruct (LEM (A x) _) as [a | a].
      - rewrite (indicator_in A x a), ennreal_mult_one_r. exact (ennreal_not_le _ _ a).
      - rewrite (indicator_out A x a), ennreal_mult_zero_r. exact (zero_le _). }
    refine (transitivity _ (le_lintegral mu f ((t, A) :: nil) (mA, tt) hv)).
    unfold srep_integral. cbn [srep_integral_on]. rewrite ennreal_plus_zero_r.
    rewrite (emeasure_ext mu (A ⊓ ⊤) A (fun x w => fst w) (fun x a => (a, tt))).
    exact (reflexivity _).
  Qed.

  (** * 2. A zero integral vanishes almost everywhere *)

  Definition inv_succ `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : nonneg_real
    := (/ INR (S n); Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))).

  Theorem ae_zero_of_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> ennreal) `{!IsMeasurableMap f}
    (z : lintegral mu f = 0)
    : ae mu (fun x => f x = 0).
  Proof.
    pose (U := fun n => level_above f (inl (inv_succ n))).
    pose proof (fun n => measurable_level_above f (inv_succ n)) as mU.
    assert (zU : forall n, mu (U n) = 0).
    { intros n. refine (ennreal_mult_pos_zero (inv_succ n) (Rinv_pos _ (INR_S_pos n)) _ _).
      exact (transport (fun s => _ ≤ s) z (markov_e mu f (inv_succ n))). }
    assert (zS : mu (sup U) = 0).
    { apply le_zero_eq. refine (transitivity (emeasure_countable_subadditive mu U mU) _).
      rewrite (esum_eventually_zero _ 0 (fun n _ => zU n)). exact (reflexivity _). }
    refine (Build_ae mu (sup U) (measurable_sup U mU) zS _).
    intros x n.
    assert (hx : forall k, f x ≤ inl (inv_succ k)).
    { intros k. pose proof (fun u => n (subset_sup_in U k x u)) as nk.
      revert nk. unfold U, level_above, complement. cbn.
      destruct (f x) as [s | []]; intros nk.
      - destruct (Rle_lt_dec s.1 (inv_succ k).1) as [l | l]; [exact l |].
        destruct (nk (fun l' => Rlt_not_le _ _ l l')).
      - destruct (nk (fun e => e)). }
    revert hx. destruct (f x) as [[s hs] | []]; intros hx.
    - destruct (Rle_lt_dec s 0) as [l | l].
      + exact (path_fin s 0 hs _ (Rle_antisym _ _ l hs)).
      + apply Empty_rec. refine (Trunc_rec _ (archimedes_inv s l)). intros [k hk].
        exact (Rlt_not_le _ _ hk (hx k)).
    - destruct (hx 0%nat).
  Qed.

  (** * 3. Real integrals of almost everywhere equal functions *)

  Lemma integral_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) (h : ae_eq mu f g) : integral mu f = integral mu g.
  Proof.
    unfold integral.
    rewrite (lintegral_ae_eq mu (fun x => of_real (f x)) (fun x => of_real (g x))
               (ae_mono mu _ _ (fun x e => ap of_real e) h)),
      (lintegral_ae_eq mu (fun x => of_real (- f x)) (fun x => of_real (- g x))
         (ae_mono mu _ _ (fun x e => ap (fun t => of_real (- t)) e) h)).
    reflexivity.
  Qed.

  Lemma integrable_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsIntegrable mu f} `{!IsMeasurableMap g}
    (h : ae_eq mu f g)
    : IsIntegrable mu g.
  Proof.
    split; [exact _ |].
    rewrite <- (lintegral_ae_eq mu (fun x => of_real (Rabs (f x))) _
                  (ae_mono mu _ _ (fun x e => ap (fun t => of_real (Rabs t)) e) h)).
    apply integrable_finite. exact _.
  Qed.

  Lemma lp_integral_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (f g : X -> R) (h : ae_eq mu f g)
    : lp_integral mu p f = lp_integral mu p g.
  Proof.
    exact (integral_ae_eq mu _ _ (ae_mono mu _ _ (fun x e => ap (fun t => power (Rabs t) p) e) h)).
  Qed.

  Lemma lp_norm_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (f g : X -> R) (h : ae_eq mu f g)
    : lp_norm mu p f = lp_norm mu p g.
  Proof. unfold lp_norm. rewrite (lp_integral_ae_eq mu p f g h). reflexivity. Qed.

  Lemma islp_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (f g : X -> R) `{!IsLp mu p f} `{!IsMeasurableMap g}
    (h : ae_eq mu f g)
    : IsLp mu p g.
  Proof.
    split; [exact _ |]. pose proof (measurable_power p hp g).
    exact (integrable_ae_eq mu (fun x => power (Rabs (f x)) p) _
             (ae_mono mu _ _ (fun x e => ap (fun t => power (Rabs t) p) e) h)).
  Qed.

  (** * 4. A zero [Lᵖ] norm *)

  Theorem ae_zero_of_lp_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (f : X -> R) `{!IsLp mu p f}
    (z : lp_integral mu p f = 0)
    : ae_eq mu f (fun _ => 0).
  Proof.
    pose (g := fun x => power (Rabs (f x)) p).
    assert (L : lintegral mu (fun x => of_real (g x)) = 0).
    { unfold lp_integral in z.
      rewrite (integral_nonneg_eq mu g (fun x => power_nonneg _ _)) in z.
      rewrite <- (of_real_to_real _ (integrable_pos mu g)), z. exact of_real_zero. }
    refine (ae_mono mu _ _ _ (ae_zero_of_lintegral mu _ L)). intros x e.
    pose proof (of_real_eq_zero _ (power_nonneg _ _) e) as e'.
    destruct (Rle_lt_dec (Rabs (f x)) 0) as [l | l].
    - exact (Rabs_eq_0 _ (Rle_antisym _ _ l (Rabs_pos _))).
    - pose proof (power_pos _ p l) as q. unfold g in e'. rewrite e' in q.
      destruct (Rlt_irrefl _ q).
  Qed.

  Corollary ae_zero_of_lp_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (f : X -> R) `{!IsLp mu p f}
    (z : lp_norm mu p f = 0)
    : ae_eq mu f (fun _ => 0).
  Proof.
    apply (ae_zero_of_lp_integral mu p hp f).
    pose proof (lp_integral_nonneg mu p f) as hI.
    destruct (Rle_lt_dec (lp_integral mu p f) 0) as [l | l].
    - exact (Rle_antisym _ _ l hI).
    - pose proof (power_pos _ (/ p) l) as q. unfold lp_norm in z. rewrite z in q.
      destruct (Rlt_irrefl _ q).
  Qed.

  Corollary lp_norm_of_ae_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (f : X -> R) (h : ae_eq mu f (fun _ => 0))
    : lp_norm mu p f = 0.
  Proof. rewrite (lp_norm_ae_eq mu p f _ h). exact (lp_norm_zero mu p). Qed.

  (** A non-negative integrable map of integral [0] vanishes almost
      everywhere: [p = 1] above. *)
  Corollary ae_zero_of_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsIntegrable mu f}
    (hf : forall x, 0 ≤ f x) (z : integral mu f = 0)
    : ae_eq mu f (fun _ => 0).
  Proof.
    pose proof (islp_one_of_integrable mu f).
    apply (ae_zero_of_lp_integral mu 1 Rlt_0_1 f).
    rewrite lp_integral_one.
    assert (e : (fun x => Rabs (f x)) = f)
      by (apply path_forall; intro x; exact (Rabs_pos_eq _ (hf x))).
    rewrite e. exact z.
  Qed.

End IntegralAE.
