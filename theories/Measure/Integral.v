(** The integral of a non-negative measurable function, and the
    monotone convergence theorem. The integral [lintegral mu f] of
    [f : X -> ennreal] is the supremum of the integrals of the measurable
    representations whose value lies below [f]; on the value of a
    representation it is that representation's integral (SimpleIntegral),
    and it is monotone. For an increasing sequence [u n] with supremum
    [f], a representation [l] below [f] and [a < 1], the sets [E n] where
    [a l ≤ u n] increase to the whole space, so by continuity from below
    the integrals of [a l] restricted to [E n], each at most the integral
    of [u n], increase to [a] times the integral of [l]; letting [a] tend
    to [1] gives the monotone convergence theorem.

    Original; Folland, *Real Analysis*, section 2.2 (the definition of
    the integral, Proposition 2.13 and the monotone convergence theorem
    2.14), for the statements.

    Contents:
    1. The integral
    2. The monotone convergence theorem

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice CompleteLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries ExtendedSupSet ExtendedScaling Measure MeasureLimits MeasurableExtended
  SimpleIntegral SimpleRep.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.

Section Integral.

  (** * 1. The integral *)

  Definition below_rep `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> ennreal) (s : ennreal) : Type
    := merely {l : srep X & ((srep_measurable l * (forall x, srep_value l x ≤ f x))
                             * (s = srep_integral mu l))%type}.

  Example below_rep_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f : X -> ennreal) (s : ennreal)
    : below_rep mu f s = merely {l : srep X & ((srep_measurable l * (forall x, srep_value l x ≤ f x))
                                            * (s = srep_integral mu l))%type} := idpath.

  Definition lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> ennreal) : ennreal := sup_set (below_rep mu f).

  Example lintegral_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> ennreal) : lintegral mu f = sup_set (below_rep mu f) := idpath.

  Lemma le_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> ennreal) (l : srep X) (ml : srep_measurable l)
    (h : forall x, srep_value l x ≤ f x) : srep_integral mu l ≤ (lintegral mu) f.
  Proof. exact (le_sup_set _ _ (tr (l; ((ml, h), idpath)))). Qed.

  Lemma lintegral_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f : X -> ennreal) (t : ennreal)
    (h : forall l, srep_measurable l -> (forall x, srep_value l x ≤ f x)
                   -> srep_integral mu l ≤ t)
    : lintegral mu f ≤ t.
  Proof.
    apply sup_set_le. intros s b. strip_truncations. destruct b as [l [[ml hl] e]].
    rewrite e. exact (h l ml hl).
  Qed.

  Theorem lintegral_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f g : X -> ennreal) (h : forall x, f x ≤ g x)
    : lintegral mu f ≤ (lintegral mu) g.
  Proof.
    apply (lintegral_le mu). intros l ml hl.
    exact (le_lintegral mu g l ml (fun x => transitivity (hl x) (h x))).
  Qed.

  Theorem lintegral_srep `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (l : srep X) (ml : srep_measurable l)
    : lintegral mu (srep_value l) = srep_integral mu l.
  Proof.
    apply (antisymmetry (≤)).
    - apply (lintegral_le mu). intros l' ml' h. exact (srep_integral_mono mu l' l ml' ml h).
    - exact (le_lintegral mu _ l ml (fun x => reflexivity _)).
  Qed.

  Corollary lintegral_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} : lintegral mu (fun _ => 0) = 0.
  Proof. exact (lintegral_srep mu nil tt). Qed.

  Corollary lintegral_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : nonneg_real) (A : X -> HProp) (mA : is_measurable A)
    : lintegral mu (srep_value ((c, A) :: nil)) = inl c * mu A.
  Proof.
    rewrite (lintegral_srep mu ((c, A) :: nil) (mA, tt)). unfold srep_integral.
    cbn [srep_integral_on].
    rewrite ennreal_plus_zero_r.
    exact (ap (fun t => inl c * t) (emeasure_ext mu _ _ (fun x w => fst w) (fun x a => (a, tt)))).
  Qed.

  (** * 2. The monotone convergence theorem *)

  Lemma srep_integral_restrict_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (l : srep X) (ml : srep_measurable l)
    (E E' : X -> HProp) (mE : is_measurable E) (mE' : is_measurable E') (s : subset E E')
    : srep_integral mu (srep_restrict E l) ≤ srep_integral mu (srep_restrict E' l).
  Proof.
    unfold srep_integral.
    induction l as [| [c A] l IH]; [exact (reflexivity _) |].
    destruct ml as [mA ml]. cbn [srep_restrict srep_integral_on].
    refine (ennreal_plus_le_compat _ _ _ _ _ (IH ml)).
    apply ennreal_mult_le_compat_l.
    refine (emeasure_mono mu _ _ _ _ (fun x w => ((fst (fst w), s x (snd (fst w))), tt))).
    - exact (measurable_meet _ _ (measurable_meet _ _ mA mE) measurable_top).
    - exact (measurable_meet _ _ (measurable_meet _ _ mA mE') measurable_top).
  Qed.

  Lemma srep_integral_restrict_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (l : srep X) (ml : srep_measurable l)
    (E : nat -> X -> HProp) (mE : forall n, is_measurable (E n))
    (inc : forall n, subset (E n) (E (S n))) (cov : forall x, merely {n : nat & E n x})
    : sup_seq (fun n => srep_integral mu (srep_restrict (E n) l)) = srep_integral mu l.
  Proof.
    induction l as [| [c A] l IH]; [exact (sup_seq_const 0) |].
    destruct ml as [mA ml].
    pose (U := fun n => (A ⊓ E n) ⊓ ⊤).
    assert (mU : forall n, is_measurable (U n))
      by (intros n; exact (measurable_meet _ _ (measurable_meet _ _ mA (mE n)) measurable_top)).
    assert (incU : forall n, mu (U n) ≤ mu (U (S n))).
    { intros n. refine (emeasure_mono mu _ _ (mU n) (mU (S n)) _).
      intros x w. exact ((fst (fst w), inc n x (snd (fst w))), tt). }
    change (sup_seq (fun n => inl c * mu (U n) + srep_integral mu (srep_restrict (E n) l))
            = inl c * mu (A ⊓ ⊤) + srep_integral mu l).
    rewrite (sup_seq_plus _ _ (fun n => ennreal_mult_le_compat_l _ _ _ (incU n))
               (fun n => (srep_integral_restrict_mono mu) l ml _ _ (mE n) (mE (S n)) (inc n))).
    rewrite sup_seq_mult_l, (IH ml). apply (ap (fun t => inl c * t + _)).
    refine (sup_seq_of_is_sup _ _ _).
    refine (transport (is_sup _) _ (emeasure_continuous_below mu U mU _)).
    - refine (emeasure_ext mu _ _ _ _).
      + intros x w. strip_truncations. destruct w as [n w]. exact (fst (fst w), tt).
      + intros x w. pose proof (cov x) as cx. strip_truncations. destruct cx as [n e].
        exact (tr (n; ((fst w, e), tt))).
    - intros n x w. exact ((fst (fst w), inc n x (snd (fst w))), tt).
  Qed.

  Lemma srep_value_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (l : srep X) (x : X) : {v : nonneg_real & srep_value l x = inl v}.
  Proof.
    induction l as [| [c A] l [v e]]; [exact (_; idpath) |].
    cbn [srep_value]. rewrite e.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (indicator_in A x a). exact (_; idpath).
    - rewrite (indicator_out A x na). exact (_; idpath).
  Qed.

  Lemma frac_mul_not_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (v : R) (vp : 0 < v) (vv : v ≤ (frac m).1 * v) : Empty.
  Proof.
    rewrite frac_eq in vv. pose proof (Rmult_lt_0_compat _ _ (Rinv_pos _ (INR_S_pos m)) vp) as pwv.
    assert (d : (1 - / INR (S m)) * v = v - / INR (S m) * v) by cring_paths.
    rewrite d in vv. linarith.
  Qed.

  (** A simple function below the supremum of a sequence, scaled by
      [frac m], lies below some term of the sequence. *)
  Lemma frac_eventually_below `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (u : nat -> X -> ennreal) (l : srep X) (m : nat) (x : X)
    (hl : srep_value l x ≤ sup_seq (fun n => u n x))
    : merely {n : nat & srep_value (srep_scale (frac m) l) x ≤ u n x}.
  Proof.
    destruct (LEM (merely {n : nat & srep_value (srep_scale (frac m) l) x ≤ u n x}) _)
      as [y | ny]; [exact y | apply Empty_rec].
    destruct (srep_value_fin l x) as [v ev].
    assert (all : forall n, u n x ≤ srep_value (srep_scale (frac m) l) x).
    { intros n. exact (ennreal_not_le _ _ (fun e => ny (tr (n; e)))). }
    pose proof (transitivity hl (sup_seq_le _ _ all)) as vv.
    rewrite srep_value_scale, ev in vv. change (v.1 ≤ (frac m).1 * v.1) in vv.
    destruct (Rle_lt_dec v.1 0) as [v0 | vp]; [| exact (frac_mul_not_ge m _ vp vv)].
    apply ny. refine (tr (0%nat; _)). rewrite srep_value_scale, ev.
    refine (transitivity _ (zero_le (u 0%nat x))). change ((frac m).1 * v.1 ≤ 0).
    rewrite (Rle_antisym _ _ v0 v.2).
    assert (z : (frac m).1 * 0 = 0) by cring_paths. rewrite z. exact (Rle_refl 0).
  Qed.

  Lemma srep_value_restrict_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (l : srep X) (f : X -> ennreal) (E : X -> HProp)
    (hE : forall x, E x -> srep_value l x ≤ f x) (x : X)
    : srep_value (srep_restrict E l) x ≤ f x.
  Proof.
    destruct (LEM (E x) _) as [e | ne].
    - rewrite (srep_value_restrict_in _ _ x e). exact (hE x e).
    - rewrite (srep_value_restrict_out _ _ x ne). exact (zero_le _).
  Qed.

  Theorem lintegral_sup_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (u : nat -> X -> ennreal) (hu : forall n, IsMeasurableMap (u n))
    (inc : forall n x, u n x ≤ u (S n) x)
    : lintegral mu (fun x => sup_seq (fun n => u n x)) = sup_seq (fun n => (lintegral mu) (u n)).
  Proof.
    apply (antisymmetry (≤)).
    2:{ apply sup_seq_le. intros n. apply (lintegral_mono mu). intros x.
        exact (le_sup_seq (fun n => u n x) n). }
    apply (lintegral_le mu). intros l ml hl. apply le_of_frac. intros m.
    pose (la := srep_scale (frac m) l). pose proof (srep_measurable_scale (frac m) l ml) as mla.
    pose proof (measurable_srep_value la mla).
    pose (E := fun n x => Build_HProp (srep_value la x ≤ u n x)).
    assert (mE : forall n, is_measurable (E n)).
    { intros n. pose proof (hu n). exact (measurable_le_fun (srep_value la) (u n)). }
    change (inl (frac m) * srep_integral mu l ≤ sup_seq (fun n => (lintegral mu) (u n))).
    rewrite <- (srep_integral_scale mu (frac m) l).
    rewrite <- (srep_integral_restrict_sup mu la mla E mE (fun n x e => transitivity e (inc n x))
                 (fun x => frac_eventually_below u l m x (hl x))).
    apply sup_seq_mono. intros n.
    exact (le_lintegral mu _ _ (srep_measurable_restrict _ (mE n) _ mla)
             (srep_value_restrict_le la (u n) (E n) (fun x e => e))).
  Qed.

End Integral.
