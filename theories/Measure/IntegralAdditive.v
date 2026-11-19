(** Additivity of the integral of non-negative functions, and Fatou's
    lemma. On simple functions the integral is additive, since the
    concatenation of two representations represents the sum
    (SimpleIntegral, SimpleRep). A measurable [f : X -> ennreal] is the
    supremum of its increasing simple approximants (SimpleApproximation),
    so by the monotone convergence theorem the integral of [f + g] is the
    supremum of the integrals of the sums of the approximants of [f] and
    [g], that is the sum of the integrals of [f] and [g]. The infima of
    the tails of a sequence of measurable functions are measurable and
    increase to its lower limit; monotone convergence then gives Fatou's
    lemma.

    Original; Folland, *Real Analysis*, section 2.2 (Proposition 2.15
    for finite sums, and Fatou's lemma 2.18), for the statements.

    Contents:
    1. Additivity
    2. Infima of measurable functions
    3. Fatou's lemma

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries ExtendedSupSet Measure MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation SimpleIntegral SimpleRep SimpleStandard Integral.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.

Section Additive.

  (** * 1. Additivity *)

  Lemma lintegral_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f g : X -> ennreal) (h : forall x, f x = g x)
    : lintegral mu f = lintegral mu g.
  Proof. exact (ap (lintegral mu) (path_forall _ _ h)). Qed.

  Lemma lintegral_simple_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (g h : X -> R) `{!IsSimple g} `{!IsSimple h}
    : lintegral mu (fun x => of_real (g x) + of_real (h x))
      = lintegral mu (fun x => of_real (g x)) + lintegral mu (fun x => of_real (h x)).
  Proof.
    pose proof (simple_srep g) as rg. pose proof (simple_srep h) as rh.
    strip_truncations. destruct rg as [l [ml el]], rh as [l' [ml' el']].
    rewrite <- (lintegral_ext mu _ _ el), <- (lintegral_ext mu _ _ el').
    rewrite <- (lintegral_ext mu (srep_value (l ++ l')) _
                  (fun x => srep_value_app l l' x @ ap011 plus (el x) (el' x))).
    rewrite (lintegral_srep mu _ (srep_measurable_app l l' ml ml')), (lintegral_srep mu _ ml),
      (lintegral_srep mu _ ml').
    exact (srep_integral_app mu l l').
  Qed.

  Lemma lintegral_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral mu f = sup_seq (fun n => lintegral mu (fun x => of_real (approx (f x) n))).
  Proof.
    rewrite <- (lintegral_sup_seq mu (fun n x => of_real (approx (f x) n)) (fun n => _)
                  (fun n x => approx_succ_e (f x) n)).
    apply (lintegral_ext mu). intros x. exact (sup_seq_approx (f x))^.
  Qed.

  Theorem lintegral_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> ennreal) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : lintegral mu (fun x => f x + g x) = lintegral mu f + lintegral mu g.
  Proof.
    pose (u := fun n x => of_real (approx (f x) n) + of_real (approx (g x) n)).
    assert (e : forall x, f x + g x = sup_seq (fun n => u n x)).
    { intros x. unfold u.
      rewrite (sup_seq_plus _ _ (approx_succ_e (f x)) (approx_succ_e (g x))).
      exact (ap011 plus (sup_seq_approx (f x)) (sup_seq_approx (g x)))^. }
    rewrite (lintegral_ext mu _ _ e).
    rewrite (lintegral_sup_seq mu u (fun n => measurable_ennreal_plus _ _)
               (fun n x => ennreal_plus_le_compat _ _ _ _ (approx_succ_e (f x) n)
                             (approx_succ_e (g x) n))).
    unfold u. rewrite (lintegral_approx mu f), (lintegral_approx mu g).
    rewrite <- sup_seq_plus.
    - apply ap. apply path_forall. intros n. exact (lintegral_simple_plus mu _ _).
    - intros n. apply lintegral_mono. intros x. exact (approx_succ_e (f x) n).
    - intros n. apply lintegral_mono. intros x. exact (approx_succ_e (g x) n).
  Qed.

  (** * 2. Infima of measurable functions *)

  (** [inf_e s ≤ t], for [t] finite, holds exactly when some [s k] lies
      below each [t + 1 / (m + 1)]. *)
  Lemma inv_succ_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nonneg_real) (m : nat) : 0 ≤ t.1 + / INR (S m).
  Proof. pose proof (Rinv_pos _ (INR_S_pos m)). pose proof (t.2 : 0 ≤ t.1). linarith. Qed.

  Lemma inf_e_le_of_below `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : nat -> ennreal) (t : nonneg_real)
    (a : forall m, merely {k : nat & ~ (of_real (t.1 + / INR (S m)) ≤ s k)})
    : inf_e s ≤ inl t.
  Proof.
    assert (hb : forall m, inf_e s ≤ fin (t.1 + / INR (S m)) (inv_succ_nonneg t m)).
    { intros m. pose proof (a m) as am. strip_truncations. destruct am as [k nk].
      rewrite <- of_real_fin. exact (transitivity (inf_e_le _ k) (ennreal_not_le _ _ nk)). }
    clear a. destruct (inf_e s) as [z | []]; [| exact (Empty_rec (hb 0%nat))].
    change (z.1 ≤ t.1). destruct (Rle_lt_dec z.1 t.1) as [l | l]; [exact l |].
    assert (pz : 0 < z.1 - t.1) by linarith.
    pose proof (archimedes_inv _ pz) as an. strip_truncations. destruct an as [m hm].
    pose proof (hb m) as hz. change (z.1 ≤ t.1 + / INR (S m)) in hz.
    change (/ INR (S m) < z.1 - t.1) in hm. apply Empty_rec. linarith.
  Qed.

  Lemma below_of_inf_e_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : nat -> ennreal) (t : nonneg_real) (le : inf_e s ≤ inl t) (m : nat)
    : merely {k : nat & ~ (of_real (t.1 + / INR (S m)) ≤ s k)}.
  Proof.
    destruct (LEM (merely {k : nat & ~ (of_real (t.1 + / INR (S m)) ≤ s k)}) _) as [y | ny];
      [exact y | apply Empty_rec].
    assert (all : forall k, of_real (t.1 + / INR (S m)) ≤ s k).
    { intros k. destruct (LEM (of_real (t.1 + / INR (S m)) ≤ s k) _) as [p | np]; [exact p |].
      elim (ny (tr (k; np))). }
    pose proof (transitivity (le_inf_e _ _ all) le) as c.
    rewrite (of_real_fin _ (inv_succ_nonneg t m)) in c. change (t.1 + / INR (S m) ≤ t.1) in c.
    pose proof (Rinv_pos _ (INR_S_pos m)). linarith.
  Qed.

  Theorem measurable_inf_e `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (u : nat -> X -> ennreal) (hu : forall n, IsMeasurableMap (u n))
    : IsMeasurableMap (fun x => inf_e (fun n => u n x)).
  Proof.
    apply measurable_ennreal_of_le. intros t.
    refine (measurable_ext (inf_seq (fun m => sup (fun k x =>
              Build_HProp (~ (of_real (t.1 + / INR (S m)) ≤ u k x))))) _
              (fun x => inf_e_le_of_below (fun n => u n x) t)
              (fun x le => below_of_inf_e_le (fun n => u n x) t le) _).
    apply measurable_inf_seq. intros m. apply measurable_sup. intros k.
    exact (measurable_below_real (u k) _).
  Qed.

  (** * 3. Fatou's lemma *)

  Theorem fatou `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (u : nat -> X -> ennreal) (hu : forall n, IsMeasurableMap (u n))
    : lintegral mu (fun x => liminf_e (fun n => u n x))
      ≤ liminf_e (fun n => lintegral mu (u n)).
  Proof.
    pose (g := fun n x => inf_e (fun k => u (k + n)%nat x)).
    assert (inc : forall n x, g n x ≤ g (S n) x).
    { intros n x. apply le_inf_e. intros k. unfold g.
      refine (transport (fun i => inf_e (fun k => u (k + n)%nat x) ≤ u i x)
                (nat_add_succ_r k n)^ _).
      exact (inf_e_le (fun k => u (k + n)%nat x) (S k)). }
    unfold liminf_e.
    rewrite (lintegral_sup_seq mu g (fun n => measurable_inf_e (fun k => u (k + n)%nat)
                                                  (fun k => hu _)) inc).
    apply sup_seq_mono. intros n. apply le_inf_e. intros k.
    apply lintegral_mono. intros x. exact (inf_e_le (fun k => u (k + n)%nat x) k).
  Qed.

End Additive.
