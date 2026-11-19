(** Set integrals agreeing on a π-system. For integrable [f] and [g]
    with the same integral, the measurable sets [A] with
    [∫_A f = ∫_A g] form a λ-system ([islambdasystem_set_int_agree]):
    over a complement the integral is the whole integral less that over
    the set, and over a countable disjoint union it is the limit of the
    integrals over the finite unions, by dominated convergence. So by
    Dynkin's theorem, integrals agreeing on a π-system of measurable sets
    agree on every set of the σ-algebra it generates
    ([set_int_agree_generated]), the step of Durrett's proof of Theorem
    4.6.8 (the Lévy upward theorem) from the union of a filtration to the
    σ-algebra it generates.

    Original, following Durrett, *Probability: Theory and Examples*, 5th
    edition (version of January 11, 2019), the proof of Theorem 4.6.8,
    p. 247.

    Contents:
    1. The λ-system
    2. Dynkin's theorem for set integrals

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Abs Dist.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated Borel ExtendedReal
  Measure FiniteMeasure MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence
  IntegrableSets PiLambda Dynkin.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section SetIntegralAgree.

  (** * 1. The λ-system *)

  Definition set_int_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f g : X -> R)
      (A : X -> HProp) : Type
    := is_measurable A
       * (integral mu (fun x => f x * rind A x) = integral mu (fun x => g x * rind A x)).

  Example set_int_agree_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f g : X -> R) (A : X -> HProp)
    : set_int_agree mu f g A
      = prod (is_measurable A)
          (integral mu (fun x => f x * rind A x) = integral mu (fun x => g x * rind A x))
    := idpath.

  (** The integral over the complement [V] of [U]. *)
  Lemma set_int_complement `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (k : X -> R) `{!IsIntegrable mu k} (U V : X -> HProp)
    (mU : is_measurable U) (c : forall x, V x <-> ~ U x)
    : integral mu (fun x => k x * rind V x) = integral mu k - integral mu (fun x => k x * rind U x).
  Proof.
    pose proof (integrable_mult_rind mu k U mU).
    rewrite <- (integral_minus mu _ _). apply ap. apply path_forall. intros x.
    destruct (LEM (U x) _) as [u | nu].
    - rewrite (rind_in U x u), (rind_out V x (fun v => fst (c x) v u)). cring_paths.
    - rewrite (rind_out U x nu), (rind_in V x (snd (c x) nu)). cring_paths.
  Qed.

  (** The integral over a finite union of disjoint sets, in the limit. *)
  Lemma set_int_union_upto_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (k : X -> R) `{!IsIntegrable mu k} (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n))
    : Un_cv (fun n => integral mu (fun x => k x * rind (union_upto U n) x))
        (integral mu (fun x => k x * rind (sup U) x)).
  Proof.
    pose proof (fun n => measurable_rind _ (measurable_union_upto U mU n)).
    pose proof (measurable_rind _ (measurable_sup U mU)).
    refine (dominated_convergence mu (fun n x => k x * rind (union_upto U n) x) (fun n => _) _
              _ (fun x => Rabs (k x)) (fun n x => abs_mult_rind_le (k x) _ x)).
    intros x eps he. destruct (LEM (sup U x) _) as [w | nw].
    - strip_truncations. destruct w as [N u].
      refine (tr (N; fun n hn => _)). unfold Rdist.
      rewrite (rind_in (sup U) x (tr (N; u))), (rind_in _ x (union_upto_mono U N n hn x (subset_union_upto_in U N x u))).
      assert (e : k x * 1 - k x * 1 = 0) by cring_paths. rewrite e, Rabs_R0. exact he.
    - refine (tr (O; fun n _ => _)). unfold Rdist.
      rewrite (rind_out _ x nw), (rind_out _ x (fun v => nw (subset_union_upto_sup U n x v))).
      assert (e : k x * 0 - k x * 0 = 0) by cring_paths. rewrite e, Rabs_R0. exact he.
  Qed.

  Lemma set_int_agree_disjoint_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f g : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu f} `{IsIntegrable1 : !IsIntegrable mu g}
      (U : nat -> X -> HProp) (aU : forall n, (set_int_agree mu f g) (U n))
    (d : Disjoint U)
    : set_int_agree mu f g (sup U).
  Proof.
    pose (mU := fun n => fst (aU n)).
    assert (au : forall n, (set_int_agree mu f g) (union_upto U n)).
    { intros n. induction n as [| n IH]; [exact (aU O) |].
      destruct IH as [mW eW]. destruct (aU (S n)) as [mV eV].
      refine (measurable_join _ _ mW mV, _).
      assert (dj : forall x, union_upto U n x -> U (S n) x -> Empty).
      { intros x w v. pose proof (union_upto_member U n x w) as m. strip_truncations.
        destruct m as [j [hj u]]. pose proof (d j (S n) x u v) as e. rewrite e in hj.
        exact (lt_irrefl n hj). }
      assert (split : forall k : X -> R, IsIntegrable mu k
                -> integral mu (fun x => k x * rind (union_upto U (S n)) x)
                   = integral mu (fun x => k x * rind (union_upto U n) x)
                     + integral mu (fun x => k x * rind (U (S n)) x)).
      { intros k ik. pose proof (integrable_mult_rind mu k _ mW).
        pose proof (integrable_mult_rind mu k _ mV).
        rewrite <- (integral_plus mu _ _). apply ap. apply path_forall. intros x.
        change (union_upto U (S n)) with (union_upto U n ⊔ U (S n)).
        rewrite (rind_join _ _ x), (rind_out (_ ⊓ _) x (fun w => dj x (fst w) (snd w))).
        cring_paths. }
      rewrite (split f _), (split g _), eW, eV. reflexivity. }
    refine (measurable_sup U mU, _).
    refine (UL_sequence _ _ _ (set_int_union_upto_cv mu f U mU) _).
    refine (Un_cv_ext _ _ _ (fun n => (snd (au n))^) (set_int_union_upto_cv mu g U mU)).
  Qed.

  Definition islambdasystem_set_int_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f g : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu f} `{IsIntegrable1 : !IsIntegrable mu g}
      (htop : integral mu f = integral mu g)
    : IsLambdaSystem (set_int_agree mu f g).
  Proof.
    snapply Build_IsLambdaSystem.
    - intros U. exact _.
    - refine (measurable_top, _).
      assert (e : forall k : X -> R, (fun x => k x * rind ⊤ x) = k).
      { intros k. apply path_forall. intros x. rewrite (rind_in ⊤ x tt). cring_paths. }
      rewrite (e f), (e g). exact htop.
    - intros U V [mU eU] c. refine (measurable_complement_of U V mU c, _).
      rewrite (set_int_complement mu f U V mU c), (set_int_complement mu g U V mU c), eU, htop.
      reflexivity.
    - exact (set_int_agree_disjoint_sup mu f g).
  Defined. (* data: an instance whose fields Dynkin's theorem reads *)

  (** * 2. Dynkin's theorem for set integrals *)

  (** Integrable [f] and [g] with the same integral and the same
      integrals over the sets of a π-system [C] of measurable sets have
      the same integrals over every set of the σ-algebra [C] generates. *)
  Theorem set_int_agree_generated `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f g : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu f} `{IsIntegrable1 : !IsIntegrable mu g}
      (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (mC : forall V, C V -> is_measurable V)
    (hC : forall V, C V -> integral mu (fun x => f x * rind V x) = integral mu (fun x => g x * rind V x))
    (htop : integral mu f = integral mu g) (U : X -> HProp) (gU : measurable_generated C U)
    : integral mu (fun x => f x * rind U x) = integral mu (fun x => g x * rind U x).
  Proof.
    exact (snd (dynkin C (set_int_agree mu f g) (IsLambdaSystem0 := islambdasystem_set_int_agree mu f g htop)
                  (fun V c => (mC V c, hC V c)) U gU)).
  Qed.

End SetIntegralAgree.
