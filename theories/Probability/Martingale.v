(** Martingales, submartingales and supermartingales. For a filtration
    [F] on a measure space, a process [Y] (adapted, each [Y n]
    integrable) is a submartingale when [∫_A Y n ≤ ∫_A Y (n+1)] for
    every [A] in [F n], a supermartingale with the reverse inequality,
    and a martingale with equality. On a measure with every set of finite
    measure, which a probability measure is, the martingale condition is
    [E[Y (n+1) | F n] = Y n] for the conditional expectation of
    CondExpL1, and a submartingale has [E[Y (n+1) | F n] ≥ Y n] (the
    converse, for submartingales, is not proved).
    The conditions extend from one step to any [m ≤ n], so the
    expectations of a martingale are constant and those of a
    submartingale increase.

    Re-proved from FormalML ProbTheory/Martingale ([IsMartingale],
    [is_martingale_sub_super_eq], [is_martingale_eq_sub],
    [is_martingale_eq_super], [is_sub_martingale_neg],
    [is_super_martingale_neg], [is_sub_martingale_lt],
    [is_martingale_lt], [is_sub_martingale_expectation],
    [is_martingale_expectation]; the module names no author; IBM's
    FormalML project).
    Changes: defined by the integrals over the sets of the filtration,
    over any measure, and shown to agree with the conditional
    expectation on [L¹] on a finite measure (both ways for martingales,
    one way for submartingales), rather than defined through
    almost-everywhere inequalities between conditional expectations; so
    [is_sub_martingale_lt] and [is_martingale_lt] are stated by the
    integrals over the sets of [F m], not by conditional expectations;
    [is_sub_martingale_neg] and [is_super_martingale_neg] one direction
    each, the negation of a super- (sub-)martingale a sub-
    (super-)martingale, not as iffs.

    Contents:
    1. Processes and martingales
    2. Several steps, and the expectations
    3. Agreement with the conditional expectation

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/Martingale (`IsMartingale`,
    `is_martingale_sub_super_eq`, `is_martingale_eq_sub`,
    `is_martingale_eq_super`, `is_sub_martingale_neg`,
    `is_super_martingale_neg`, `is_sub_martingale_lt`, `is_martingale_lt`,
    `is_sub_martingale_expectation`, `is_martingale_expectation`, lines 24-560
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2185 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable IntegralLinear IntegralAE IndicatorReal LpIntegrable
  LpSpace DominatedConvergence CondExpSets IntegrableSets CondExpL1 CondExpL1Laws.
From Quince.Probability Require Import Filtration.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Martingale.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  (** * 1. Processes and martingales *)

  Definition sint `{lem : ExcludedMiddle} `{ua : Univalence}
    (A : X -> HProp) (f : X -> R) : R := integral mu (fun x => f x * rind A x).

  Example sint_at `{lem : ExcludedMiddle} `{ua : Univalence} (A : X -> HProp) (f : X -> R)
    : sint A f = integral mu (fun x => f x * rind A x) := idpath.

  Lemma sint_top `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) : sint ⊤ f = integral mu f.
  Proof.
    unfold sint. apply ap. apply path_forall. intros x. rewrite rind_top. cring_paths.
  Qed.

  Lemma sint_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (A : X -> HProp) (f : X -> R) : sint A (fun x => - f x) = - sint A f.
  Proof.
    unfold sint. rewrite <- integral_opp. apply ap. apply path_forall. intros x. cring_paths.
  Qed.

  Class IsProcess `{lem : ExcludedMiddle} `{ua : Univalence} (Y : nat -> X -> R) := {
    process_adapted : IsAdapted F Y ;
    process_integrable :: forall n, IsIntegrable mu (Y n) }.

  Global Instance isprocess_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (hc : IsIntegrable mu (fun _ => c))
    : IsProcess (fun _ _ => c)
    := {| process_adapted := isadapted_const F c ; process_integrable := fun _ => hc |}.

  Global Instance isprocess_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsProcess Y}
    : IsProcess (fun n x => - Y n x).
  Proof.
    constructor; [| exact _].
    intros n. exact (measurable_real_opp (H := F n) (IsMeasurableMap0 := process_adapted n) (Y n)).
  Qed.

  Class IsSubMartingale `{lem : ExcludedMiddle} `{ua : Univalence} (Y : nat -> X -> R) := {
    submartingale_process :: IsProcess Y ;
    submartingale_step : forall n A, F n A -> sint A (Y n) ≤ sint A (Y (S n)) }.

  Class IsSuperMartingale `{lem : ExcludedMiddle} `{ua : Univalence} (Y : nat -> X -> R) := {
    supermartingale_process :: IsProcess Y ;
    supermartingale_step : forall n A, F n A -> sint A (Y (S n)) ≤ sint A (Y n) }.

  Class IsMartingale `{lem : ExcludedMiddle} `{ua : Univalence} (Y : nat -> X -> R) := {
    martingale_process :: IsProcess Y ;
    martingale_step : forall n A, F n A -> sint A (Y (S n)) = sint A (Y n) }.

  Example ismartingale_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (hc : IsIntegrable mu (fun _ => c))
    : IsMartingale (fun _ _ => c)
    := {| martingale_process := isprocess_const c hc ; martingale_step := fun _ _ _ => idpath |}.

  Global Instance issubmartingale_martingale `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsMartingale Y}
    : IsSubMartingale Y.
  Proof.
    constructor; [exact _ |]. intros n A a. rewrite (martingale_step n A a). exact (Rle_refl _).
  Qed.

  Global Instance issupermartingale_martingale `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsMartingale Y}
    : IsSuperMartingale Y.
  Proof.
    constructor; [exact _ |]. intros n A a. rewrite (martingale_step n A a). exact (Rle_refl _).
  Qed.

  Theorem ismartingale_sub_super `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsSubMartingale Y}
    `{!IsSuperMartingale Y} : IsMartingale Y.
  Proof.
    constructor; [exact _ |]. intros n A a.
    exact (Rle_antisym _ _ (supermartingale_step n A a) (submartingale_step n A a)).
  Qed.

  Global Instance issupermartingale_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsSubMartingale Y}
    : IsSuperMartingale (fun n x => - Y n x).
  Proof.
    constructor; [exact _ |]. intros n A a. rewrite !sint_neg.
    pose proof (submartingale_step n A a). linarith.
  Qed.

  Global Instance issubmartingale_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsSuperMartingale Y}
    : IsSubMartingale (fun n x => - Y n x).
  Proof.
    constructor; [exact _ |]. intros n A a. rewrite !sint_neg.
    pose proof (supermartingale_step n A a). linarith.
  Qed.

  (** * 2. Several steps, and the expectations *)

  Theorem submartingale_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsSubMartingale Y} (m n : nat)
    (h : (m <= n)%nat) (A : X -> HProp) (a : F m A) : sint A (Y m) ≤ sint A (Y n).
  Proof.
    induction h as [| n h IH]; [exact (Rle_refl _) |].
    exact (Rle_trans _ _ _ IH (submartingale_step n A (filtration_le F m n h A a))).
  Qed.

  Theorem martingale_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsMartingale Y} (m n : nat)
    (h : (m <= n)%nat) (A : X -> HProp) (a : F m A) : sint A (Y n) = sint A (Y m).
  Proof.
    induction h as [| n h IH]; [reflexivity |].
    exact (martingale_step n A (filtration_le F m n h A a) @ IH).
  Qed.

  Corollary submartingale_integral_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsSubMartingale Y} (m n : nat)
    (h : (m <= n)%nat) : integral mu (Y m) ≤ integral mu (Y n).
  Proof.
    rewrite <- !sint_top. exact (submartingale_le Y m n h ⊤ (measurable_top (H := F m))).
  Qed.

  Corollary martingale_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    (Y : nat -> X -> R) `{!IsMartingale Y} (n : nat)
    : integral mu (Y n) = integral mu (Y 0%nat).
  Proof.
    rewrite <- !sint_top. exact (martingale_eq Y 0%nat n (leq_zero_l n) ⊤ (measurable_top (H := F 0%nat))).
  Qed.

  (** * 3. Agreement with the conditional expectation *)

  Context `{HasTrChoice 0 nat} (hfin : forall U, mu U <> infty).

  Definition l1c `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsIntegrable mu f} : Lp mu 1
    := lp_class mu 1 (Build_LpFun mu 1 f (islp_one_of_integrable mu f)).

  Example l1c_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) `{!IsIntegrable mu f}
    : l1c f = lp_class mu 1 (Build_LpFun mu 1 f (islp_one_of_integrable mu f)) := idpath.

  Local Notation EF n := (cond_exp1 mu hfin (F n) (filtration_sigma n) (filtration_sub n)).

  Theorem martingale_cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (Y : nat -> X -> R) `{!IsMartingale Y} (n : nat)
    : EF n (l1c (Y (S n))) = l1c (Y n).
  Proof.
    apply cond_exp1_unique. split.
    - exact (tr (Build_LpFun mu 1 (Y n) (islp_one_of_integrable mu (Y n)); (process_adapted n, idpath))).
    - intros A a. exact (martingale_step n A a)^.
  Qed.

  Theorem ismartingale_of_cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (Y : nat -> X -> R) `{!IsProcess Y}
    (h : forall n, EF n (l1c (Y (S n))) = l1c (Y n)) : IsMartingale Y.
  Proof.
    constructor; [exact _ |]. intros n A a.
    pose proof (snd (cond_exp1_spec mu hfin (F n) (filtration_sigma n) (filtration_sub n)
                       (l1c (Y (S n)))) A a) as q.
    rewrite (h n) in q. exact q^.
  Qed.

  Theorem submartingale_cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (Y : nat -> X -> R) `{!IsSubMartingale Y} (n : nat)
    : l1_nonneg mu (lp_plus mu 1 (Rle_refl 1) (EF n (l1c (Y (S n)))) (lp_neg mu 1 (l1c (Y n)))).
  Proof.
    pose proof (cond_exp1_spec mu hfin (F n) (filtration_sigma n) (filtration_sub n)
                  (l1c (Y (S n)))) as [su pu].
    strip_truncations. destruct su as [k [mk ek]]. rewrite <- ek.
    pose proof (integrable_of_islp_one mu k). pose proof (process_adapted (Y := Y) n) as mY.
    pose (mh := measurable_real_plus (H := F n) k (fun x => - Y n x) (IsMeasurableMap0 := mk)
                  (IsMeasurableMap1 := measurable_real_opp (H := F n) (Y n) (IsMeasurableMap0 := mY))).
    refine (tr (Build_LpFun mu 1 (fun x => k x - Y n x) (islp_one_of_integrable mu _); (_, _))).
    - refine (ae_nonneg_of_sets mu (F n) (filtration_sigma n) (filtration_sub n) _ mh _).
      intros A a. pose proof (pu A a) as q. rewrite <- ek in q.
      change (integral mu (fun x => k x * rind A x) = integral mu (fun x => Y (S n) x * rind A x)) in q.
      pose proof (submartingale_step n A a) as s. unfold sint in s.
      pose proof (integrable_mult_rind mu k A (filtration_sub n A a)).
      pose proof (integrable_mult_rind mu (Y n) A (filtration_sub n A a)).
      assert (e : (fun x => (k x - Y n x) * rind A x) = (fun x => k x * rind A x - Y n x * rind A x))
        by (apply path_forall; intros x; cring_paths).
      rewrite e, (integral_minus mu _ _), q. linarith.
    - apply lp_class_eq. exact (ae_of_all mu _ (fun x => idpath)).
  Qed.

End Martingale.

Arguments Build_IsProcess {X H} mu F {lem ua} Y process_adapted process_integrable.
Arguments Build_IsSubMartingale {X H} mu F {lem ua} Y submartingale_process submartingale_step.
Arguments Build_IsSuperMartingale {X H} mu F {lem ua} Y supermartingale_process
  supermartingale_step.
Arguments Build_IsMartingale {X H} mu F {lem ua} Y martingale_process martingale_step.
