(** Martingale transforms by predictable sets, and stopped processes.
    For sets [B n] in [F n], the transform of a process [Y] adds the
    increment [Y (n+1) - Y n] on [B n] only:
    [T 0 = Y 0] and [T (n+1) = T n + (Y (n+1) - Y n) 1_{B n}]. Since
    [∫_A (Y (n+1) - Y n) 1_{B n}] is an increment of [Y] over the set
    [A ∩ B n] of [F n], the transform of a submartingale, a
    supermartingale or a martingale is one of the same kind. A stopping
    time [τ] stops [Y] at [Y_{τ ∧ n}], which is the transform by the
    sets [{n < τ}]; so a stopped (sub-, super-)martingale is one, and
    with the transform by the sets [{τ ≤ n}] it adds up to [Y n + Y 0].

    Re-proved from FormalML ProbTheory/Martingale
    ([martingale_transform], [martingale_transform_predictable_martingale],
    [martingale_transform_predictable_sub_martingale]) and
    ProbTheory/MartingaleStopped ([process_stopped_at],
    [process_stopped_at_as_alt], [process_stopped_at_alt_diff1_eq],
    [process_stopped_at_sub_martingale],
    [process_stopped_at_super_martingale],
    [process_stopped_at_martingale]; the modules name no author; IBM's
    FormalML project).
    Changes: the transform by the indicators of predictable sets only,
    not by bounded predictable processes, and starting at [Y 0] rather
    than at [0], so it is upstream's [martingale_transform] plus [Y 0];
    stopping times with values in
    [nat]; the martingale conditions by integrals over the sets of the
    filtration (Martingale).

    Contents:
    1. Transforms by predictable sets
    2. Stopped processes

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/Martingale
    (`martingale_transform`, `martingale_transform_predictable_martingale`,
    `martingale_transform_predictable_sub_martingale`, lines 1357-1716 read),
    ProbTheory/MartingaleStopped (`process_stopped_at`,
    `process_stopped_at_as_alt`, `process_stopped_at_alt_diff1_eq`,
    `process_stopped_at_sub_martingale`,
    `process_stopped_at_super_martingale`, `process_stopped_at_martingale`,
    lines 1-470 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 3708
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence IntegrableSets.
From Quince.Probability Require Import Filtration Martingale.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section StoppedProcess.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  (** * 1. Transforms by predictable sets *)

  Fixpoint transform `{lem : ExcludedMiddle}
      (Y : nat -> X -> R) (B : nat -> X -> HProp) (n : nat) (x : X) : R
    := match n with
       | O => Y O x
       | S n => transform Y B n x + (Y (S n) x - Y n x) * rind (B n) x
       end.

  Example transform_zero `{lem : ExcludedMiddle} (Y : nat -> X -> R) (B : nat -> X -> HProp) (x : X)
    : transform Y B O x = Y O x := idpath.

  Context (Y : nat -> X -> R) (B : nat -> X -> HProp) (hB : forall n, F n (B n)).

  Lemma transform_compl `{lem : ExcludedMiddle} `{ua : Univalence} (C : nat -> X -> HProp)
    (hBC : forall n x, rind (B n) x + rind (C n) x = 1) (n : nat) (x : X)
    : transform Y B n x + transform Y C n x = Y n x + Y O x.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    change ((transform Y B n x + (Y (S n) x - Y n x) * rind (B n) x)
            + (transform Y C n x + (Y (S n) x - Y n x) * rind (C n) x) = Y (S n) x + Y O x).
    assert (e : forall a b d r s : R, (a + d * r) + (b + d * s) = (a + b) + d * (r + s))
      by (intros; cring_paths).
    rewrite e, IH, hBC. cring_paths.
  Qed.

  Lemma measurable_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsProcess mu F Y} (n : nat)
    : @IsMeasurableMap X R (F (S n)) _ (fun x => (Y (S n) x - Y n x) * rind (B n) x).
  Proof.
    pose proof (process_adapted mu F (Y := Y) (S n)) as m1.
    pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) (Y n)
                  (process_adapted mu F (Y := Y) n)) as m0.
    pose proof (measurable_rind (H := F (S n)) (B n) (filtration_succ n _ (hB n))) as mB.
    exact (measurable_real_mult (H := F (S n)) _ _ (IsMeasurableMap0 := measurable_real_plus
             (H := F (S n)) _ _ (IsMeasurableMap1 := measurable_real_opp (H := F (S n)) _))).
  Qed.

  Global Instance isprocess_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsProcess mu F Y} : IsProcess mu F (transform Y B).
  Proof.
    constructor.
    - intros n. induction n as [| n IH]; [exact (process_adapted mu F (Y := Y) O) |].
      pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ IH).
      pose proof (measurable_increment n). exact (measurable_real_plus (H := F (S n)) _ _).
    - intros n. induction n as [| n IH]; [change (IsIntegrable mu (Y O)); exact _ |].
      pose proof (integrable_mult_rind mu (fun x => Y (S n) x - Y n x) (B n)
                    (filtration_sub n _ (hB n))).
      change (IsIntegrable mu (fun x => transform Y B n x + (Y (S n) x - Y n x) * rind (B n) x)).
      exact _.
  Qed.

  Lemma sint_transform_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      `{!IsProcess mu F Y} (n : nat) (A : X -> HProp) (mA : is_measurable A)
    : sint mu A (transform Y B (S n))
      = sint mu A (transform Y B n) + (sint mu (A ⊓ B n) (Y (S n)) - sint mu (A ⊓ B n) (Y n)).
  Proof.
    unfold sint. pose proof (measurable_meet A (B n) mA (filtration_sub n _ (hB n))) as mAB.
    pose proof (integrable_mult_rind mu (transform Y B n) A mA).
    pose proof (integrable_mult_rind mu (Y (S n)) (A ⊓ B n) mAB).
    pose proof (integrable_mult_rind mu (Y n) (A ⊓ B n) mAB).
    rewrite <- (integral_minus mu _ _), <- (integral_plus mu _ _). apply ap. apply path_forall.
    intros x. change ((transform Y B n x + (Y (S n) x - Y n x) * rind (B n) x) * rind A x
                      = transform Y B n x * rind A x
                        + (Y (S n) x * rind (A ⊓ B n) x - Y n x * rind (A ⊓ B n) x)).
    rewrite <- (rind_meet A (B n) x). cring_paths.
  Qed.

  Global Instance issubmartingale_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsSubMartingale mu F Y}
    : IsSubMartingale mu F (transform Y B).
  Proof.
    constructor; [exact _ |]. intros n A a.
    rewrite (sint_transform_succ n A (filtration_sub n A a)).
    pose proof (submartingale_step mu F (Y := Y) n (A ⊓ B n) (measurable_meet (H := F n) _ _ a (hB n))).
    linarith.
  Qed.

  Global Instance issupermartingale_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsSuperMartingale mu F Y}
    : IsSuperMartingale mu F (transform Y B).
  Proof.
    constructor; [exact _ |]. intros n A a.
    rewrite (sint_transform_succ n A (filtration_sub n A a)).
    pose proof (supermartingale_step mu F (Y := Y) n (A ⊓ B n) (measurable_meet (H := F n) _ _ a (hB n))).
    linarith.
  Qed.

  Global Instance ismartingale_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsMartingale mu F Y}
    : IsMartingale mu F (transform Y B).
  Proof.
    constructor; [exact _ |]. intros n A a.
    rewrite (sint_transform_succ n A (filtration_sub n A a)).
    rewrite (martingale_step mu F (Y := Y) n (A ⊓ B n) (measurable_meet (H := F n) _ _ a (hB n))).
    cring_paths.
  Qed.

End StoppedProcess.

Section Stopped.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F} (tau : X -> nat) `{!IsStoppingTime F tau}.

  (** * 2. Stopped processes *)

  Definition stopped (Y : nat -> X -> R) (n : nat) (x : X) : R := Y (nat_min (tau x) n) x.

  Example stopped_zero (Y : nat -> X -> R) (x : X) : stopped Y O x = Y O x
    := ap (fun k => Y k x) (nat_min_zero_r (tau x)).

  Theorem stopped_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y : nat -> X -> R) (n : nat) (x : X)
    : stopped Y n x = transform Y (stop_gt tau) n x.
  Proof.
    induction n as [| n IH]; [exact (stopped_zero Y x) |].
    change (stopped Y (S n) x = transform Y (stop_gt tau) n x
                                + (Y (S n) x - Y n x) * rind (stop_gt tau n) x).
    rewrite <- IH. unfold stopped. destruct (dec (n < tau x)%nat) as [l | l].
    - rewrite (nat_min_r l), (nat_min_r (leq_succ_l l)), (rind_in _ x l). cring_paths.
    - apply leq_iff_not_gt in l.
      assert (ng : ~ stop_gt tau n x) by (intros g; exact (lt_irrefl _ (leq_trans g l))).
      rewrite (nat_min_l l), (nat_min_l (leq_succ_r l)), (rind_out _ x ng). cring_paths.
  Qed.

  Lemma path_stopped_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y : nat -> X -> R) : stopped Y = transform Y (stop_gt tau).
  Proof.
    apply path_forall. intros n. apply path_forall. intros x. exact (stopped_transform Y n x).
  Qed.

  (** The indicators of [{τ ≤ n}] and [{n < τ}] add up to [1]. *)
  Lemma rind_stop_compl `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : X) : rind (stop_le tau n) x + rind (stop_gt tau n) x = 1.
  Proof.
    destruct (dec (stop_le tau n x)) as [l | l].
    - assert (ng : ~ stop_gt tau n x) by (intros g; exact (lt_irrefl _ (leq_trans g l))).
      rewrite (rind_in _ x l), (rind_out _ x ng). cring_paths.
    - rewrite (rind_out _ x l), (rind_in _ x (fst gt_iff_not_leq l)). cring_paths.
  Qed.

  (** So the transform by the sets [{τ ≤ n}] and the stopped process,
      the transform by their complements, add up to [Y n + Y 0]. *)
  Lemma transform_stop_le_stopped `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y : nat -> X -> R) (n : nat) (x : X)
    : transform Y (stop_le tau) n x + stopped Y n x = Y n x + Y O x.
  Proof.
    rewrite stopped_transform. exact (transform_compl Y (stop_le tau) (stop_gt tau) rind_stop_compl n x).
  Qed.

  Global Instance isprocess_stopped `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (Y : nat -> X -> R) `{!IsProcess mu F Y}
    : IsProcess mu F (stopped Y).
  Proof.
    rewrite path_stopped_transform. exact (isprocess_transform mu F Y _ (stopping_gt F tau)).
  Qed.

  Global Instance issubmartingale_stopped `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (Y : nat -> X -> R) `{!IsSubMartingale mu F Y}
    : IsSubMartingale mu F (stopped Y).
  Proof.
    rewrite path_stopped_transform. exact (issubmartingale_transform mu F Y _ (stopping_gt F tau)).
  Qed.

  Global Instance issupermartingale_stopped `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (Y : nat -> X -> R) `{!IsSuperMartingale mu F Y}
    : IsSuperMartingale mu F (stopped Y).
  Proof.
    rewrite path_stopped_transform. exact (issupermartingale_transform mu F Y _ (stopping_gt F tau)).
  Qed.

  Global Instance ismartingale_stopped `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (Y : nat -> X -> R) `{!IsMartingale mu F Y}
    : IsMartingale mu F (stopped Y).
  Proof.
    rewrite path_stopped_transform. exact (ismartingale_transform mu F Y _ (stopping_gt F tau)).
  Qed.

End Stopped.
