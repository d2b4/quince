(** Filtrations, adapted processes and stopping times. A filtration on a
    measurable space is an increasing sequence of σ-algebras [F n], each
    inside the ambient one; a real process [Y : nat -> X -> R] is
    adapted when each [Y n] is [F n]-measurable, and an [F n]-measurable
    map is measurable. A stopping time is a
    function [τ : X -> nat] whose events [{τ ≤ n}] lie in [F n]; then
    so do [{n < τ}] and [{τ = n}]. Constant times and the minimum of
    two stopping times are stopping times.

    Re-proved from FormalML ProbTheory/Martingale ([IsStoppingTime],
    [stopping_time_pre_event], [is_stopping_time_as_alt],
    [is_stopping_time_constant], [is_stopping_time_min]) and
    ProbTheory/SigmaAlgebras ([IsFiltration], [is_filtration_le]) and
    ProbTheory/RandomVariable ([IsAdapted]); the modules name no author;
    IBM's FormalML project).
    Changes: stopping times with values in [nat], not [option nat], and
    defined by the events [{τ ≤ n}] (upstream's [is_stopping_time_alt])
    rather than [{τ = n}]; of [is_stopping_time_as_alt] only the
    direction from [{τ ≤ n}] to [{τ = n}] ([stopping_eq]); the filtration
    a class over families of subsets, each inside the ambient σ-algebra
    (upstream's separate [IsSubAlgebras]), not over records of
    σ-algebras.

    Contents:
    1. Filtrations and adapted processes
    2. Stopping times

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/Martingale (`IsStoppingTime`,
    `stopping_time_pre_event`, `is_stopping_time_as_alt`,
    `is_stopping_time_constant`, `is_stopping_time_min`, lines 842-1030 read),
    ProbTheory/SigmaAlgebras (`IsFiltration`, `is_filtration_le`, lines
    2190-2215 read), ProbTheory/RandomVariable (`IsAdapted`, line 840 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2185 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Filtration.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  (** * 1. Filtrations and adapted processes *)

  Class IsFiltration (F : nat -> (X -> HProp) -> Type) := {
    filtration_sigma :: forall n, @IsSigmaAlgebra X (F n) ;
    filtration_sub : forall n U, F n U -> is_measurable U ;
    filtration_succ : forall n U, F n U -> F (S n) U }.

  Context (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  Lemma filtration_le (m n : nat) (h : (m <= n)%nat) (U : X -> HProp) (u : F m U) : F n U.
  Proof. induction h as [| n h IH]; [exact u | exact (filtration_succ n U IH)]. Qed.

  Definition IsAdapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y : nat -> X -> R) : Type := forall n, @IsMeasurableMap X R (F n) _ (Y n).

  Example isadapted_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) : IsAdapted (fun _ _ => c)
    := fun n => measurable_real_const (H := F n) c.

  Lemma measurable_filtration_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (m n : nat) (h : (m <= n)%nat) (f : X -> R)
    (mf : @IsMeasurableMap X R (F m) _ f) : @IsMeasurableMap X R (F n) _ f.
  Proof. intros V mV. exact (filtration_le m n h _ (mf V mV)). Qed.

  (** An [F n]-measurable map is measurable. *)
  Lemma measurable_of_filtration `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (f : X -> R) (mf : @IsMeasurableMap X R (F n) _ f)
    : IsMeasurableMap f.
  Proof. intros V mV. exact (filtration_sub n _ (mf V mV)). Qed.

End Filtration.

(** * 2. Stopping times *)

(** The events [{τ ≤ n}] and [{n < τ}] take one universe for [X] and one,
    above [Set], for their propositions. A [~ (tau x <= n)] at [Set], from
    [dec] or a lemma of [nat]'s order, then fails where it is used as
    [~ stop_le tau n x], instead of lowering a lemma's events to [Set] so
    that the lemma fails only where a filtration uses it. *)
Definition stop_le@{u v | Set < v} {X : Type@{u}} (tau : X -> nat) (n : nat) : X -> HProp@{v}
  := fun x => Build_HProp (tau x <= n)%nat.

Definition stop_gt@{u v | Set < v} {X : Type@{u}} (tau : X -> nat) (n : nat) : X -> HProp@{v}
  := fun x => Build_HProp (n < tau x)%nat.

Example stop_le_zero {X : Type} (x : X) : stop_le (fun _ => 0%nat) 0 x := leq_refl 0.

Example stop_gt_one {X : Type} (x : X) : stop_gt (fun _ => 1%nat) 0 x := leq_refl 1.

Section StoppingTime.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  Class IsStoppingTime (tau : X -> nat) := stopping_le : forall n, F n (stop_le tau n).

  Context (tau : X -> nat) `{!IsStoppingTime tau}.

  Lemma stopping_gt (n : nat) : F n (stop_gt tau n).
  Proof.
    refine (measurable_complement_of (H := F n) (stop_le tau n) _ (stopping_le n) _).
    intros x. split.
    - intros l g. exact (lt_irrefl _ (leq_trans l g)).
    - intros g. exact (fst gt_iff_not_leq g).
  Qed.

  Lemma stopping_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : F n (fun x => Build_HProp (tau x = n)).
  Proof.
    destruct n as [| n].
    - refine (measurable_ext (H := F 0) (stop_le tau 0) _ _ _ (stopping_le 0)).
      + intros x l. exact (path_zero_leq_zero_r _ l).
      + intros x e. change (tau x <= 0)%nat. rewrite e. exact (leq_refl 0).
    - refine (measurable_ext (H := F (S n)) (stop_le tau (S n) ⊓ stop_gt tau n) _ _ _
                (measurable_meet (H := F (S n)) _ _ (stopping_le (S n))
                   (filtration_succ n _ (stopping_gt n)))).
      + intros x [l g]. exact (leq_antisym l g).
      + intros x e. change ((tau x <= (S n))%nat * (n < tau x)%nat). rewrite e.
        exact (leq_refl _, leq_refl _).
  Qed.

End StoppingTime.

Section StoppingTimes.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  Global Instance isstoppingtime_const `{ua : Univalence} (k : nat) : IsStoppingTime F (fun _ => k).
  Proof.
    intros n. destruct (dec (k <= n)%nat) as [l | l].
    - refine (measurable_ext (H := F n) ⊤ _ _ _ (measurable_top (H := F n))).
      + intros x _. exact l.
      + intros x _. exact tt.
    - refine (measurable_complement_of (H := F n) ⊤ _ (measurable_top (H := F n)) _).
      intros x. split; [intros l' _; exact (l l') | intros nt; destruct (nt tt)].
  Qed.

  Global Instance isstoppingtime_min `{ua : Univalence}
      (sigma tau : X -> nat) `{!IsStoppingTime F sigma}
    `{!IsStoppingTime F tau} : IsStoppingTime F (fun x => nat_min (sigma x) (tau x)).
  Proof.
    intros n. refine (measurable_ext (H := F n) (stop_le sigma n ⊔ stop_le tau n) _ _ _
                        (measurable_join (H := F n) _ _ (@stopping_le _ F sigma _ n)
                           (@stopping_le _ F tau _ n))).
    - intros x s. strip_truncations. destruct s as [s | s].
      + exact (leq_trans (leq_nat_min_l _ _) s).
      + exact (leq_trans (leq_nat_min_r _ _) s).
    - intros x l. destruct (dec (sigma x <= tau x)%nat) as [st | st].
      + change (nat_min (sigma x) (tau x) <= n)%nat in l. rewrite (nat_min_l st) in l.
        exact (tr (inl l)).
      + apply gt_iff_not_leq in st. change (nat_min (sigma x) (tau x) <= n)%nat in l.
        rewrite (nat_min_r (leq_succ_l st)) in l. exact (tr (inr l)).
  Qed.

End StoppingTimes.
