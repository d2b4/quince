(** σ-finite measures and restrictions. The restriction of a measure
    [μ] to a measurable [S] gives [U] the value [μ(U ∩ S)]; it is a
    measure, finite on measurable subsets when [μ(S)] is finite. An
    exhaustion of [X] is an increasing sequence of measurable subsets
    covering [X]; by continuity from below [μ(U)] is then the supremum of
    the restrictions' values at a measurable [U]. A measure is σ-finite
    when it has an exhaustion by subsets of finite measure, which the
    record [Exhaustion] carries as data; a finite measure has the
    constant one. In [[0, ∞]], [sup (u k · c) = (sup u) · c] for every
    [c], the finite case by Measure/ExtendedScaling and the infinite one
    by whether [u] vanishes.

    Original; Folland, *Real Analysis*, sections 1.3 (σ-finite measures,
    Theorem 1.8 c) and 1.2 (restrictions), for the statements.

    Contents:
    1. Products with a supremum
    2. Restrictions
    3. Exhaustions and σ-finite measures

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations BoundedLattice Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure DisjointDifferences ExtendedReal
  ExtendedSup ExtendedScaling Measure MeasureLimits.

Local Open Scope hierarchy_scope.

(** * 1. Products with a supremum *)

Lemma mult_infty_nonzero `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (h : a <> 0) : a * infty = infty.
Proof.
  destruct a as [[x hx] | []]; [| reflexivity].
  destruct (Rle_lt_dec x 0) as [l | l].
  - apply Empty_rec, h. exact (path_fin x 0 hx _ (Rle_antisym _ _ l hx)).
  - change (fin x hx * infty = infty).
    rewrite (path_ishprop hx (Rlt_le_incl _ _ l)). exact (mult_fin_infty x l).
Qed.

Lemma sup_seq_mult_r `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (u : nat -> ennreal) (c : ennreal)
  : sup_seq (fun k => u k * c) = sup_seq u * c.
Proof.
  destruct c as [c | []].
  - rewrite (ennreal_mult_comm _ (inl c)), <- sup_seq_mult_l.
    apply ap. apply path_forall. intros k. exact (ennreal_mult_comm _ _).
  - destruct (LEM (merely {k : nat & u k <> 0}) _) as [t | f].
    + strip_truncations. destruct t as [k hk].
      assert (s : sup_seq u <> 0).
      { intros e. apply hk. apply le_zero_eq. rewrite <- e. exact (le_sup_seq u k). }
      rewrite (mult_infty_nonzero _ s). apply infty_le.
      rewrite <- (mult_infty_nonzero _ hk). exact (le_sup_seq (fun k => u k * infty) k).
    + assert (z : forall k, u k = 0).
      { intros k. destruct (LEM (u k = 0) _) as [e | ne]; [exact e |].
        destruct (f (tr (k; ne))). }
      assert (s : sup_seq u = 0) by (apply le_zero_eq, sup_seq_le; intros k; rewrite (z k);
                                      exact (reflexivity _)).
      rewrite s, ennreal_mult_zero_l. apply le_zero_eq, sup_seq_le. intros k.
      rewrite (z k), ennreal_mult_zero_l. exact (reflexivity _).
Qed.

Section Restriction.

  (** * 2. Restrictions *)

  Definition restrict
      {X : Type} (mu : (X -> HProp) -> ennreal)
      (S : X -> HProp) (U : X -> HProp) : ennreal := mu (U ⊓ S).

  Example restrict_at
      {X : Type} (mu : (X -> HProp) -> ennreal)
      (S U : X -> HProp) : restrict mu S U = mu (U ⊓ S) := idpath.

  Global Instance ismeasure_restrict `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (S : X -> HProp) (mS : is_measurable S)
    : IsMeasure (restrict mu S).
  Proof.
    snapply Build_IsMeasure.
    - unfold restrict. exact (ap mu (meet_bot_l S) @ emeasure_bot).
    - intros U mU dU. unfold restrict.
      rewrite path_sup_meet_r. refine (emeasure_sigma_additive _ (fun n => measurable_meet _ _ (mU n) mS) _).
      intros m n x um un. exact (dU m n x (fst um) (fst un)).
  Qed.

  Lemma restrict_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (S : X -> HProp) (mS : is_measurable S) (hS : mu S <> infty)
    (U : X -> HProp) (mU : is_measurable U)
    : restrict mu S U <> infty.
  Proof.
    refine (finite_le _ _ (emeasure_mono mu _ S (measurable_meet _ _ mU mS) mS
                             (fun x w => snd w)) hS).
  Qed.

  (** * 3. Exhaustions and σ-finite measures *)

  (** Along an increasing sequence of measurable subsets covering [X], a
      measure is the supremum of its restrictions. *)
  Theorem emeasure_sup_restrict `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (W : nat -> X -> HProp) (mW : forall k, is_measurable (W k))
    (inc : forall k, subset (W k) (W (S k))) (cover : forall x, merely {k : nat & W k x})
    (U : X -> HProp) (mU : is_measurable U)
    : mu U = sup_seq (fun k => (restrict mu) (W k) U).
  Proof.
    refine (_ @ (sup_seq_of_is_sup _ _ (emeasure_continuous_below mu (fun k => U ⊓ W k)
                  (fun k => measurable_meet _ _ mU (mW k))
                  (fun k x w => (fst w, inc k x (snd w)))))^).
    apply ap. apply path_subset; intros x w.
    - refine (Trunc_functor (-1) _ (cover x)). intros [k s]. exact (k; (w, s)).
    - strip_truncations. exact (fst w.2).
  Qed.

  Lemma restrict_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (S T : X -> HProp) (mS : is_measurable S) (mT : is_measurable T)
    (p : subset S T) (U : X -> HProp) (mU : is_measurable U)
    : restrict mu S U ≤ (restrict mu) T U.
  Proof.
    exact (emeasure_mono mu _ _ (measurable_meet _ _ mU mS) (measurable_meet _ _ mU mT)
             (fun x w => (fst w, p x (snd w)))).
  Qed.

End Restriction.

Record Exhaustion {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) := {
  exh_set : nat -> X -> HProp ;
  exh_measurable : forall k, is_measurable (exh_set k) ;
  exh_increasing : forall k, subset (exh_set k) (exh_set (S k)) ;
  exh_cover : forall x, merely {k : nat & exh_set k x} ;
  exh_finite : forall k, mu (exh_set k) <> infty }.

#[global] Arguments exh_set {X _ _ mu} _ _.
#[global] Arguments exh_measurable {X _ _ mu} _ _.
#[global] Arguments exh_increasing {X _ _ mu} _ _.
#[global] Arguments exh_cover {X _ _ mu} _ _.
#[global] Arguments exh_finite {X _ _ mu} _ _.

(** A finite measure is σ-finite, by the constant exhaustion. *)
Definition exhaustion_finite {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) (htop : mu ⊤ <> infty)
  : Exhaustion mu
  := {| exh_set := fun _ => ⊤ ;
        exh_measurable := fun _ => measurable_top ;
        exh_increasing := fun _ => subset_refl _ ;
        exh_cover := fun x => tr (O; tt) ;
        exh_finite := fun _ => htop |}.

Example exhaustion_finite_set {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) (htop : mu ⊤ <> infty) (k : nat)
  : exh_set (exhaustion_finite mu htop) k = ⊤ := idpath.
