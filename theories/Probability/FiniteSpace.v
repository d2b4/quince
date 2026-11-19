(** Finite probability spaces. A finite probability space is a finite
    type of outcomes with a non-negative mass function whose sum, over
    the type, is [1]; the sum is Combinatorics/FiniteSum's [fsum], which
    needs no chosen enumeration. The two laws are the property class
    [IsFinProbMass] over the type of outcomes. Events are decidable subsets, given as
    [Bool]-valued predicates; the probability of an event is the sum of
    the masses of its outcomes. It lies in [[0, 1]], is monotone, is
    [1 - P E] on the complement, adds on disjoint events, and satisfies
    inclusion-exclusion for two events. The uniform space on
    [Fin (S n)] gives each outcome [1 / (n + 1)].

    Original; Mathlib's Probability.ProbabilityMassFunction gave the
    statement shapes only.

    Contents:
    1. Sums of reals over a finite type
    2. Finite probability spaces
    3. Events and their probabilities
    4. The uniform space

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  Monoid Ring CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum FinSumPermute
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Sums of reals over a finite type *)

(** The monoid [Reals/Axioms]' hint gives, as an instance, for a term whose
    operations are not yet known, as in [rewrite <- fsum_zero]. *)
#[export] Instance R_plus_commonoid : IsCommutativeMonoid (A := R) plus zero
  := @iscommutativemonoid_isabgroup R _ _ _ ring_plus_group.

(** The ring laws of these sums, such as a constant factor coming out,
    are Combinatorics/FiniteSumRing's at [R]. *)

(** * 2. Finite probability spaces *)

(** The laws of a mass function on a finite type, a property class over
    the explicit carrier: the masses are non-negative and sum to [1]. *)
Class IsFinProbMass (Ω : Type) `{Finite Ω} (m : Ω -> R) := {
  fin_mass_nonneg : forall w, 0 ≤ m w ;
  fin_mass_sum : fsum m = 1 }.

Record FinProbSpace := Build_FinProbSpace {
  fp_outcome : Type ;
  fp_finite : Finite fp_outcome ;
  fp_mass : fp_outcome -> R ;
  fp_is_mass : @IsFinProbMass fp_outcome fp_finite fp_mass }.

#[export] Existing Instances fp_finite fp_is_mass.

Definition fp_mass_nonneg (P : FinProbSpace) : forall w, 0 ≤ fp_mass P w
  := fin_mass_nonneg.

Definition fp_mass_sum (P : FinProbSpace) : fsum (fp_mass P) = 1
  := fin_mass_sum.

(** * 3. Events and their probabilities *)

Section Events.

  Context (P : FinProbSpace).

  Definition event : Type := fp_outcome P -> Bool.

  Definition prob (E : event) : R := fsum (fun w => if E w then fp_mass P w else 0).

  Definition ev_not (E : event) : event := fun w => negb (E w).
  Definition ev_and (E F : event) : event := fun w => andb (E w) (F w).
  Definition ev_or (E F : event) : event := fun w => orb (E w) (F w).

  Example ev_and_unfold (E F : event) (w : fp_outcome P) : ev_and E F w = andb (E w) (F w)
    := idpath.

  Lemma if_mass_le (b : Bool) (w : fp_outcome P) : (if b then fp_mass P w else 0) ≤ fp_mass P w.
  Proof. destruct b; [exact (Rle_refl _) | exact (fp_mass_nonneg P w)]. Qed.

  Lemma prob_nonneg (E : event) : 0 ≤ prob E.
  Proof.
    apply fsum_nonneg. intro w. destruct (E w); [exact (fp_mass_nonneg P w) | exact (Rle_refl 0)].
  Qed.

  Lemma prob_full : prob (fun _ => true) = 1.
  Proof. exact (fp_mass_sum P). Qed.

  Lemma prob_empty : prob (fun _ => false) = 0.
  Proof. exact fsum_zero. Qed.

  Lemma prob_le_1 (E : event) : prob E ≤ 1.
  Proof. exact (Rle_rewrite_r (fp_mass_sum P) (fsum_le _ _ (fun w => if_mass_le (E w) w))). Qed.

  Lemma prob_mono (E F : event) (h : forall w, E w = true -> F w = true) : prob E ≤ prob F.
  Proof.
    apply fsum_le. intro w. pose proof (h w) as hw. destruct (E w).
    - rewrite (hw idpath). exact (Rle_refl _).
    - destruct (F w); [exact (fp_mass_nonneg P w) | exact (Rle_refl 0)].
  Qed.

  Theorem prob_or_and (E F : event) : prob (ev_or E F) + prob (ev_and E F) = prob E + prob F.
  Proof.
    unfold prob. refine ((fsum_plus _ _)^ @ fsum_ext _ _ (fun w => _) @ fsum_plus _ _).
    unfold ev_or, ev_and. destruct (E w), (F w); cbn; cring_paths.
  Qed.

  Corollary prob_disjoint (E F : event) (h : forall w, andb (E w) (F w) = false)
    : prob (ev_or E F) = prob E + prob F.
  Proof.
    refine (_ @ prob_or_and E F).
    refine ((Rplus_0_r _)^ @ ap (plus _) _).
    refine (prob_empty^ @ fsum_ext _ _ (fun w => _)). unfold ev_and. rewrite (h w). reflexivity.
  Qed.

  Theorem prob_not (E : event) : prob (ev_not E) = 1 - prob E.
  Proof.
    assert (e : prob (ev_not E) + prob E = 1).
    { unfold prob. refine ((fsum_plus _ _)^ @ fsum_ext _ _ (fun w => _) @ fp_mass_sum P).
      unfold ev_not. destruct (E w); cbn; cring_paths. }
    refine (_ @ ap (fun w => w - prob E) e). cring_paths.
  Qed.

End Events.

(** * 4. The uniform space *)

Definition uniform_space (n : nat) : FinProbSpace.
Proof.
  refine (Build_FinProbSpace (Fin (S n)) _ (fun _ => / INR (S n))
            (Build_IsFinProbMass _ _ _
               (fun _ => Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))) _)).
  refine (fsum_const _ @ ap (fun w => w * _) (INR_of_nat _)^ @ _).
  change (INR n.+1 / INR n.+1 = 1). pose proof (INR_S_pos n) as p. cfield_paths.
  exact (Rlt_neq _ p).
Defined. (* data: its value is computed with *)

Example uniform_space_mass (n : nat) (k : Fin (S n)) : fp_mass (uniform_space n) k = / INR (S n)
  := idpath.

Example uniform_space_is_mass (n : nat) : IsFinProbMass (Fin (S n)) (fun _ => / INR (S n))
  := fp_is_mass (uniform_space n).

End Classical.
