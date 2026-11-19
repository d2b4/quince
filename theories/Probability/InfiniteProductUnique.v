(** Uniqueness of the product of a sequence of probability measures.
    A probability measure on the sequences [nat -> A] that gives every
    rectangle [{ω : ω i ∈ B i, i < n}] the mass [Π_{i<n} μ i (B i)] is
    Probability/InfiniteProduct's [seq_infinite_prod μ c]
    ([seq_infinite_prod_unique]); so that measure does not depend on the
    tail [c] its finite approximations use ([seq_infinite_prod_tail]).
    The rectangles form a π-system ([ispisystem_seq_rect]) generating the
    sequence σ-algebra ([generated_seq_rect]), and the π-λ theorem of
    Measure/MeasureUnique applies to both measures read as finite real
    measures, as Measure/ProductUnique does for two factors.

    Original. The statement of Mathlib's [eq_infinitePi] (Mathlib at
    56a00585, Probability/ProductMeasure.lean) for a sequence of
    probability measures on one space, read for the statement only.

    Contents:
    1. Rectangles
    2. Uniqueness
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets Projective DependentChoice.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated ExtendedReal IntegralScaling
  ExtendedToReal PiLambda MeasureUnique SequenceSigma.
From Quince.Probability Require Import SequenceProduct InfiniteProduct.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_seq_small.

(** * 1. Rectangles *)

(** The rectangles [{ω : ω i ∈ B i, i < n}]. *)
Definition is_seq_rect {A : Type} `{Measurable A} (V : (nat -> A) -> HProp) : Type
  := {n : nat & {B : nat -> A -> HProp & ((forall i, is_measurable (B i)) * (seq_rect B n = V))%type}}.

(** [B i] below [n], everything from [n] on. *)
Definition seq_pad {A : Type} (B : nat -> A -> HProp) (n i : nat) : A -> HProp
  := match dec (i < n)%nat with
     | inl _ => B i
     | inr _ => ⊤
     end.

Lemma seq_rect_pad_iff {A : Type} (B : nat -> A -> HProp) (n m : nat) (l : (n <= m)%nat)
  (w : nat -> A)
  : seq_rect (seq_pad B n) m w <-> seq_rect B n w.
Proof.
  split; intros r.
  - apply (snd (seq_rect_iff B n w)). intros i li.
    pose proof (fst (seq_rect_iff _ m w) r i (lt_lt_leq_trans li l)) as b.
    unfold seq_pad in b. destruct (dec (i < n)%nat) as [_ | ni]; [exact b | destruct (ni li)].
  - apply (snd (seq_rect_iff _ m w)). intros i li. unfold seq_pad.
    destruct (dec (i < n)%nat) as [ln | _]; [exact (fst (seq_rect_iff B n w) r i ln) | exact tt].
Qed.

Lemma seq_rect_meet_iff {A : Type} (B B' : nat -> A -> HProp) (m : nat) (w : nat -> A)
  : seq_rect (fun i => B i ⊓ B' i) m w <-> (seq_rect B m w * seq_rect B' m w)%type.
Proof.
  split.
  - intros r. pose proof (fst (seq_rect_iff _ m w) r) as h.
    exact (snd (seq_rect_iff B m w) (fun i l => fst (h i l)),
           snd (seq_rect_iff B' m w) (fun i l => snd (h i l))).
  - intros [r r']. apply (snd (seq_rect_iff _ m w)). intros i l.
    exact (fst (seq_rect_iff B m w) r i l, fst (seq_rect_iff B' m w) r' i l).
Qed.

(** One coordinate: [U] at [k], everything elsewhere. *)
Definition seq_point {A : Type} (k : nat) (U : A -> HProp) (i : nat) : A -> HProp
  := match dec_paths i k with
     | inl _ => U
     | inr _ => ⊤
     end.

Section Rectangles.
  Context {A : Type} `{IsSigmaAlgebra A}.

  Global Instance ispisystem_seq_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsPiSystem (@is_seq_rect A _).
  Proof.
    intros U V [n [B [mB p]]] [n' [B' [mB' p']]]. destruct p, p'.
    refine ((n + n')%nat; (fun i => seq_pad B n i ⊓ seq_pad B' n' i; (_, _))).
    - intros i. unfold seq_pad.
      destruct (dec (i < n)%nat), (dec (i < n')%nat); refine (measurable_meet _ _ _ _);
        first [exact (mB i) | exact (mB' i) | exact measurable_top].
    - apply path_subset; intros w r.
      + pose proof (fst (seq_rect_meet_iff _ _ _ w) r) as [r1 r2].
        exact (fst (seq_rect_pad_iff B n _ (leq_add_r _ _) w) r1,
               fst (seq_rect_pad_iff B' n' _ (leq_add_l _ _) w) r2).
      + destruct r as [r1 r2]. apply (snd (seq_rect_meet_iff _ _ _ w)).
        exact (snd (seq_rect_pad_iff B n _ (leq_add_r _ _) w) r1,
               snd (seq_rect_pad_iff B' n' _ (leq_add_l _ _) w) r2).
  Qed.

  Lemma seq_rect_of_cylinder `{ua : Univalence}
      (V : (nat -> A) -> HProp) (cV : is_cylinder V) : is_seq_rect V.
  Proof.
    destruct cV as [k [U [mU p]]]. destruct p.
    refine (S k; (seq_point k U; (_, _))).
    - intros i. unfold seq_point. destruct (dec_paths i k); [exact mU | exact measurable_top].
    - apply path_subset; intros w r.
      + pose proof (fst (seq_rect_iff _ (S k) w) r k (leq_refl _)) as b.
        unfold seq_point in b. destruct (dec_paths k k) as [_ | q]; [exact b | destruct (q idpath)].
      + apply (snd (seq_rect_iff _ (S k) w)). intros i l. unfold seq_point.
        destruct (dec_paths i k) as [q | _]; [destruct q; exact r | exact tt].
  Qed.

  Lemma generated_seq_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (nat -> A) -> HProp) (mE : measurable_seq_small E)
    : measurable_generated is_seq_rect E.
  Proof.
    refine (@generated_least _ is_cylinder (measurable_generated is_seq_rect)
              (issigmaalgebra_generated _) _ E (fst (measurable_seq_small_iff E) mE)).
    intros V cV. exact (generated_base _ V (seq_rect_of_cylinder V cV)).
  Qed.
End Rectangles.

(** * 2. Uniqueness *)

Section Unique.

  (** A probability measure on sequences giving every rectangle the
      product of the masses of its sides is the product (Mathlib's
      [eq_infinitePi]). *)
  Theorem seq_infinite_prod_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} `{HasTrChoice0 : !HasTrChoice 0 nat}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (nu : ((nat -> A) -> HProp) -> ennreal) (hnu : IsMassOne nu)
    (hrect : forall B : nat -> A -> HProp, (forall i, is_measurable (B i))
             -> forall n, nu (seq_rect B n) = eprod_upto (fun i => mu i (B i)) n)
    (E : (nat -> A) -> HProp) (mE : measurable_seq_small E)
    : nu E = seq_infinite_prod mu c E.
  Proof.
    pose (P := seq_infinite_prod mu c).
    pose proof (ismassone_seq_infinite_prod mu c hmu) as hP.
    pose proof (fst hnu). pose proof (fst hP).
    pose proof (isfinitemeasure_to_real_measurable nu (mass_one_finite nu hnu)).
    pose proof (isfinitemeasure_to_real_measurable P (mass_one_finite P hP)).
    refine ((of_real_to_real _ (mass_one_finite nu hnu E mE))^ @ _
            @ of_real_to_real _ (mass_one_finite P hP E mE)).
    apply ap.
    assert (mC : forall V, is_seq_rect V -> is_measurable V).
    { intros V [n [B [mB p]]]. destruct p. exact (measurable_seq_small_change _ (measurable_seq_rect B mB n)). }
    assert (hC : forall V, is_seq_rect V -> to_real (nu V) = to_real (P V)).
    { intros V [n [B [mB p]]]. destruct p. apply ap.
      exact (hrect B mB n @ (seq_infinite_prod_rect mu c hmu B mB n)^). }
    assert (ht : to_real (nu ⊤) = to_real (P ⊤)) by exact (ap to_real (snd hnu @ (snd hP)^)).
    exact (measure_unique_choice (fun U => to_real (nu U)) (fun U => to_real (P U)) is_seq_rect
             mC hC ht E (generated_seq_rect E mE)).
  Qed.

  (** The product does not depend on the tail [c] of its finite approximations. *)
  Corollary seq_infinite_prod_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} `{HasTrChoice0 : !HasTrChoice 0 nat}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (c' : nat -> A) (E : (nat -> A) -> HProp)
    (mE : measurable_seq_small E)
    : seq_infinite_prod mu c' E = seq_infinite_prod mu c E.
  Proof.
    exact (seq_infinite_prod_unique mu c hmu _ (ismassone_seq_infinite_prod mu c' hmu)
             (seq_infinite_prod_rect mu c' hmu) E mE).
  Qed.
End Unique.

(** * 3. Examples *)

Example seq_pad_below {A : Type} (B : nat -> A -> HProp) : seq_pad B 2 0 = B 0%nat := idpath.

Example seq_pad_above {A : Type} (B : nat -> A -> HProp) : seq_pad B 1 3 = ⊤ := idpath.

Example seq_point_at {A : Type} (U : A -> HProp) : seq_point 1 U 1 = U := idpath.

Example is_seq_rect_of {A : Type} `{Measurable A} (B : nat -> A -> HProp)
  (mB : forall i, is_measurable (B i)) (n : nat)
  : is_seq_rect (seq_rect B n) := (n; (B; (mB, idpath))).
