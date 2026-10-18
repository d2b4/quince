(** Finite probability spaces. A finite probability space is a finite
    type of outcomes with a non-negative mass function whose sum, over
    the type, is [1]; the sum is Combinatorics/FiniteSum's [fsum], which
    needs no chosen enumeration. Events are decidable subsets, given as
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
    Dependencies: Combinatorics ListSum, FinSumPermute, FiniteSum;
    Reals Axioms, Ring, Order, Inequalities; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, OrderedRing; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing.
From Quince.Combinatorics Require Import ListSum FinSumPermute FiniteSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
Local Open Scope hierarchy_scope.

(** * 1. Sums of reals over a finite type *)

#[export] Instance R_plus_commonoid : IsCommutativeMonoid (A := R) plus zero
  := semiring_plus_monoid (IsSemiRing := issemiring_isring (A := R)).

Lemma sum_fin_scal (n : nat) (c : R) (f : Fin n -> R)
  : sum_fin n (fun k => c * f k) = c * sum_fin n f.
Proof.
  induction n as [| n IH].
  - change (0 = c * 0 :> R). ring_paths.
  - refine (ap (fun w => w + _) (IH _) @ _). change (c * sum_fin n (fun k => f (inl k)) + c * f (inr tt)
      = c * (sum_fin n (fun k => f (inl k)) + f (inr tt))). ring_paths.
Qed.

Lemma sum_fin_le (n : nat) (f g : Fin n -> R) (h : forall k, f k ≤ g k)
  : sum_fin n f ≤ sum_fin n g.
Proof.
  induction n as [| n IH].
  - exact (Rle_refl 0).
  - exact (Rplus_le_compat _ _ _ _ (IH _ _ (fun k => h (inl k))) (h (inr tt))).
Qed.

Lemma sum_fin_const (n : nat) (c : R) : sum_fin n (fun _ => c) = INR n * c.
Proof.
  induction n as [| n IH].
  - change (0 = 0 * c :> R). ring_paths.
  - refine (ap (fun w => w + c) IH @ _). change (INR n * c + c = (1 + INR n) * c). ring_paths.
Qed.

Section RealSums.

  Context {X : Type} `{Finite X}.

  Lemma fsum_scal (c : R) (f : X -> R) : fsum (fun x => c * f x) = c * fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    rewrite (fsum_enum _ e f). refine (fsum_enum _ e _ @ _). exact (sum_fin_scal _ c _).
  Qed.

  Lemma fsum_le (f g : X -> R) (h : forall x, f x ≤ g x) : fsum f ≤ fsum g.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    rewrite (fsum_enum _ e f), (fsum_enum _ e g). exact (sum_fin_le _ _ _ (fun k => h _)).
  Qed.

  Lemma fsum_nonneg (f : X -> R) (h : forall x, 0 ≤ f x) : 0 ≤ fsum f.
  Proof. exact (Rle_rewrite_l fsum_zero (fsum_le _ f h)). Qed.

End RealSums.

(** * 2. Finite probability spaces *)

Record FinProbSpace := Build_FinProbSpace {
  fp_outcome : Type ;
  fp_finite : Finite fp_outcome ;
  fp_mass : fp_outcome -> R ;
  fp_mass_nonneg : forall w, 0 ≤ fp_mass w ;
  fp_mass_sum : fsum fp_mass = 1 }.

#[export] Existing Instance fp_finite.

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
    unfold ev_or, ev_and. destruct (E w), (F w); cbn; ring_paths.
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
      unfold ev_not. destruct (E w); cbn; ring_paths. }
    refine (_ @ ap (fun w => w - prob E) e). ring_paths.
  Qed.

End Events.

(** * 4. The uniform space *)

Definition uniform_space (n : nat) : FinProbSpace.
Proof.
  refine (Build_FinProbSpace (Fin (S n)) _ (fun _ => / INR (S n))
            (fun _ => Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))) _).
  refine (fsum_fin _ _ @ sum_fin_const _ _ @ _).
  pose proof (INR_S_pos n) as p. field_paths. exact (Rlt_Req_neq' _ p).
Defined.

Example uniform_space_mass (n : nat) (k : Fin (S n)) : fp_mass (uniform_space n) k = / INR (S n)
  := idpath.
