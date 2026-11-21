(** Probability spaces as measure spaces. A probability measure on a
    type with a σ-algebra is a finite measure of total mass [1]; the
    record [ProbabilitySpace] bundles a carrier, its σ-algebra and a
    probability measure on it. Under Univalence and [ExcludedMiddle]
    the probability of an event lies in [[0, 1]] (its lower bound,
    [probability_nonneg], needs neither), the complement of an event
    has probability [1 - P U], and the probability of a union is at
    most the sum. A finite measure of positive total mass, divided
    by that mass, is a probability measure; under [ExcludedMiddle] and
    Univalence every point carries a Dirac probability measure.

    Original; Folland, *Real Analysis*, sections 1.3 and 10.1, for the
    statements. The finite probability spaces of Probability/FiniteSpace
    are the discrete case with decidable events.

    Contents:
    1. Probability measures and probability spaces
    2. Elementary laws
    3. Normalising a finite measure
    4. The Dirac measure

    Layer: Probability.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Sum.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone.

Local Open Scope hierarchy_scope.

(** * 1. Probability measures and probability spaces *)

Class IsProbabilityMeasure `{lem : ExcludedMiddle} `{ua : Univalence}
  {X : Type} `{Measurable X} (P : (X -> HProp) -> R) := {
  probability_finite :: IsFiniteMeasure P ;
  probability_top : P ⊤ = 1 }.

Record ProbabilitySpace `{lem : ExcludedMiddle} `{ua : Univalence} := {
  pspace_carrier :> Type ;
  pspace_measurable :: Measurable pspace_carrier ;
  pspace_is_sigma_algebra :: IsSigmaAlgebra pspace_carrier ;
  pspace_prob : (pspace_carrier -> HProp) -> R ;
  pspace_is_probability :: IsProbabilityMeasure pspace_prob }.

Arguments Build_ProbabilitySpace {lem ua} _ _ _ _ _.

(** * 2. Elementary laws *)

Section Laws.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  Lemma probability_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (U : X -> HProp) (mU : is_measurable U) : 0 ≤ P U.
  Proof. exact (measure_nonneg U mU). Qed.

  Lemma prob_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (U : X -> HProp) (mU : is_measurable U) : P U ≤ 1.
  Proof. exact (Rle_rewrite_r probability_top (measure_le_top P U mU)). Qed.

  Theorem prob_compl `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (U : X -> HProp) (mU : is_measurable U) : P (complement U) = 1 - P U.
  Proof.
    assert (e : P ⊤ = P U + P (complement U)).
    { refine (measure_ext P _ _ _ _ @ measure_join P U _ mU (measurable_compl U mU) _).
      - intros x _. destruct (LEM (U x) _) as [u|nu].
        + exact (tr (inl u)).
        + exact (tr (inr nu)).
      - intros x _. exact tt.
      - intros x u nu. exact (nu u). }
    rewrite probability_top in e. rewrite e. cring_paths.
  Qed.

  Corollary prob_join_le `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : P (U ⊔ V) ≤ P U + P V.
  Proof. exact (measure_join_le P U V mU mV). Qed.

  (** A space carrying a probability measure is merely inhabited. *)
  Lemma probability_merely `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    : merely X.
  Proof.
    destruct (LEM (merely X) _) as [i | ni]; [exact i |].
    assert (e : (⊤ : X -> HProp) = ⊥).
    { apply path_subset; intros x a; [destruct (ni (tr x)) | destruct a]. }
    pose proof (probability_top (P := P)) as t. rewrite e, measure_bot in t.
    destruct (R1_neq_R0 t^).
  Qed.

End Laws.

(** * 3. Normalising a finite measure *)

Definition normalize `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  (mu : (X -> HProp) -> R) : (X -> HProp) -> R
  := fun U => / mu ⊤ * mu U.

Example normalize_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  (mu : (X -> HProp) -> R) (U : X -> HProp)
  : normalize mu U = / mu ⊤ * mu U := idpath.

Definition isprobabilitymeasure_normalize `{lem : ExcludedMiddle} `{ua : Univalence}
  {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu} (p : 0 < mu ⊤)
  : IsProbabilityMeasure (normalize mu).
Proof.
  snapply Build_IsProbabilityMeasure.
  - exact (isfinitemeasure_scal (/ mu ⊤) (Rlt_le_incl _ _ (Rinv_pos _ p)) mu).
  - exact (Rinv_l_left _ (Rlt_neq _ p)).
Qed.

(** * 4. The Dirac measure *)

Section Dirac.

  Context {X : Type} (x0 : X).

  Definition dirac `{lem : ExcludedMiddle} (U : X -> HProp) : R
    := match LEM (U x0) _ with inl _ => 1 | inr _ => 0 end.

  Lemma dirac_in `{lem : ExcludedMiddle} (U : X -> HProp) (u : U x0) : dirac U = 1.
  Proof. unfold dirac. destruct (LEM (U x0) _) as [_|nu]; [reflexivity | destruct (nu u)]. Qed.

  Lemma dirac_out `{lem : ExcludedMiddle} (U : X -> HProp) (nu : ~ U x0) : dirac U = 0.
  Proof. unfold dirac. destruct (LEM (U x0) _) as [u|_]; [destruct (nu u) | reflexivity]. Qed.

  Lemma dirac_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (U : X -> HProp) : 0 ≤ dirac U.
  Proof.
    unfold dirac. destruct (LEM (U x0) _).
    - exact (Rlt_le_incl _ _ Rlt_0_1).
    - exact (Rle_refl 0).
  Qed.

  Lemma dirac_sum_before `{lem : ExcludedMiddle} `{ua : Univalence}
    (U : nat -> X -> HProp) (dU : Disjoint U) (k : nat) (u : U k x0)
    (n : nat) (p : (n < k)%nat)
    : sum_f_R0 (fun i => dirac (U i)) n = 0.
  Proof.
    induction n as [| n IH].
    - refine (Rplus_0_l _ @ dirac_out _ _). intro v. destruct (dU 0%nat k x0 v u).
      exact (lt_irrefl _ p).
    - refine (tech5 _ n @ _).
      refine (ap011 plus (IH (lt_trans (leq_refl _) p)) (dirac_out _ _) @ Rplus_0_l _).
      intro v. destruct (dU (S n) k x0 v u). exact (lt_irrefl _ p).
  Qed.

  Lemma dirac_sum_after `{lem : ExcludedMiddle} `{ua : Univalence}
    (U : nat -> X -> HProp) (dU : Disjoint U) (k : nat) (u : U k x0)
    (j : nat)
    : sum_f_R0 (fun i => dirac (U i)) (j + k) = 1.
  Proof.
    induction j as [| j IH].
    - destruct k as [| k'].
      + exact (Rplus_0_l _ @ dirac_in _ u).
      + refine (tech5 _ k' @ _).
        refine (ap011 plus (dirac_sum_before U dU (S k') u k' (leq_refl _)) (dirac_in _ u) @ _).
        exact (Rplus_0_l _).
    - refine (tech5 _ (j + k) @ _).
      refine (ap011 plus IH (dirac_out _ _) @ Rplus_0_r _).
      intro v. pose proof (dU _ _ x0 v u) as e.
      refine (lt_irrefl k (transport (fun m => (k < m)%nat) e _)).
      exact (leq_succ (leq_add_l k j)).
  Qed.

  Global Instance isprobabilitymeasure_dirac `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Measurable X} : IsProbabilityMeasure dirac.
  Proof.
    snapply Build_IsProbabilityMeasure; [snapply Build_IsFiniteMeasure |].
    - intros U _. exact (dirac_nonneg U).
    - exact (dirac_out ⊥ idmap).
    - intros U _ dU. destruct (LEM (merely {k : nat & U k x0}) _) as [s | ns].
      + strip_truncations. destruct s as [k u].
        refine (Un_cv_unshift _ _ k _). rewrite (dirac_in (sup U) (tr (k; u))).
        exact (Un_cv_ext (fun _ => 1) _ _ (fun j => (dirac_sum_after U dU k u j)^)
                 (Un_cv_const 1)).
      + rewrite (dirac_out (sup U) ns).
        refine (Un_cv_ext (fun _ => 0) _ _ _ (Un_cv_const 0)).
        intro n. symmetry. induction n as [| n IH].
        * exact (Rplus_0_l _ @ dirac_out _ (fun v => ns (tr (0%nat; v)))).
        * refine (tech5 _ n @ ap011 plus IH (dirac_out _ (fun v => ns (tr (S n; v)))) @ _).
          exact (Rplus_0_l _).
    - exact (dirac_in ⊤ tt).
  Qed.

  Example dirac_at `{lem : ExcludedMiddle} (U : X -> HProp)
    : dirac U = match LEM (U x0) _ with inl _ => 1 | inr _ => 0 end := idpath.

End Dirac.

Example prob_top_at `{lem : ExcludedMiddle} `{ua : Univalence} (S : ProbabilitySpace)
  : pspace_prob S ⊤ = 1 := probability_top.

