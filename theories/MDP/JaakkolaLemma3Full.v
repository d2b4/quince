(** Jaakkola, Jordan and Singh's lemma 3 without clipping: with
    [0 ≤ βₜ ≤ αₜ ≤ 1], each [Σₜ αₜ,ᵢ] divergent and [0 < γ < 1], the
    run [xₜ₊₁ = (1 - αₜ) xₜ + γ ‖xₜ‖ βₜ] tends to 0 almost surely. Its
    update commutes with nonnegative scaling, so by lemma 2
    ([MDP/JaakkolaLemma2]) it is enough that the run clipped to the
    unit ball tends to 0, which is [MDP/JaakkolaLemma3]; the clipped run
    is measurable when [α], [β] and [x₀] are.

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [lemma3_full_almost], lines 2364-2465 read; the module names no
    author; IBM's FormalML project).
    Changes: the update a definition with its homogeneity a lemma, in
    place of a local [pose] and two proofs of the same identity;
    coordinates [Fin n]; the clipped run's measurability by
    [MDP/JaakkolaClip]'s [measurable_clip].
    Against Lemma 3 of the paper (Jaakkola, Jordan and Singh, Neural
    Computation 6(6), 1994; p. 15 of the authors' copy): [βₜ ≤ αₜ ≤ 1]
    at every point almost surely in place of
    [E{βₙ(x) | Pₙ} ≤ E{αₙ(x) | Pₙ}]; the lemma's square-summability,
    divergent [Σ βₙ] and conditional independence of [αₙ] and [βₙ] not
    used.

    Contents:
    1. The update and the clipped run
    2. Lemma 3 without clipping

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`lemma3_full_almost`, lines 2364-2465 read; the counterexamples of lines
    2519-2839 off the path); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Abs.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableMap
  MeasurableReal AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.MDP Require Import TsitsiklisNorm JaakkolaClip JaakkolaLemma2 JaakkolaLemma3.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The update and the clipped run *)

Section Update.
  Context {X : Type} (n : nat) (g : R) (alpha beta : nat -> Fin n -> X -> R).

  (** [v ↦ (1 - αₜ) v + γ ‖v‖ βₜ]. *)
  Definition lemma3_update `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (z : X) (v : Fin n -> R) : Fin n -> R
    := fun i => (1 - alpha t i z) * v i + g * vmax_abs n v * beta t i z.

  Lemma lemma3_update_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (z : X) (b : R) (v : Fin n -> R) (hb : 0 ≤ b) (i : Fin n)
    : lemma3_update t z (fun j => b * v j) i = b * lemma3_update t z v i.
  Proof. unfold lemma3_update. rewrite vmax_abs_scale, (Rabs_pos_eq b hb). cring_paths. Qed.

  (** The run clipped to the unit ball. *)
  Fixpoint clipped_run `{lem : ExcludedMiddle} `{ua : Univalence}
      (x0 : Fin n -> X -> R) (t : nat) : Fin n -> X -> R
    := match t with
       | 0%nat => fun i z => clip n 1 (fun j => x0 j z) i
       | S t => fun i z => clip n 1 (lemma3_update t z (fun j => clipped_run x0 t j z)) i
       end.
End Update.

Example lemma3_update_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R) (v : Fin 1 -> R) (i : Fin 1)
  : lemma3_update 1 g (fun _ _ (_ : Unit) => 1) (fun _ _ _ => 0) 0 tt v i = 0.
Proof. unfold lemma3_update. cring_paths. Qed.

Example clipped_run_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R) (alpha beta : nat -> Fin 1 -> Unit -> R) (i : Fin 1)
  : clipped_run 1 g alpha beta (fun _ _ => 0) 0 i tt = 0.
Proof. simpl. unfold clip. cring_paths. Qed.

Section Measurable.
  Context {X : Type} `{IsSigmaAlgebra X} (n : nat) (g : R) (alpha beta : nat -> Fin n -> X -> R).

  Lemma measurable_clipped_run `{lem : ExcludedMiddle} `{ua : Univalence}
      (ma : forall t i, IsMeasurableMap (alpha t i)) (mb : forall t i, IsMeasurableMap (beta t i))
      (y0 : Fin n -> X -> R) (my : forall i, IsMeasurableMap (y0 i)) (t : nat) (i : Fin n)
    : IsMeasurableMap (clipped_run n g alpha beta y0 t i).
  Proof.
    revert i. induction t as [| t IH]; intros i; [exact (measurable_clip n 1 y0 my i) |].
    refine (measurable_clip n 1 (fun j z => lemma3_update n g alpha beta t z (fun k => clipped_run n g alpha beta y0 t k z) j)
              _ i).
    intros j. unfold lemma3_update.
    pose proof (measurable_vmax_abs n _ IH). pose proof (IH j). pose proof (ma t j). pose proof (mb t j).
    exact _.
  Qed.
End Measurable.

(** * 2. Lemma 3 without clipping *)

Section Lemma3Full.
  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).
  Context (n : nat) (g : R) (hg : 0 < g) (hg1 : g < 1) (alpha beta x : nat -> Fin n -> X -> R).

  Theorem jaakkola_lemma3 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (ma : forall t i, IsMeasurableMap (alpha t i)) (mb : forall t i, IsMeasurableMap (beta t i))
      (mx0 : forall i, IsMeasurableMap (x 0%nat i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + g * vmax_abs n (fun j => x t j z) * beta t i z)
      : ae (pmeasure P) (fun z => Un_cv (fun t => vmax_abs n (fun j => x t j z)) 0).
  Proof.
    pose (xc := clipped_run n g alpha beta (x 0%nat)).
    refine (jaakkola_lemma2 (pmeasure P) n 1 Rlt_0_1 (lemma3_update n g alpha beta)
              (fun t z b v hb i => lemma3_update_scale n g alpha beta t z b v hb i) x xc hrec
              (fun i z => idpath) (fun t i z => idpath) _).
    exact (jaakkola_lemma3_clipped P n 1 g Rlt_0_1 hg hg1 alpha beta xc
             (measurable_clipped_run n g alpha beta ma mb (x 0%nat) mx0) ha hb0 hba hd
             (fun z => clip_le n 1 Rlt_0_1 _) (fun t i z => idpath)).
  Qed.
End Lemma3Full.
