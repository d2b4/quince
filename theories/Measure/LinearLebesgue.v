(** Lebesgue measurable sets under a matrix. The Lebesgue measurable
    subsets of [Rⁿ] are here those of the completion of the Borel
    measure [λⁿ] ([Completion]), with the completed measure [λ̄ⁿ]. For an
    invertible matrix [A] and a Lebesgue measurable [E], the preimage
    [A⁻¹ E] and the image [A E] are Lebesgue measurable, with
    [λ̄ⁿ(A⁻¹ E) = |det A|⁻¹ λ̄ⁿ(E)] and [λ̄ⁿ(A E) = |det A| λ̄ⁿ(E)]: if [E]
    agrees with a Borel [F] off a null set [N], then [A⁻¹ E] agrees with
    the Borel [A⁻¹ F] off [A⁻¹ N], null by [LinearElementary]. For a
    singular [T], the image [T(E)] of any subset lies in a Borel null
    hyperplane ([LinearSingular]), so it is Lebesgue measurable of
    measure [0], which is [|det T| λ̄ⁿ(E)]. The first two rest on a lemma
    for any two measures: preimages along a map that scale measurable
    sets by [c] carry the completion of one into the other, scaling by
    [c].

    Original, following Tao, *An Introduction to Measure Theory* (AMS,
    2011), author's preliminary version, Exercise 1.2.21, p. 41 (read on
    the rendered page 2026-11-14), for every linear [T] given by a
    matrix, invertible or singular. Tao's Lebesgue measurable sets are
    defined through the outer measure; his Exercise 1.4.27, p. 94, that
    they are the completion of the Borel sets, is not proved here, and
    the completion stands in for them.

    Contents:
    1. Completions along a map that scales measure
    2. The Lebesgue σ-algebra and measure on [Rⁿ]
    3. Invertible matrices
    4. Singular matrices

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Fin Notations Subsets Projective.
From Quince.Reals Require Import Axioms Abs.
From Quince.Algebra Require Import Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Determinant LinearMap.
From Quince.Topology Require Import Compact.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedArith ExtendedSeries Measure
  VecSigma
  LebesgueVec LinearChange LinearElementary LinearSingular AlmostEverywhere Completion
  CompletionUnique.

Local Open Scope hierarchy_scope.

(** * 1. Completions along a map that scales measure *)

(** If preimages along [g] scale measurable sets by [c], from [nu] to [mu],
    they carry the completion of [nu] into that of [mu], scaling it by [c]. *)
Lemma completion_preimage `{lem : ExcludedMiddle} `{ua : Univalence} {X Y : Type}
  `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (nu : (Y -> HProp) -> ennreal) `{!IsMeasure nu}
  (g : X -> Y) (mg : forall F, is_measurable F -> is_measurable (preimage g F)) (c : ennreal)
  (h : forall F, is_measurable F -> mu (preimage g F) = c * nu F)
  (E : Y -> HProp) (mE : measurable_completion nu E)
  : prod (measurable_completion mu (preimage g E))
      (completion_measure mu (preimage g E) = c * completion_measure nu E).
Proof.
  strip_truncations. destruct mE as [F [mF a]].
  pose proof (mg F mF) as mgF.
  assert (ag : ae mu (fun x => preimage g E x <-> preimage g F x)).
  { refine (Build_ae mu (preimage g (ae_null a)) (mg _ (ae_measurable a)) _ _).
    - rewrite (h _ (ae_measurable a)), (ae_zero a). exact (ennreal_mult_zero_r _).
    - intros x k. exact (ae_holds a (g x) k). }
  split.
  - exact (tr (preimage g F; (mgF, ag))).
  - rewrite (completion_measure_eq mu _ _ mgF ag), (completion_measure_eq nu E F mF a).
    exact (h F mF).
Qed.

(** * 2. The Lebesgue σ-algebra and measure on [Rⁿ] *)

(** The completion of the Borel σ-algebra under [λⁿ]. *)
Definition measurable_lebesgue_vec `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : Measurable (Fin n -> R)
  := measurable_completion (lebesgue_vec n).

(** The completed measure [λ̄ⁿ]. *)
Definition lebesgue_vec_complete `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : ((Fin n -> R) -> HProp) -> ennreal
  := completion_measure (lebesgue_vec n).

Example measurable_lebesgue_vec_bot `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  : measurable_lebesgue_vec n ⊥
  := completion_of_measurable (lebesgue_vec n) ⊥ measurable_bot.

Example lebesgue_vec_complete_at `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  (E : (Fin n -> R) -> HProp)
  : lebesgue_vec_complete n E = completion_measure (lebesgue_vec n) E := idpath.

Lemma issigmaalgebra_lebesgue_vec `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  : @IsSigmaAlgebra (Fin n -> R) (measurable_lebesgue_vec n).
Proof. exact (issigmaalgebra_completion (lebesgue_vec n)). Qed.

Lemma ismeasure_lebesgue_vec_complete `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  : IsMeasure (X := (Fin n -> R)) (H := (measurable_lebesgue_vec n)) (lebesgue_vec_complete n).
Proof. exact (ismeasure_completion (lebesgue_vec n)). Qed.

(** On Borel sets [λ̄ⁿ] is [λⁿ]. *)
Lemma lebesgue_vec_complete_borel `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec_complete n E = lebesgue_vec n E.
Proof. exact (completion_measure_measurable (lebesgue_vec n) E mE). Qed.

(** * 3. Invertible matrices *)

(** [A⁻¹ E] is Lebesgue measurable, with [λ̄ⁿ(A⁻¹ E) = |det A|⁻¹ λ̄ⁿ(E)]. *)
Theorem lebesgue_vec_complete_linear `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (E : (Fin n -> R) -> HProp) (mE : measurable_lebesgue_vec n E)
  : prod (measurable_lebesgue_vec n (preimage (matrix_apply A) E))
      (lebesgue_vec_complete n (preimage (matrix_apply A) E)
       = of_real (/ Rabs (det A)) * lebesgue_vec_complete n E).
Proof.
  refine (completion_preimage (lebesgue_vec n) (lebesgue_vec n) (matrix_apply A) _ _ _ E mE).
  - intros F mF. exact (measurable_matrix_apply n A F (measurable_vec_change n F mF)).
  - intros F mF. exact (lebesgue_vec_linear n A B inv F (measurable_vec_change n F mF)).
Qed.

(** Tao's Exercise 1.2.21 for invertible [A]: [A E] is Lebesgue measurable,
    with [λ̄ⁿ(A E) = |det A| λ̄ⁿ(E)]. *)
Theorem lebesgue_vec_complete_image `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (E : (Fin n -> R) -> HProp) (mE : measurable_lebesgue_vec n E)
  : prod (measurable_lebesgue_vec n (subset_image (matrix_apply A) E))
      (lebesgue_vec_complete n (subset_image (matrix_apply A) E)
       = of_real (Rabs (det A)) * lebesgue_vec_complete n E).
Proof.
  rewrite (image_matrix_inverse A B inv E).
  refine (completion_preimage (lebesgue_vec n) (lebesgue_vec n) (matrix_apply B) _ _ _ E mE).
  - intros F mF. exact (measurable_matrix_apply n B F (measurable_vec_change n F mF)).
  - intros F mF. exact (lebesgue_vec_linear_image n A B inv F (measurable_vec_change n F mF)).
Qed.

(** * 4. Singular matrices *)

(** Tao's Exercise 1.2.21 for singular [T]: the image of any subset is
    Lebesgue measurable, of measure [0 = |det T| λ̄ⁿ(E)]. *)
Theorem lebesgue_vec_complete_singular `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat}
  (n : nat)
  (T : matrix (R := R) n n) (d : det T = 0)
  (E : (Fin n -> R) -> HProp)
  : prod (measurable_lebesgue_vec n (subset_image (matrix_apply T) E))
      (lebesgue_vec_complete n (subset_image (matrix_apply T) E)
       = of_real (Rabs (det T)) * lebesgue_vec_complete n E).
Proof.
  destruct (lebesgue_vec_singular_image n T d) as [N [[mN zN] s]].
  pose proof (completion_complete (lebesgue_vec n) _ N
                (completion_of_measurable _ N (measurable_vec_change n N mN))
                (completion_measure_measurable _ N (measurable_vec_change n N mN) @ zN)
                (s E)) as [m z].
  refine (m, z @ _).
  rewrite d, Rabs_R0, of_real_zero. exact (ennreal_mult_zero_l _)^.
Qed.
