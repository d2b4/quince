(** A σ-finite pre-measure on an algebra of sets, given as a cover by
    members of finite measure, is exhausted by an increasing sequence of
    such members: the finite unions [F₀ ∪ ⋯ ∪ Fₖ] of the cover. They are
    members, they increase and cover, and each has finite measure, since
    a pre-measure on an algebra is subadditive on a union of two
    members ([premeasure_join_le], [premeasure_union_upto_finite]).
    So [exhaustion_of_cover] builds Measure/HahnKolmogorovUnique's
    [AlgebraExhaustion], and the Hahn–Kolmogorov extension is unique on
    the generated σ-algebra for a pre-measure σ-finite in the cover's
    sense ([hk_unique_cover]).

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), section 1.1, p. 4, read
    in the extracted text: a measure [μ] on an algebra is σ-finite when
    members [Aₙ] of finite measure cover [Ω], and the unions
    [A′ₙ = A₁ ∪ ⋯ ∪ Aₙ] make the cover increasing.

    Contents:
    1. Finite unions of members of finite measure
    2. The exhaustion and uniqueness
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Subsets Projective.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra SigmaGenerated Measure SetAlgebra
  HahnKolmogorov HahnKolmogorovUnique.

Local Open Scope hierarchy_scope.

Section Cover.

  (** * 1. Finite unions of members of finite measure *)

  (** [U ∪ V] is the disjoint union of [U] and [V \ U]. *)
  Lemma premeasure_join_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (A : (X -> HProp) -> Type) `{IsSetAlgebra0 : !IsSetAlgebra A}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure A mu0}
      (U V : X -> HProp) (aU : A U) (aV : A V)
    : mu0 (U ⊔ V) ≤ mu0 U + mu0 V.
  Proof.
    assert (e : U ⊔ V = U ⊔ (V ⊓ complement U)).
    { apply path_subset.
      - intros x w. strip_truncations. destruct w as [u | v]; [exact (tr (inl u)) |].
        destruct (LEM (U x) _) as [u | nu]; [exact (tr (inl u)) | exact (tr (inr (v, nu)))].
      - intros x w. strip_truncations. destruct w as [u | w]; [exact (tr (inl u)) | exact (tr (inr (fst w)))]. }
    rewrite e, (premeasure_join A mu0 U _ aU (setalg_diff A V U aV aU) (fun x u w => snd w u)).
    rewrite (ennreal_plus_comm (mu0 U)), (ennreal_plus_comm (mu0 U)).
    apply ennreal_plus_le_compat_r.
    exact (premeasure_mono A mu0 _ _ (setalg_diff A V U aV aU) aV (fun x w => fst w)).
  Qed.

  Lemma premeasure_union_upto_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (A : (X -> HProp) -> Type) `{IsSetAlgebra0 : !IsSetAlgebra A}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure A mu0}
      (F : nat -> X -> HProp) (aF : forall n, A (F n))
    (fF : forall n, mu0 (F n) <> infty) (k : nat)
    : mu0 (union_upto F k) <> infty.
  Proof.
    induction k as [| k IH]; [exact (fF 0%nat) |].
    refine (finite_le _ _ (premeasure_join_le A mu0 _ _ (setalg_union_upto A F aF k) (aF k.+1%nat)) _).
    exact (finite_plus _ _ IH (fF k.+1%nat)).
  Qed.

  (** * 2. The exhaustion and uniqueness *)

  Definition exhaustion_of_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (A : (X -> HProp) -> Type) `{IsSetAlgebra0 : !IsSetAlgebra A}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure A mu0}
      (F : nat -> X -> HProp) (aF : forall n, A (F n))
    (fF : forall n, mu0 (F n) <> infty) (cF : forall x, merely {n : nat & F n x})
    : AlgebraExhaustion A mu0.
  Proof.
    snapply (Build_AlgebraExhaustion A mu0 (union_upto F)).
    - exact (setalg_union_upto A F aF).
    - exact (fun k x w => tr (inl w)).
    - intro x. pose proof (cF x) as w. strip_truncations.
      exact (tr (w.1; subset_union_upto_in F w.1 x w.2)).
    - exact (premeasure_union_upto_finite A mu0 F aF fF).
  Defined. (* data: the exhaustion's sets, read by the Example *)

  Example exhaustion_of_cover_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (A : (X -> HProp) -> Type) `{IsSetAlgebra0 : !IsSetAlgebra A}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure A mu0}
      (F : nat -> X -> HProp) (aF : forall n, A (F n))
    (fF : forall n, mu0 (F n) <> infty) (cF : forall x, merely {n : nat & F n x})
    : aexh_set A mu0 (exhaustion_of_cover A mu0 F aF fF cF) 1 = F 0%nat ⊔ F 1%nat
    := idpath.

  (** Uniqueness of the extension for a pre-measure with a cover by
      members of finite measure. *)
  Theorem hk_unique_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (A : (X -> HProp) -> Type) `{IsSetAlgebra0 : !IsSetAlgebra A}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure A mu0}
      `{M : Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (hA : forall U, A U -> is_measurable U) (agree : forall U, A U -> mu U = mu0 U)
    `{HasTrChoice 0 nat}
    (F : nat -> X -> HProp) (aF : forall n, A (F n))
    (fF : forall n, mu0 (F n) <> infty) (cF : forall x, merely {n : nat & F n x})
    (E : X -> HProp) (g : measurable_generated A E)
    : mu E = hk_outer A mu0 E.
  Proof. exact (hk_unique_generated A mu0 mu hA agree (exhaustion_of_cover A mu0 F aF fF cF) E g). Qed.

End Cover.
