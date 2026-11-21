(** Finite measures are determined by a π-system. Two finite measures on
    a σ-algebra that agree on the whole space and on a π-system of
    measurable subsets agree on the σ-algebra it generates: the
    measurable subsets on which they agree are a λ-system, the whole
    space being in it, complements by finite additivity, and disjoint
    unions by the uniqueness of the limit of the partial sums, so
    Dynkin's theorem applies. Without choice the generated σ-algebra is
    read one universe above the measures' σ-algebra, so this does not
    reach measures on the generated σ-algebra itself; under countable
    choice, through [SigmaTree], it does, and two finite measures that
    agree on a π-system generating the σ-algebra, and on the whole space,
    are equal on every measurable subset.

    Re-proved from FormalML ProbTheory/Dynkin
    ([pi_prob_extension_unique]; the module names no author; IBM's
    FormalML project); Durrett, *Probability: Theory and Examples*,
    5th ed. (version of 11 January 2019), Theorem A.1.5, p. 457, for the
    case of finite measures: its sequence [Aₙ ↑ Ω] in the π-system with
    [νᵢ(Aₙ) < ∞] is here the agreement on the whole space. The σ-finite
    statement is [Measure/SigmaFiniteUnique].
    Changes: finite measures in place of probability measures, so the
    agreement on the whole space is a hypothesis; the measures defined on
    a σ-algebra containing the generated one rather than on the generated
    one itself.

    Contents:
    1. The subsets on which two measures agree
    2. Uniqueness

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/Dynkin
    (`pi_prob_extension_unique`, lines 544-648 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 697 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated FiniteMeasure MeasureMonotone
  PiLambda Dynkin SigmaTree.

Local Open Scope hierarchy_scope.

Section Unique.

  (** * 1. The subsets on which two measures agree *)

  Definition measure_agree
      {X : Type} {H : Measurable X} (mu nu : (X -> HProp) -> R)
      (U : X -> HProp) : Type := is_measurable U * (mu U = nu U).

  Example measure_agree_at
      {X : Type} {H : Measurable X} (mu nu : (X -> HProp) -> R) (U : X -> HProp)
    : measure_agree mu nu U = (is_measurable U * (mu U = nu U))%type := idpath.

  Lemma measure_agree_complement `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      (U V : X -> HProp) (htop : mu ⊤ = nu ⊤)
    (aU : measure_agree mu nu U) (c : forall x, V x <-> ~ U x)
    : measure_agree mu nu V.
  Proof.
    destruct aU as [mU e].
    pose proof (measurable_complement_of U V mU c) as mV.
    assert (d : forall x, U x -> V x -> Empty) by (intros x u v; exact (fst (c x) v u)).
    assert (t : U ⊔ V = ⊤).
    { apply path_subset; [intros x _; exact tt |]. intros x _.
      destruct (LEM (U x) _) as [u | nu'];
        [exact (tr (inl u)) | exact (tr (inr (snd (c x) nu')))]. }
    pose proof ((measure_join mu U V mU mV d)^ @ ap mu t) as jm.
    pose proof ((measure_join nu U V mU mV d)^ @ ap nu t) as jn.
    refine (mV, _). transitivity ((mu U + mu V) - mu U); [cring_paths |].
    rewrite jm, htop, e, <- jn. cring_paths.
  Qed.

  Lemma measure_agree_disjoint_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      (U : nat -> X -> HProp) (aU : forall n, (measure_agree mu nu) (U n))
    (d : Disjoint U)
    : measure_agree mu nu (sup U).
  Proof.
    pose (mU := fun n => fst (aU n)).
    pose proof (measure_sigma_additive (X := X) (mu := mu) U mU d) as cm.
    pose proof (measure_sigma_additive (X := X) (mu := nu) U mU d) as cn.
    assert (q : (fun n => mu (U n)) = (fun n => nu (U n))).
    { apply path_forall. intros n. exact (snd (aU n)). }
    rewrite q in cm. exact (measurable_sup U mU, UL_sequence _ _ _ cm cn).
  Qed.

  Definition islambdasystem_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      (htop : mu ⊤ = nu ⊤) : IsLambdaSystem (measure_agree mu nu)
    := Build_IsLambdaSystem X (measure_agree mu nu) (fun _ => _) (measurable_top, htop)
         (fun U V aU c => (measure_agree_complement mu nu) U V htop aU c) (measure_agree_disjoint_sup mu nu).

  (** * 2. Uniqueness *)

  (** Finite measures that agree on the whole space and on a π-system of
      measurable subsets agree on the σ-algebra it generates, whose sets
      are measurable; [measure_agree_pi] gives both at one reading of the
      generated σ-algebra. *)
  Theorem measure_agree_pi `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (mC : forall V, C V -> is_measurable V) (hC : forall V, C V -> mu V = nu V)
    (htop : mu ⊤ = nu ⊤) (U : X -> HProp) (g : measurable_generated C U)
    : measure_agree mu nu U.
  Proof.
    exact (dynkin C (measure_agree mu nu) (IsLambdaSystem0 := islambdasystem_agree mu nu htop)
             (fun V c => (mC V c, hC V c)) U g).
  Qed.

  Theorem measure_unique_pi `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (mC : forall V, C V -> is_measurable V) (hC : forall V, C V -> mu V = nu V)
    (htop : mu ⊤ = nu ⊤) (U : X -> HProp) (g : measurable_generated C U)
    : mu U = nu U.
  Proof. exact (snd (measure_agree_pi mu nu C mC hC htop U g)). Qed.

  (** The generated σ-algebra read at any universe, under countable
      choice, so also when it is the σ-algebra of the measures. *)
  Theorem measure_unique_choice `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      `{HasTrChoice 0 nat} (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (mC : forall V, C V -> is_measurable V) (hC : forall V, C V -> mu V = nu V)
    (htop : mu ⊤ = nu ⊤) (U : X -> HProp) (g : measurable_generated C U)
    : mu U = nu U.
  Proof.
    exact (snd (dynkin_choice C (measure_agree mu nu) (IsLambdaSystem0 := islambdasystem_agree mu nu htop)
                  (fun V c => (mC V c, hC V c)) U g)).
  Qed.

  (** If the π-system generates the σ-algebra, the measures are equal on
      every measurable subset. *)
  Corollary measure_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu nu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} `{IsFiniteMeasure1 : !IsFiniteMeasure nu}
      `{HasTrChoice 0 nat} (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (mC : forall V, C V -> is_measurable V) (hC : forall V, C V -> mu V = nu V)
    (htop : mu ⊤ = nu ⊤) (gen : forall U, is_measurable U -> measurable_generated C U)
    (U : X -> HProp) (mU : is_measurable U)
    : mu U = nu U.
  Proof. exact (measure_unique_choice mu nu C mC hC htop U (gen U mU)). Qed.

End Unique.

Example islambdasystem_agree_top `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X}
  (mu nu : (X -> HProp) -> R) `{!IsFiniteMeasure mu} `{!IsFiniteMeasure nu} (htop : mu ⊤ = nu ⊤)
  : @lambda_top X _ (islambdasystem_agree mu nu htop) = (measurable_top, htop) := idpath.
