(** The σ-algebra on sequences, and pairs of measurable maps. For a
    measurable space [A], a cylinder is a subset [{h | h k ∈ U}] of
    [nat -> A] with [U] measurable; the cylinders generate the
    σ-algebra on sequences, for which every coordinate is measurable,
    and a map into [nat -> A] is measurable as soon as each of its
    coordinates is. Likewise a pair [x ↦ (f x, g x)] of measurable maps
    is measurable into the product σ-algebra, the preimage of a
    rectangle [U × V] being the meet of the preimages. Examples: the
    σ-algebra on sequences at a subset, the cylinder at a coordinate.

    Original; Folland, *Real Analysis*, section 1.2 (Proposition 1.4)
    and section 2.1 (Proposition 2.4), for the statements; for the
    history-dependent forms of Dvoretzky's theorem.

    Contents:
    1. Sequences
    2. Pairs
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap ProductSigma.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Sequences *)

Section Sequences.
  Context {A : Type} `{Measurable A}.

  (** The cylinder [{h | h k ∈ U}], [U] measurable. *)
  Definition is_cylinder (E : (nat -> A) -> HProp) : Type
    := {k : nat & {U : A -> HProp & {_ : is_measurable U & (fun h => U (h k)) = E}}}.

  Definition measurable_seq : Measurable (nat -> A) := measurable_generated is_cylinder.

  Context `{!IsSigmaAlgebra A}.

  Lemma measurable_coord (k : nat) : @IsMeasurableMap (nat -> A) A measurable_seq _ (fun h => h k).
  Proof. intros U mU. exact (generated_base is_cylinder _ (k; (U; (mU; idpath)))). Qed.

  (** A map into sequences is measurable when each coordinate is. *)
  Lemma measurable_into_seq {X : Type} `{IsSigmaAlgebra X} (f : X -> nat -> A)
    (hf : forall k, IsMeasurableMap (fun x => f x k))
    : @IsMeasurableMap X (nat -> A) _ measurable_seq f.
  Proof.
    refine (measurable_into_generated _ _ _). intros E [k [U [mU p]]]. destruct p.
    exact (hf k U mU).
  Qed.
End Sequences.

(** * 2. Pairs *)

Section Pair.
  Context {X A B : Type} `{IsSigmaAlgebra X} `{Measurable A}
    `{Measurable B}.

  Lemma measurable_pair (f : X -> A) (g : X -> B) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : @IsMeasurableMap X (A * B) _ measurable_prod (fun x => (f x, g x)).
  Proof.
    refine (measurable_into_generated _ _ _). intros E [U [V [mU [mV p]]]]. destruct p.
    exact (measurable_meet _ _ (measurable_preimage (f := f) U mU)
             (measurable_preimage (f := g) V mV)).
  Qed.
End Pair.

(** * 3. Examples *)

Example measurable_seq_at {A : Type} `{Measurable A} (E : (nat -> A) -> HProp)
  : measurable_seq E = measurable_generated is_cylinder E := idpath.

Example cylinder_at {A : Type} `{Measurable A} (U : A -> HProp) (mU : is_measurable U) (k : nat)
  : is_cylinder (fun h => U (h k)) := (k; (U; (mU; idpath))).

End Classical.
