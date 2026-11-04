(** Independence passes along equal laws. If two random elements [V]
    and [V'] of a measurable space [W] have one law, then for measurable
    [gₖ : W -> R] the sequence [gₖ ∘ V] is independent when [gₖ ∘ V'] is
    ([independent_of_law]): an intersection of events [gₖ(V) ∈ Aₖ] is
    the preimage under [V] of the measurable set [∩ gₖ⁻¹(Aₖ)]
    ([preimage_sel_inter]), so each probability in the definition of
    mutual independence is the same for [V] and for [V'].

    Original; the definitions are Probability/Independence's.

    Contents:
    1. Preimages of selections
    2. Independence along equal laws

    Layer: Probability.
    Dependencies: Independence, FiniteSelection, ProbabilityMeasure;
    Measure SigmaAlgebra, MeasurableMap, Borel; Reals Axioms; Hierarchy
    Operations, Notations, BoundedLattice, HPropLattice, Subsets; HoTT
    Basics, Types, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations BoundedLattice HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import FiniteSelection ProbabilityMeasure Independence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Preimages of selections *)

Lemma preimage_sel_inter `{Funext} {X W : Type} (V : X -> W) (U : nat -> W -> HProp)
  (s : nat -> Bool) (N : nat)
  : preimage V (sel_inter U s N) = sel_inter (fun k => preimage V (U k)) s N.
Proof.
  induction N as [| N IH]; [reflexivity |].
  change (preimage V (sel_inter U s N) ⊓ preimage V (if s N then U N else ⊤)
          = sel_inter (fun k => preimage V (U k)) s N ⊓ (if s N then preimage V (U N) else ⊤)).
  rewrite IH. destruct (s N); reflexivity.
Qed.

(** * 2. Independence along equal laws *)

Theorem independent_of_law `{Univalence} `{ExcludedMiddle} {X W : Type} `{IsSigmaAlgebra W}
  (P : (X -> HProp) -> R) (V V' : X -> W)
  (hl : forall E, is_measurable E -> P (preimage V E) = P (preimage V' E))
  (g : nat -> W -> R) (mg : forall k, IsMeasurableMap (g k))
  (h : IndependentRVSeq P (fun k x => g k (V' x)))
  : IndependentRVSeq P (fun k x => g k (V x)).
Proof.
  intros A mA s N.
  pose proof (fun k => mg k (A k) (mA k)) as mU.
  refine (_ @ h A mA s N @ _).
  - exact (ap P (preimage_sel_inter V _ s N)^ @ hl _ (measurable_sel_inter _ mU s N)
           @ ap P (preimage_sel_inter V' _ s N)).
  - apply sel_prod_congr. intros k _ _. exact (hl _ (mU k))^.
Qed.

(** A random element has its own law. *)
Example independent_of_law_refl `{Univalence} `{ExcludedMiddle} {X W : Type}
  `{IsSigmaAlgebra W} (P : (X -> HProp) -> R) (V : X -> W) (g : nat -> W -> R)
  (mg : forall k, IsMeasurableMap (g k)) (h : IndependentRVSeq P (fun k x => g k (V x)))
  : IndependentRVSeq P (fun k x => g k (V x))
  := independent_of_law P V V (fun _ _ => idpath) g mg h.
