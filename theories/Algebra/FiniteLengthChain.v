(** A module is of finite length exactly when it is Noetherian and
    Artinian. Under Univalence and [ExcludedMiddle], a finite length
    tower ([FiniteLengthModule]) makes a module Noetherian and Artinian
    ([chain_conditions_of_finitelength]): a trivial module has one
    submodule, and a simple quotient over a submodule with both chain
    conditions keeps them ([ChainConditionExtension]). Conversely a
    Noetherian and Artinian module merely has a composition series
    ([ModuleCompositionExists]), so is of finite length
    ([isfinitelength_iff_noetherian_artinian]); hence a module merely
    has a composition series exactly when it is Noetherian and Artinian
    ([composition_series_iff_noetherian_artinian]).

    Original; the statement is Mathlib's
    [isFiniteLength_iff_isNoetherian_isArtinian]
    (RingTheory/FiniteLength.lean, line 73, at commit [56a00585]), whose
    forward direction goes through [isNoetherian_iff_submodule_quotient]
    and [isArtinian_iff_submodule_quotient]; here it goes through the
    simple-quotient case only. Nothing is copied.

    Contents:
    1. Finite length gives the chain conditions
    2. The equivalences

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.OrderTheory Require Import WellFounded.
From Quince.Algebra Require Import Subgroup Module Submodule SubmoduleLattice
  ModuleCompositionExists SimpleModule FiniteLengthModule ChainConditionExtension.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

#[local] Instance issubmodule_sm_pr1 {R : Type} `{IsRing R} {M : Type}
  `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (P : Submodules (R := R) (M := M))
  : IsSubmodule (R := R) P.1 := P.2.

Section FiniteLengthChain.
  Context `{Univalence} `{ExcludedMiddle} {R : Type} `{IsRing R}.

  (** * 1. Finite length gives the chain conditions *)

  (** In a trivial module every two submodules are equal. *)
  Lemma submodules_trivial {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    (t : forall m : M, m = 0) (P Q : Submodules (R := R) (M := M)) : P = Q.
  Proof.
    apply path_submodules. intro m. destruct (t m)^. split.
    - intros _. exact (subgroup_unit Q.1).
    - intros _. exact (subgroup_unit P.1).
  Qed.

  Theorem chain_conditions_of_finitelength {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} (fl : FiniteLength (R := R) M)
    : IsNoetherianModule (R := R) (M := M) * IsArtinianModule (R := R) (M := M).
  Proof.
    induction fl as [M ? ? ? ? ? t | M ? ? ? ? ? N hs fl IH].
    - split; intro P; apply acc; intros Q [_ ne]; elim ne; apply (submodules_trivial t).
    - pose proof (covers_of_simple_quotient N hs) as hc.
      exact (isnoetherian_of_covers N hc (fst IH), isartinian_of_covers N hc (snd IH)).
  Qed.

  (** * 2. The equivalences *)

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Local Instance ishprop_chain_conditions
    : IsHProp (IsNoetherianModule (R := R) (M := M) * IsArtinianModule (R := R) (M := M)).
  Proof. unfold IsNoetherianModule, IsArtinianModule. exact _. Qed.

  (** Mathlib's [isFiniteLength_iff_isNoetherian_isArtinian]. *)
  Theorem isfinitelength_iff_noetherian_artinian
    : IsFiniteLength (R := R) M
      <-> IsNoetherianModule (R := R) (M := M) * IsArtinianModule (R := R) (M := M).
  Proof.
    split.
    - apply Trunc_rec. exact chain_conditions_of_finitelength.
    - intros [hN hA]. apply (snd isfinitelength_iff_composition_series).
      exact (merely_composition_series hN hA).
  Qed.

  Theorem composition_series_iff_noetherian_artinian
    : merely (ModuleCompositionSeries (R := R) (M := M))
      <-> IsNoetherianModule (R := R) (M := M) * IsArtinianModule (R := R) (M := M).
  Proof.
    split.
    - intro s. exact (fst isfinitelength_iff_noetherian_artinian
                        (snd isfinitelength_iff_composition_series s)).
    - intro h. exact (fst isfinitelength_iff_composition_series
                        (snd isfinitelength_iff_noetherian_artinian h)).
  Qed.

End FiniteLengthChain.
