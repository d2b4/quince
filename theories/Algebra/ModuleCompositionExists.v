(** A Noetherian and Artinian module has a composition series. In the
    lattice of submodules of a left module ([SubmoduleLattice]), under
    Univalence, [P < Q] is inclusion with [P <> Q]; the module is
    Noetherian when [>] is well-founded, there being no strictly
    ascending infinite chain, and Artinian when [<] is. [t] covers [y]
    when [y < t] and nothing lies strictly between them, and a
    composition series of the module is a series ([CompositionSeries])
    of covering steps from the zero submodule to the whole module.
    Under [ExcludedMiddle], a Noetherian and Artinian module merely has
    one ([merely_composition_series]): by well-founded induction along
    [<], a submodule [t] other than zero has, by the Noetherian
    condition, a maximal submodule [y] strictly below it
    ([WellFoundedMinimal]), which [t] covers, and a series up to [y]
    extends by the step [y ⋖ t].

    Original; the statement is Mathlib's
    [exists_compositionSeries_of_isNoetherian_isArtinian]
    (RingTheory/FiniteLength.lean, at commit [56a00585]), whose series
    are of [CovBy] steps. Mathlib's [IsNoetherian] asks every submodule
    to be finitely generated, equivalent by its [isNoetherian_iff]
    (RingTheory/Noetherian/Defs.lean) to the well-foundedness of [>]
    used here; its [IsArtinian] (RingTheory/Artinian/Defs.lean) is the
    well-foundedness of [<]. Mathlib proves the existence through
    [exists_covBy_seq_of_wellFoundedLT_wellFoundedGT]; the induction
    here is a different proof; nothing is copied.

    Contents:
    1. Chain conditions
    2. Covering and composition series
    3. Existence

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.OrderTheory Require Import WellFounded WellFoundedMinimal.
From Quince.Algebra Require Import Subgroup Module Submodule SubmoduleLattice CompositionSeries.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

Section ModuleCompositionExists.
  Context `{Univalence} {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  Local Notation SM := (Submodules (R := R) (M := M)).

  #[local] Instance issubmodule_pr1 (P : SM) : IsSubmodule (R := R) P.1 := P.2.

  (** * 1. Chain conditions *)

  (** Strict inclusion. *)
  Definition lt_submodules (P Q : SM) : Type := (P ≤ Q) * (P <> Q).

  Example lt_submodules_irrefl (P : SM) : ~ lt_submodules P P := fun h => snd h idpath.

  Global Instance ishprop_lt_submodules (P Q : SM) : IsHProp (lt_submodules P Q).
  Proof. unfold lt_submodules, le, le_submodules. exact _. Qed.

  (** Noetherian: no strictly ascending infinite chain of submodules. *)
  Definition IsNoetherianModule : Type := IsWellFounded (fun P Q : SM => lt_submodules Q P).

  Example isnoetherianmodule_at
    : IsNoetherianModule = forall P : SM, Accessible (fun P Q : SM => lt_submodules Q P) P
    := idpath.

  (** Artinian: no strictly descending infinite chain of submodules. *)
  Definition IsArtinianModule : Type := IsWellFounded lt_submodules.

  Example isartinianmodule_at
    : IsArtinianModule = forall P : SM, Accessible lt_submodules P
    := idpath.

  (** * 2. Covering and composition series *)

  (** [t] covers [y]: [y < t], and only [y] and [t] lie between them. *)
  Definition SubmoduleCovers (y t : SM) : Type
    := (y ≤ t) * (y <> t) * (forall z, y ≤ z -> z ≤ t -> (z = y) + (z = t)).

  Example submodulecovers_at (y t : SM)
    : SubmoduleCovers y t
      = ((y ≤ t) * (y <> t) * (forall z, y ≤ z -> z ≤ t -> (z = y) + (z = t)))
    := idpath.

  (** A series of covering steps from [b] to [t]. *)
  Definition ModuleSeries (b t : SM) : Type := Series SubmoduleCovers b t.

  Example moduleseries_nil (b : SM) : ModuleSeries b b := series_nil.

  (** A composition series: from the zero submodule to the whole module. *)
  Definition ModuleCompositionSeries : Type := ModuleSeries submodules_zero submodules_whole.

  Example modulecompositionseries_at
    : ModuleCompositionSeries = Series SubmoduleCovers submodules_zero submodules_whole
    := idpath.

  (** * 3. Existence *)

  Context `{ExcludedMiddle}.

  (** [t] covers a maximal submodule strictly below it. *)
  Lemma covers_of_maximal (y t : SM) (hy : lt_submodules y t)
    (hmax : forall z, lt_submodules y z -> ~ lt_submodules z t)
    : SubmoduleCovers y t.
  Proof.
    refine (fst hy, snd hy, _). intros z hyz hzt.
    destruct (LEM (z = y) _) as [p | n].
    - left. exact p.
    - right. destruct (LEM (z = t) _) as [q | m]; [exact q |].
      elim (hmax z (hyz, fun p => n p^) (hzt, m)).
  Qed.

  (** In a Noetherian and Artinian module every submodule merely has a
      series of covering steps from zero. *)
  Theorem merely_series_from_zero (hN : IsNoetherianModule) (hA : IsArtinianModule) (t : SM)
    : merely (ModuleSeries submodules_zero t).
  Proof.
    induction (hA t) as [t _ IH].
    destruct (LEM (submodules_zero = t) _) as [p | n].
    - destruct p. exact (tr series_nil).
    - pose (P := fun y : SM => Build_HProp (lt_submodules y t)).
      change (IsWellFounded (fun P Q : SM => lt_submodules Q P)) in hN.
      pose proof (wellfounded_merely_minimal (fun P Q : SM => lt_submodules Q P) P
                    (tr (submodules_zero; (submodules_zero_least t, n)))) as q.
      revert q. apply Trunc_rec. intros [y [hy hmax]].
      pose proof (IH y hy) as s. revert s. apply Trunc_rec. intro s.
      exact (tr (series_snoc y t s (covers_of_maximal y t hy hmax))).
  Qed.

  (** A Noetherian and Artinian module merely has a composition series,
      Mathlib's [exists_compositionSeries_of_isNoetherian_isArtinian]. *)
  Theorem merely_composition_series (hN : IsNoetherianModule) (hA : IsArtinianModule)
    : merely ModuleCompositionSeries.
  Proof. exact (merely_series_from_zero hN hA submodules_whole). Qed.

End ModuleCompositionExists.
