(** Modules of finite length. A left module over a ring has a finite
    length tower ([FiniteLength]) when it is trivial, or has a
    submodule [N] with a finite length tower and a simple quotient
    [M / N] ([SimpleModule]); it is of finite length
    ([IsFiniteLength]) when it merely has one. A tower passes along an
    isomorphism of modules ([finitelength_equiv]). Under Univalence a
    module is of finite length exactly when it merely has a composition
    series ([isfinitelength_iff_composition_series]): a tower of [N]
    gives a series of [N] from zero to [N], which [push_series] carries
    into [M] and the covering step [N ⋖ M] completes; a series from zero
    to [t] gives, step by step, a tower of each [t] as a module.

    Original; the definition is Mathlib's inductive [IsFiniteLength],
    and the statements are its [LinearEquiv.isFiniteLength] and
    [isFiniteLength_iff_exists_compositionSeries]
    (RingTheory/FiniteLength.lean, at commit [56a00585], lines 30, 39
    and 82; [finitelength_of_composition_series] is its
    [isFiniteLength_of_exists_compositionSeries], line 55). Mathlib's
    [IsFiniteLength] is a [Prop], so it is the
    truncation [IsFiniteLength] here, and Mathlib proves the forward
    direction through [isFiniteLength_iff_isNoetherian_isArtinian];
    the proof here builds the series from the tower directly. Nothing is
    copied.

    Contents:
    1. Finite length
    2. Isomorphic modules
    3. From a composition series
    4. To a composition series

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.Algebra Require Import Subgroup Module ModuleHom Submodule SubmoduleLattice
  QuotientModule CompositionSeries ModuleCompositionExists SimpleModule SubmoduleRestrict.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

#[local] Instance issubmodule_sm_pr1 {R : Type} `{IsRing R} {M : Type}
  `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (P : Submodules (R := R) (M := M))
  : IsSubmodule (R := R) P.1 := P.2.

(** * 1. Finite length *)

Section FiniteLength.
  Context {R : Type} `{IsRing R}.

  (** A trivial module, or a simple quotient over a submodule with a
      tower. *)
  Inductive FiniteLength
    : forall (M : Type) `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}, Type :=
  | finitelength_trivial (M : Type) `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    : (forall m : M, m = 0) -> FiniteLength M
  | finitelength_extension (M : Type) `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
      (N : Submodules (R := R) (M := M))
    : IsSimpleModule (R := R) (M := qm_carrier N.1) -> FiniteLength (submodule_carrier N.1)
      -> FiniteLength M.

  Definition IsFiniteLength (M : Type) `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    : Type
    := merely (FiniteLength M).

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** The zero submodule, as a module, is trivial. *)
  Example finitelength_zero_submodule
    : FiniteLength (submodule_carrier (fun m : M => m = 0)).
  Proof. apply finitelength_trivial. intro u. apply path_sigma_hprop. exact u.2. Qed.

  Example isfinitelength_at : IsFiniteLength M = merely (FiniteLength M) := idpath.

End FiniteLength.

Section Theorems.
  Context `{Univalence} {R : Type} `{IsRing R}.

  (** * 2. Isomorphic modules *)

  (** An isomorphism [g : M' -> M] sends the whole covering [N] to the
      whole covering the preimage of [N]. *)
  Lemma covers_whole_preimage {M M' : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
    (g : M' -> M) `{!IsModuleHom (R := R) g} `{!IsEquiv g} (N : Submodules (R := R) (M := M))
    (hc : SubmoduleCovers N submodules_whole)
    : SubmoduleCovers ((fun m' => N.1 (g m'); issubmodule_preimage (R := R) g N.1)
                       : Submodules (R := R) (M := M')) submodules_whole.
  Proof.
    destruct hc as [[_ hne] hmax].
    refine (submodules_whole_greatest _, _, _).
    - intro p. apply hne. apply path_submodules. intro m. split; [intros _; exact tt |].
      intros _. pose proof (transport (fun P : Submodules (R := R) (M := M') => P.1 (g^-1 m)) p^ tt)
        as w.
      exact (transport N.1 (eisretr g m) w).
    - intros z hz _.
      pose (z0 := (fun m => z.1 (g^-1 m); issubmodule_preimage (R := R) g^-1 z.1)
                  : Submodules (R := R) (M := M)).
      assert (hz0 : N ≤ z0).
      { intros m nm. apply (hz (g^-1 m)). exact (transport N.1 (eisretr g m)^ nm). }
      destruct (hmax z0 hz0 (submodules_whole_greatest _)) as [p | p].
      + left. apply path_submodules. intro m'. split.
        * intro zm. change (N.1 (g m')).
          refine (transport (fun P : Submodules (R := R) (M := M) => P.1 (g m')) p _).
          exact (transport z.1 (eissect g m')^ zm).
        * exact (hz m').
      + right. apply path_submodules. intro m'. split; [intros _; exact tt |]. intros _.
        pose proof (transport (fun P : Submodules (R := R) (M := M) => P.1 (g m')) p^ tt) as w.
        exact (transport z.1 (eissect g m') w).
  Qed.

  (** An isomorphism of modules restricts to submodules matched by it. *)
  Lemma finitelength_submodule_equiv {M M' : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
    (f : M -> M') `{!IsModuleHom (R := R) f} (P : M -> Type) `{!IsSubmodule (R := R) P}
    (P' : M' -> Type) `{!IsSubmodule (R := R) P'}
    (g : M' -> M) (fg : forall m', f (g m') = m') (gf : forall m, g (f m) = m)
    (hP : forall m, P m -> P' (f m)) (hP' : forall m', P' m' -> P (g m'))
    (IH : forall (X : Type) `{Plus X, Zero X, Neg X, Scalar R X} `{!IsLeftModule R X}
            (h : submodule_carrier P -> X), IsModuleHom (R := R) h -> IsEquiv h -> FiniteLength X)
    : FiniteLength (R := R) (submodule_carrier P').
  Proof.
    srapply (IH _ _ _ _ _ _ (fun u => (f u.1; hP u.1 u.2))).
    - constructor.
      + intros u v. apply path_sigma_hprop. exact (modulehom_plus f u.1 v.1).
      + intros r u. apply path_sigma_hprop. exact (modulehom_scalar f r u.1).
    - srapply isequiv_adjointify.
      + exact (fun v => (g v.1; hP' v.1 v.2)).
      + intro v. apply path_sigma_hprop. exact (fg v.1).
      + intro u. apply path_sigma_hprop. exact (gf u.1).
  Qed.

  (** A tower passes along an isomorphism, Mathlib's
      [LinearEquiv.isFiniteLength]. *)
  Theorem finitelength_equiv {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    (fl : FiniteLength (R := R) M)
    : forall (M' : Type) `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
        (f : M -> M'), IsModuleHom (R := R) f -> IsEquiv f -> FiniteLength (R := R) M'.
  Proof.
    induction fl as [M ? ? ? ? ? t | M ? ? ? ? ? N hs fl IH];
      intros M' ? ? ? ? ? f hf ef.
    - apply finitelength_trivial. intro m'.
      exact ((eisretr f m')^ @ ap f (t _) @ modulehom_zero (R := R) f).
    - pose (N' := (fun m' => N.1 (f^-1 m');
                   issubmodule_preimage (R := R) (IsModuleHom0 := ismodulehom_inverse f) f^-1 N.1)
                  : Submodules (R := R) (M := M')).
      apply (finitelength_extension M' N').
      + apply simple_quotient_of_covers.
        exact (covers_whole_preimage (IsModuleHom0 := ismodulehom_inverse f) f^-1 N
                 (covers_of_simple_quotient N hs)).
      + exact (finitelength_submodule_equiv f N.1 N'.1 f^-1 (eisretr f) (eissect f)
                 (fun m nm => transport N.1 (eissect f m)^ nm) (fun m' nm => nm) IH).
  Qed.

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Local Notation SM := (Submodules (R := R) (M := M)).

  (** * 3. From a composition series *)

  (** Each submodule reached from zero by covering steps has a tower. *)
  Theorem finitelength_of_series {t : SM} (s : ModuleSeries (R := R) (M := M) submodules_zero t)
    : FiniteLength (R := R) (submodule_carrier t.1).
  Proof.
    induction s as [| y t s IH c].
    - apply finitelength_trivial. intro u. apply path_sigma_hprop. exact u.2.
    - apply (finitelength_extension _ (submodule_restrict t y)).
      + apply simple_quotient_of_covers. exact (covers_restrict t y c).
      + srefine (finitelength_equiv IH _ (fun u => ((u.1; fst (fst c) u.1 u.2); u.2)) _ _).
        * constructor.
          -- intros u v. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity.
          -- intros r u. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity.
        * srapply isequiv_adjointify.
          -- exact (fun v => (v.1.1; v.2)).
          -- intro v. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity.
          -- intro u. apply path_sigma_hprop. reflexivity.
  Qed.

  Theorem finitelength_of_composition_series (s : ModuleCompositionSeries (R := R) (M := M))
    : FiniteLength (R := R) M.
  Proof.
    exact (finitelength_equiv (finitelength_of_series s) M pr1 _ _).
  Qed.

  (** * 4. To a composition series *)

  Theorem merely_composition_series_of_finitelength (fl : FiniteLength (R := R) M)
    : merely (ModuleCompositionSeries (R := R) (M := M)).
  Proof.
    induction fl as [M ? ? ? ? ? t | M ? ? ? ? ? N hs fl IH].
    - refine (tr (transport (fun P => ModuleSeries submodules_zero P) _ series_nil)).
      apply path_submodules. intro m. exact (fun _ => tt, fun _ => t m).
    - revert IH. apply Trunc_rec. intro s.
      exact (tr (series_snoc N submodules_whole (push_series N s)
                   (covers_of_simple_quotient N hs))).
  Qed.

  (** Finite length exactly when there is a composition series, Mathlib's
      [isFiniteLength_iff_exists_compositionSeries]. *)
  Theorem isfinitelength_iff_composition_series
    : IsFiniteLength (R := R) M <-> merely (ModuleCompositionSeries (R := R) (M := M)).
  Proof.
    split.
    - apply Trunc_rec. exact merely_composition_series_of_finitelength.
    - apply Trunc_functor. exact finitelength_of_composition_series.
  Qed.

End Theorems.
