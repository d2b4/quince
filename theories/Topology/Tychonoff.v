(** Tychonoff's theorem: a product of compact spaces is compact
    ([tychonoff]), in the product topology [open_pi] of PiTopology. The
    proof is by ultrafilters (UltrafilterCompact): the image of an
    ultrafilter [G] on the product under each evaluation is an
    ultrafilter on that factor, so it has a limit, merely; a choice of
    these limits is a point of the product, and [G] converges to it by
    [pi_lim_iff]. Choice enters in two named hypotheses: [HasTrChoice 0 I]
    picks the limits, and [HasUltrafilters] on the product gives
    compactness from the limits. When the factors are Hausdorff
    ([tychonoff_hausdorff]) the limits are unique, so the first is not
    needed.
    The factors are sets, so that the limits of a filter form a set, as
    [HasTrChoice 0 I] asks, and, for Hausdorff factors, a proposition.
    The section takes [Univalence] and [ExcludedMiddle], as
    UltrafilterCompact does.

    Original over PiTopology and UltrafilterCompact; nLab, "Tychonoff
    theorem" (last revised 2024-10-11), section "Proof via ultrafilter
    convergence", First version, and the Remark after it: choice picks
    the limits, which are unique when the factors are Hausdorff, and the
    ultrafilter theorem is the only other choice principle used.

    Contents:
    1. Limits in each factor
    2. Tychonoff's theorem
    3. Hausdorff factors
    4. Examples

    Layer: Topology.
    Dependencies: Space, Compact, Filter, FilterConstructions,
    FilterLimit, Ultrafilter, UltrafilterCompact, PiTopology; Hierarchy
    Projective, Operations, Notations, HPropLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Projective Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Compact Filter FilterConstructions FilterLimit
  Ultrafilter UltrafilterCompact PiTopology.

Local Open Scope hierarchy_scope.

Section Tychonoff.

  Context `{Univalence} `{ExcludedMiddle} {I : Type} (X : I -> Type) `{forall i, Open (X i)}
    `{forall i, IsTopology (X i)} `{forall i, IsHSet (X i)}.

  (** * 1. Limits in each factor *)

  (** The limits in the factor [X i] of the image of [G]. *)
  Definition factor_lim (G : ((forall i, X i) -> HProp) -> HProp) (i : I) : Type
    := {x : X i & is_filter_lim (filter_image (fun g => g i) G) x}.

  Lemma factor_lim_exists (c : forall i, IsCompact (⊤ : X i -> HProp))
    (G : ((forall i, X i) -> HProp) -> HProp) `{!IsUltrafilter G} (i : I)
    : merely (factor_lim G i).
  Proof.
    exact (compact_ultrafilter_lim (c i) (filter_image (fun g => g i) G)).
  Qed.

  (** A choice of limits, one in each factor, is a limit of [G]. *)
  Lemma pi_lim_of_factor_lim (G : ((forall i, X i) -> HProp) -> HProp) `{!IsFilter G}
    (h : forall i, factor_lim G i)
    : merely {f : forall i, X i & @is_filter_lim _ (open_pi X) G f}.
  Proof.
    exact (tr (fun i => (h i).1; snd (pi_lim_iff X G _) (fun i => (h i).2))).
  Qed.

  (** * 2. Tychonoff's theorem *)

  Theorem tychonoff `{HasTrChoice 0 I} `{!HasUltrafilters (forall i, X i)}
    (c : forall i, IsCompact (⊤ : X i -> HProp))
    : @IsCompact _ (open_pi X) ⊤.
  Proof.
    refine (@compact_of_ultrafilter_lim _ _ _ (open_pi X) _ _).
    intros G uG.
    refine (@Trunc_rec (-1) _ _ _ (pi_lim_of_factor_lim G) _).
    exact (hasochoice (factor_lim G) _ (factor_lim_exists c G)).
  Qed.

  (** * 3. Hausdorff factors *)

  Global Instance ishprop_factor_lim `{forall i, IsHausdorff (X i)}
    (G : ((forall i, X i) -> HProp) -> HProp) `{!IsFilter G} (i : I)
    : IsHProp (factor_lim G i).
  Proof.
    apply hprop_allpath. intros [x lx] [y ly]. apply path_sigma_hprop; cbn.
    destruct (LEM (x = y) _) as [p | n]; [exact p |].
    destruct (filter_lim_unique _ x y lx ly n).
  Qed.

  Theorem tychonoff_hausdorff `{forall i, IsHausdorff (X i)}
    `{!HasUltrafilters (forall i, X i)} (c : forall i, IsCompact (⊤ : X i -> HProp))
    : @IsCompact _ (open_pi X) ⊤.
  Proof.
    refine (@compact_of_ultrafilter_lim _ _ _ (open_pi X) _ _).
    intros G uG. refine (pi_lim_of_factor_lim G (fun i => _)).
    exact (Trunc_rec idmap (factor_lim_exists c G i)).
  Qed.

End Tychonoff.


(** * 4. Examples *)

(** The image of the point filter at [f] has the limit [f i]. *)
Example factor_lim_point {I : Type} (X : I -> Type) `{forall i, Open (X i)}
  (f : forall i, X i) (i : I)
  : factor_lim X (filter_point f) i
  := (f i; is_filter_lim_point (f i)).

