(** The localisation of a commutative ring at a multiplicative subset.
    The classes of fractions under the operations of [Localization]
    form a commutative ring: each law holds on representatives up to
    the identification with witness one, the cross-multiplied sides
    being equal as polynomials, which [cring_paths] checks. The
    fractions with denominator one give a ring homomorphism from the
    ring, under which every element of the subset becomes invertible,
    with inverse [1 / s]; every element of the localisation is
    [a · (1 / s)].

    Re-proved from Coq-HoTT Algebra.Rings.Localization
    ([rng_localization], [loc_in], [isinvertible_rng_localization],
    [fraction_decompose]; the module names no author) onto the Quince
    tower, the ring laws by [cring_paths] and invertibility stated by
    an explicit inverse. [loc_ind_hprop] is upstream's
    [rng_localization_ind] with one hypothesis, the property at every
    [a · (1 / s)], in place of closure under [loc_in], inverses and
    products.

    Contents:
    1. The ring of fractions
    2. The homomorphism from the ring
    3. Inverting the subset

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Localization (with
    `rng_localization_ind`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    548 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring
  AlgebraStructures CRingNormal CRingTactic.
From Quince.Algebra Require Import RingHom Localization.

Local Open Scope hierarchy_scope.

Section LocalizationRing.

  Context {A : Type} `{IsCommutativeRing A} (S : A -> Type) `{!IsMultiplicative S}.

  Local Notation L := (loc_carrier S).

  (** * 1. The ring of fractions *)

  Local Ltac loc_law :=
    first [ srapply Quotient_ind3_hprop; intros [a s ss] [b t st] [c u su]
          | srapply Quotient_ind2_hprop; intros [a s ss] [b t st]
          | srapply Quotient_ind_hprop; intros [a s ss] ];
    refine (loc_path S _ _ _); cbn; cring_paths.

  Global Instance iscommutativering_loc : IsCommutativeRing L.
  Proof.
    snrefine (Build_IsCommutativeRing _ _ _ _ _ _
      (Build_IsRing _ _ _ _ _ _
        (Build_IsAbGroup _ _ _ _
           (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _)
        (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _).
    1, 8: exact _.
    all: loc_law.
  Qed.

  Definition localization : Ring := Build_Ring L _ _ _ _ _ cring_ring.

  Example localization_zero : @zero localization _ = loc_class S (frac_in S 0) := idpath.

  (** * 2. The homomorphism from the ring *)

  Definition loc_in (a : A) : L := loc_class S (frac_in S a).

  Example loc_in_one : loc_in 1 = 1 := idpath.

  Global Instance isringhom_loc_in : IsRingHom loc_in.
  Proof.
    constructor.
    - intros a b. refine (loc_path S _ _ _). cbn. cring_paths.
    - intros a b. refine (loc_path S _ _ _). cbn. cring_paths.
    - reflexivity.
  Qed.

  (** * 3. Inverting the subset *)

  Definition loc_recip (s : A) (ss : S s) : L := loc_class S (Build_Fraction S 1 s ss).

  Example loc_recip_one : loc_recip 1 (multiplicative_one S) = 1 := idpath.

  Theorem loc_in_recip (s : A) (ss : S s) : loc_in s * loc_recip s ss = 1.
  Proof. refine (loc_path S _ _ _). cbn. cring_paths. Qed.

  Theorem loc_decompose (f : Fraction S)
    : loc_class S f = loc_in (frac_num f) * loc_recip (frac_den f) (frac_den_in f).
  Proof. destruct f as [a s ss]. refine (loc_path S _ _ _). cbn. cring_paths. Qed.

  Theorem loc_ind_hprop (P : L -> Type) `{forall q, IsHProp (P q)}
    (h : forall (a s : A) (ss : S s), P (loc_in a * loc_recip s ss)) (q : L) : P q.
  Proof.
    revert q. srapply Quotient_ind_hprop. intro f.
    exact (transport P (loc_decompose f)^ (h _ _ _)).
  Qed.

End LocalizationRing.
