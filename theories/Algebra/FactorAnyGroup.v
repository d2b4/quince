(** Composition factors of any group, and the second isomorphism on
    them. Under Univalence, for subgroups [s] normal in [t]
    ([MaximalNormalSubgroups]), [s] restricted to the group [t] is a
    normal subgroup of it, and its quotient is the factor [t / s]
    ([factor_any]). Quotients by two normal subgroups with the same
    elements are isomorphic ([quotient_iso_iff]), so the second
    isomorphism theorem in its normaliser form ([second_iso_normalising],
    [NormaliserSecondIso]) gives [(x ⊔ y) / x ≅ y / (x ⊓ y)] for [x]
    normal in [x ⊔ y] ([factor_second_iso]), and intervals related by
    [JHIso] have isomorphic factors ([jhiso_factoriso_any]).

    [SubgroupFactor] and [FactorSecondIso] are the case of a finite
    group, with subgroups as maps to [Bool]; this file is their form for
    any group, not a second definition of the same structure.

    Original; the factor is Mathlib's [t ⧸ s.subgroupOf t] and the
    isomorphism its [QuotientGroup.quotientInfEquivProdNormalizerQuotient]
    (GroupTheory/QuotientGroup/Basic.lean, at commit [56a00585]);
    nothing is copied.

    Contents:
    1. Quotients by normal subgroups with the same elements
    2. The factor of a normal step
    3. Isomorphic factors

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures Lattice
  LatticeOrder.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup Normaliser
  SecondIsomorphism SubgroupCompleteLattice NormaliserSecondIso SubgroupFactor JordanHolderLattice
  MaximalNormalSubgroups.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** * 1. Quotients by normal subgroups with the same elements *)

Section QuotientIff.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} (P Q : A -> Type) `{iP : !IsNormalSubgroup op e inv P}
    `{iQ : !IsNormalSubgroup op e inv Q}.

  Local Notation GP := (@quotient_group A op e inv _ P iP).
  Local Notation GQ := (@quotient_group A op e inv _ Q iQ).

  (** The class of [x] modulo [P] to its class modulo [Q], for [P] in [Q]. *)
  Definition quotient_incl (h : forall x, P x -> Q x) : GP -> GQ
    := quotient_rec (op := op) (e := e) (inv := inv) P (qclass Q)
         (fun x px => qclass_normal Q x (h x px)).

  Example quotient_incl_class (h : forall x, P x -> Q x) (x : A)
    : quotient_incl h (qclass P x) = qclass Q x
    := idpath.

  (** [G / P ≅ G / Q] when [P] and [Q] have the same elements. *)
  Definition quotient_iso_iff (h : forall x, P x <-> Q x) : GroupIso GP GQ.
  Proof.
    pose (f := quotient_incl (fun x => fst (h x))).
    pose (g := quotient_rec (op := op) (e := e) (inv := inv) Q (qclass P)
                 (fun x qx => qclass_normal P x (snd (h x) qx))).
    snrefine (Build_Equiv _ _ f (isequiv_adjointify f g _ _); _).
    - srapply Quotient_ind_hprop. intro x. reflexivity.
    - srapply Quotient_ind_hprop. intro x. reflexivity.
    - exact (isgrouphom_quotient_rec P _ _).
  Defined. (* data: the isomorphism *)

  Example quotient_iso_iff_class (h : forall x, P x <-> Q x) (x : A)
    : quotient_iso_iff h (qclass P x) = qclass Q x
    := idpath.

End QuotientIff.

Section FactorAnyGroup.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv}.

  Local Notation SG := (Subgroups (op := op) (e := e) (inv := inv)).
  Local Notation nrm s := (normaliser (op := op) (inv := inv) (pr1 s)).

  #[local] Instance issubgroup_pr1 (s : SG) : IsSubgroup op e inv s.1 := s.2.

  (** * 2. The factor of a normal step *)

  (** [s] as a predicate on the group [t]. *)
  Definition factor_pred_any (s t : SG) (u : subgroup_carrier t.1) : Type := s.1 u.1.

  Definition isnormal_factor_pred_any (s t : SG) (h : IsNormalInAny s t)
    : IsNormalSubgroup (subgroup_mul (op := op) (e := e) (inv := inv) t.1)
        (subgroup_one t.1) (subgroup_neg t.1) (factor_pred_any s t).
  Proof.
    snapply Build_IsNormalSubgroup.
    - exact (issubgroup_preimage pr1 s.1).
    - intros g n hn. exact (snd (snd h g.1 g.2 n.1) hn).
  Defined. (* data: the normal subgroup the factor is formed by *)

  (** The factor group [t / s]. *)
  Definition factor_any (s t : SG) (h : IsNormalInAny s t) : Group
    := @quotient_group _ _ _ _ _ (factor_pred_any s t) (isnormal_factor_pred_any s t h).

  Definition factor_class_any (s t : SG) (h : IsNormalInAny s t) (u : subgroup_carrier t.1)
    : factor_any s t h
    := qclass (op := subgroup_mul (op := op) (e := e) (inv := inv) t.1)
         (inv := subgroup_neg t.1) (factor_pred_any s t) u.

  Example factor_class_unit_any (s t : SG) (h : IsNormalInAny s t)
    : factor_class_any s t h (subgroup_one t.1) = group_unit (factor_any s t h)
    := idpath.

  (** * 3. Isomorphic factors *)

  Definition FactorIsoAny (a b : SG * SG) : Type
    := (IsNormalInAny (fst a) (snd a) <-> IsNormalInAny (fst b) (snd b))
       * (forall ha hb, GroupIso (factor_any (fst a) (snd a) ha) (factor_any (fst b) (snd b) hb)).

  Lemma factoriso_refl_any (a : SG * SG) : FactorIsoAny a a.
  Proof.
    refine ((idmap, idmap), _). intros ha hb.
    destruct (path_ishprop ha hb). exact (group_iso_id _).
  Defined. (* data: the identity isomorphism *)

  Lemma factoriso_symm_any (a b : SG * SG) (h : FactorIsoAny a b) : FactorIsoAny b a.
  Proof.
    destruct h as [[f g] i]. refine ((g, f), _). intros hb ha.
    exact (group_iso_inverse (i ha hb)).
  Defined. (* data: the inverse isomorphism *)

  Lemma factoriso_trans_any (a b c : SG * SG) (h1 : FactorIsoAny a b) (h2 : FactorIsoAny b c)
    : FactorIsoAny a c.
  Proof.
    destruct h1 as [[f1 g1] i1], h2 as [[f2 g2] i2].
    refine ((f2 o f1, g1 o g2), _). intros ha hc.
    exact (group_iso_compose (i2 (f1 ha) hc) (i1 ha (f1 ha))).
  Defined. (* data: the composite isomorphism *)

  Example factoriso_refl_fst_any (a : SG * SG) : fst (factoriso_refl_any a) = (idmap, idmap)
    := idpath.

  (** [x] normal in [x ⊔ y] gives [x ⊓ y] normal in [y]. *)
  Lemma normalin_meet_of_join_any (x y : SG) (hn : IsNormalInAny x (x ⊔ y)) : IsNormalInAny (x ⊓ y) y.
  Proof.
    split.
    - intros k hk. exact (snd hk).
    - intros g hg k. pose proof (snd hn g (join_le_r_any x y g hg) k) as c. split.
      + intros [h1 h2]. exact (fst c h1, fst (subgroup_normaliser _ g hg k) h2).
      + intros [h1 h2]. exact (snd c h1, snd (subgroup_normaliser _ g hg k) h2).
  Qed.

  (** The elements of [x ⊔ y] are the products of [y] and [x], when
      [x] is normal in [x ⊔ y]. *)
  Lemma join_products_normalin (x y : SG) (hn : IsNormalInAny x (x ⊔ y)) (a : A)
    : (x ⊔ y).1 a
      <-> products (op := op) y.1 x.1 a.
  Proof.
    refine (iff_compose _ (join_products y x (fun h hh => snd hn h (join_le_r_any x y h hh)) a)).
    split.
    - exact (join_le_any x y (y ⊔ x) (join_le_r_any y x) (join_le_l_any y x) a).
    - exact (join_le_any y x (x ⊔ y) (join_le_r_any x y) (join_le_l_any x y) a).
  Qed.

  (** The second isomorphism theorem on factors, [(x ⊔ y) / x ≅ y / (x ⊓ y)],
      from [second_iso_normalising]. *)
  Definition factor_second_iso (x y : SG) (hn : IsNormalInAny x (x ⊔ y))
    (hm : IsNormalInAny (x ⊓ y) y)
    : GroupIso (factor_any x (x ⊔ y) hn) (factor_any (x ⊓ y) y hm).
  Proof.
    pose (hHN := fun h (hh : y.1 h) => snd hn h (join_le_r_any x y h hh)).
    pose (hK := join_products_normalin x y hn).
    pose (iL := isnormal_restrict_normalising_l y.1 x.1 hHN).
    pose (iK := isnormal_restrict_normalising y.1 x.1 hHN (x ⊔ y).1 hK).
    pose (QL := @quotient_group _ _ _ _ _ _ iL).
    pose (QK := @quotient_group _ _ _ _ _ _ iK).
    pose (s := (Build_Equiv QL QK _ (second_iso_normalising y.1 x.1 hHN (x ⊔ y).1 hK);
                isgrouphom_second_iso_normalising_map y.1 x.1 hHN (x ⊔ y).1 hK) : GroupIso QL QK).
    refine (group_iso_compose
              (quotient_iso_iff _ _ (iP := iL) (iQ := isnormal_factor_pred_any (x ⊓ y) y hm) _)
              (group_iso_compose (group_iso_inverse s)
                 (quotient_iso_iff _ _ (iP := isnormal_factor_pred_any x (x ⊔ y) hn) (iQ := iK) _))).
    - intro u. exact (fun hu => (hu, u.2), fst).
    - intro u. exact (idmap, idmap).
  Defined. (* data: the isomorphism of factors *)

  Lemma factoriso_second_any (x y : SG) (m : IsMaximalNormalAny x (x ⊔ y))
    : FactorIsoAny (x, x ⊔ y) (x ⊓ y, y).
  Proof.
    pose (hn := fst (fst m)).
    refine ((fun _ => normalin_meet_of_join_any x y hn, fun _ => hn), _).
    intros ha hb. exact (factor_second_iso x y ha hb).
  Defined. (* data: the isomorphism of factors *)

  (** Intervals related by [JHIso] have isomorphic factors. *)
  Theorem jhiso_factoriso_any (a b : SG * SG) (h : JHIso IsMaximalNormalAny a b) : FactorIsoAny a b.
  Proof.
    exact (jhiso_rel FactorIsoAny factoriso_refl_any factoriso_symm_any factoriso_trans_any factoriso_second_any a b h).
  Defined. (* data: the isomorphism of factors *)

End FactorAnyGroup.
