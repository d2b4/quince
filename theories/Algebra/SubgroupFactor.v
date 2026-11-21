(** Factor groups of normal steps. For subgroups [s] and [t] of a
    finite group, as maps to [Bool], with [s] normal in [t]
    ([IsNormalIn]), [s] restricts to a normal subgroup of the group [t],
    and the factor [t / s] is the quotient group. Isomorphisms of
    bundled groups are equivalences preserving the operation, as
    [AbGroupIso] is for abelian groups. Two intervals [(s, t)] and
    [(s', t')] have isomorphic factors ([FactorIso]) when [s] is normal
    in [t] exactly when [s'] is normal in [t'], and then the factors
    are isomorphic; normality in a subgroup being a proposition, this
    is an equivalence relation ([FactorIsoBy], for any relation of
    normality and any factor groups).

    Original. The factor is Mathlib's [t ⧸ s.subgroupOf t], the
    quotients of [QuotientGroup.quotientInfEquivProdNormalizerQuotient]
    (GroupTheory.QuotientGroup.Basic); Mathlib's Order.JordanHolder has
    no instance for subgroups (a TODO there); nothing is copied.

    Contents:
    1. Isomorphisms of groups
    2. Isomorphic factors over any normality relation
    3. The factor group of a normal step
    4. Isomorphic factors

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup SylowSet
  SubgroupLattice SubgroupNormalising MaximalNormal.

Local Open Scope type_scope.

(** * 1. Isomorphisms of groups *)

(** An isomorphism: an equivalence of carriers preserving the operation. *)
Definition GroupIso (G H : Group) : Type
  := {f : G <~> H & IsGroupHom (group_op G) (group_op H) f}.

Definition group_iso_equiv {G H : Group} (f : GroupIso G H) : G <~> H := f.1.

Coercion group_iso_equiv : GroupIso >-> Equiv.

Global Instance isgrouphom_group_iso {G H : Group} (f : GroupIso G H)
  : IsGroupHom (group_op G) (group_op H) f
  := f.2.

Definition group_iso_id (G : Group) : GroupIso G G := (equiv_idmap G; isgrouphom_id _).

Example group_iso_id_apply (G : Group) (x : G) : group_iso_id G x = x := idpath.

Definition group_iso_inverse {G H : Group} (f : GroupIso G H) : GroupIso H G
  := (f^-1%equiv; isgrouphom_inverse f).

Definition group_iso_compose {G H K : Group} (g : GroupIso H K) (f : GroupIso G H)
  : GroupIso G K
  := (equiv_compose' (group_iso_equiv g) (group_iso_equiv f); isgrouphom_compose _ _).

(** * 2. Isomorphic factors over any normality relation *)

(** For a relation [N] of being normal in, and the factor group [F s t n]
    of each normal step: the intervals [a] and [b] are both normal steps
    or neither, and the factors are isomorphic. [FactorIso] (subgroups as
    maps to [Bool]) and [FactorAnyGroup.FactorIsoAny] (any subgroups) are
    its instances. *)
Definition FactorIsoBy {S : Type} (N : S -> S -> Type) (F : forall s t, N s t -> Group)
  (a b : S * S) : Type
  := (N (fst a) (snd a) <-> N (fst b) (snd b))
     * (forall ha hb, GroupIso (F (fst a) (snd a) ha) (F (fst b) (snd b) hb)).

Section FactorIsoBy.
  Context {S : Type} {N : S -> S -> Type} {F : forall s t, N s t -> Group}.

  Lemma factorisoby_refl `{forall s t, IsHProp (N s t)} (a : S * S) : FactorIsoBy N F a a.
  Proof.
    refine ((idmap, idmap), _). intros ha hb.
    destruct (path_ishprop ha hb). exact (group_iso_id _).
  Defined. (* data: the identity isomorphism *)

  Lemma factorisoby_symm (a b : S * S) (h : FactorIsoBy N F a b) : FactorIsoBy N F b a.
  Proof.
    destruct h as [[f g] i]. refine ((g, f), _). intros hb ha.
    exact (group_iso_inverse (i ha hb)).
  Defined. (* data: the inverse isomorphism *)

  Lemma factorisoby_trans (a b c : S * S) (h1 : FactorIsoBy N F a b) (h2 : FactorIsoBy N F b c)
    : FactorIsoBy N F a c.
  Proof.
    destruct h1 as [[f1 g1] i1], h2 as [[f2 g2] i2].
    refine ((f2 o f1, g1 o g2), _). intros ha hc.
    exact (group_iso_compose (i2 (f1 ha) hc) (i1 ha (f1 ha))).
  Defined. (* data: the composite isomorphism *)
End FactorIsoBy.

Example factorisoby_refl_fst {S : Type} (N : S -> S -> Type) `{forall s t, IsHProp (N s t)}
  (F : forall s t, N s t -> Group) (a : S * S)
  : fst (factorisoby_refl (F := F) a) = (idmap, idmap)
  := idpath.

Section Factor.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).

  (** * 3. The factor group of a normal step *)

  Global Instance ishprop_isnormalin (s t : SB) : IsHProp (IsNormalIn s t).
  Proof. unfold IsNormalIn, Normalises, bool_pred. exact _. Qed.

  (** [s] as a predicate on the group [t]. *)
  Definition factor_pred (s t : SB) (u : subgroup_carrier (bool_pred t.1)) : Type
    := bool_pred s.1 u.1.

  Definition isnormal_factor_pred (s t : SB) (h : IsNormalIn s t)
    : IsNormalSubgroup (subgroup_mul (op := op) (e := e) (inv := inv) (bool_pred t.1))
        (subgroup_one (bool_pred t.1)) (subgroup_neg (bool_pred t.1)) (factor_pred s t).
  Proof.
    snapply Build_IsNormalSubgroup.
    - snapply Build_IsSubgroup; unfold factor_pred, bool_pred; [exact _ | | |].
      + exact (subgroup_unit (bool_pred s.1)).
      + intros u v hu hv. exact (subgroup_op (bool_pred s.1) _ _ hu hv).
      + intros u hu. exact (subgroup_inv (bool_pred s.1) _ hu).
    - intros g n hn. exact (snd h g.1 g.2 n.1 hn).
  Defined. (* data: the normal subgroup the factor is formed by *)

  (** The factor group [t / s]. *)
  Definition sb_factor (s t : SB) (h : IsNormalIn s t) : Group
    := @quotient_group _ _ _ _ _ (factor_pred s t) (isnormal_factor_pred s t h).

  Definition factor_class (s t : SB) (h : IsNormalIn s t) (u : subgroup_carrier (bool_pred t.1))
    : sb_factor s t h
    := qclass (op := subgroup_mul (op := op) (e := e) (inv := inv) (bool_pred t.1))
         (inv := subgroup_neg (bool_pred t.1)) (factor_pred s t) u.

  Example factor_class_unit (s t : SB) (h : IsNormalIn s t)
    : factor_class s t h (subgroup_one (bool_pred t.1)) = group_unit (sb_factor s t h)
    := idpath.

  (** * 4. Isomorphic factors *)

  Definition FactorIso (a b : SB * SB) : Type := FactorIsoBy IsNormalIn sb_factor a b.

  Example factoriso_refl_fst (a : SB * SB) : fst (factorisoby_refl (F := sb_factor) a) = (idmap, idmap)
    := idpath.

End Factor.
