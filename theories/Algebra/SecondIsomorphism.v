(** The second isomorphism theorem. For a subgroup [H] and a normal
    subgroup [N] of a group, the products [h · n] with [h ∈ H] and
    [n ∈ N] form a subgroup [HN], since [h n h' n' = (h h') (h'⁻¹ n h') n']
    and [(h n)⁻¹ = h⁻¹ (h n⁻¹ h⁻¹)]. A normal subgroup restricts to a
    normal subgroup of any subgroup, so [N] is normal in [H] and in
    [HN], its restriction to [H] being [H ∩ N]. The inclusion
    [H -> HN] induces an equivalence of groups [H / (H ∩ N) ≃ HN / N]:
    it is surjective because [h n] and [h] differ by [n ∈ N], and it is
    injective because, the quotient being effective under Univalence,
    two classes equal in [HN / N] differ by an element of [N].

    Re-proved onto the Quince tower from Coq-HoTT
    Classes.theory.ua_second_isomorphism ([isomorphic_second_isomorphism]),
    which states the theorem for a subalgebra and a congruence of a
    universal algebra; here it is the group form, with subgroups as
    predicates and the subgroup of products, generated in
    Algebra.Groups.Subgroup ([subgroup_product]), described explicitly.
    Upstream's right side is the subalgebra of [A/Φ] of the classes
    meeting [P], in groups the image of [H] in [G / N]; here it is the
    quotient [HN / N] of the subgroup of products.

    Every declaration here is the case of [N] normal of
    [Algebra.NormaliserSecondIso], where [H] need only normalise [N];
    [products] is defined there, and the subgroup, the restriction and
    the theorem are its [issubgroup_products_normalising],
    [isnormal_restrict_normalising_l] and [second_iso_normalising] at
    [hHN := normal_normaliser N].

    Contents:
    1. Restricting a normal subgroup
    2. The subgroup of products
    3. The theorem

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.ua_second_isomorphism,
    Algebra.Groups.Subgroup; commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    1610 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup NormaliserSecondIso.

Section Second.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  (** * 1. Restricting a normal subgroup *)

  Global Instance isnormal_restrict (P : A -> Type) `{!IsSubgroup op e inv P}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}
    : IsNormalSubgroup (subgroup_mul P) (subgroup_one P) (subgroup_neg P)
        (fun u : subgroup_carrier P => N u.1)
    := isnormal_restrict_normalising_l P N (fun g _ => normal_normaliser N g).

  (** * 2. The subgroup of products *)

  Context (H : A -> Type) `{!IsSubgroup op e inv H} (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  Local Notation products := (NormaliserSecondIso.products (op := op) H N).
  Local Notation hN := (fun h (_ : H h) => normal_normaliser (op := op) (e := e) (inv := inv) N h).
  Local Notation hK := (fun x : A => (fun p : products x => p, fun p : products x => p)).

  Global Instance issubgroup_products : IsSubgroup op e inv products
    := issubgroup_products_normalising H N hN.

  Definition products_in (h : A) (ph : H h) : products h := products_in_l H N h ph.

  Example products_unit : products e := products_in e (subgroup_unit H).

  (** * 3. The theorem *)

  Local Notation SH := (subgroup_carrier H).
  Local Notation SHN := (subgroup_carrier products).
  Local Notation NH := (fun u : SH => N u.1).
  Local Notation NHN := (fun u : SHN => N u.1).
  Local Notation mulH := (subgroup_mul (op := op) (e := e) (inv := inv) H).
  Local Notation mulHN := (subgroup_mul (op := op) (e := e) (inv := inv) products).
  Local Notation QH := (quotient (op := mulH) (inv := subgroup_neg H) NH).
  Local Notation QHN := (quotient (op := mulHN) (inv := subgroup_neg products) NHN).
  Local Notation clsH := (qclass (op := mulH) (inv := subgroup_neg H) NH).
  Local Notation clsHN := (qclass (op := mulHN) (inv := subgroup_neg products) NHN).

  Definition second_incl (u : SH) : SHN := (u.1; products_in u.1 u.2).

  Example second_incl_pr1 (u : SH) : (second_incl u).1 = u.1 := idpath.

  Global Instance isgrouphom_second_incl : IsGroupHom mulH mulHN second_incl
    := isgrouphom_normalising_incl H N products hK.

  Global Instance isgrouphom_second_proj : IsGroupHom mulH (qmul NHN) (fun u => clsHN (second_incl u))
    := isgrouphom_compose _ _.

  Definition second_iso_map : QH -> QHN := second_iso_normalising_map H N hN products hK.

  Example second_iso_map_class (u : SH) : second_iso_map (clsH u) = clsHN (second_incl u) := idpath.

  Context `{Univalence}.

  Theorem second_isomorphism : IsEquiv second_iso_map.
  Proof. exact (second_iso_normalising H N hN products hK). Qed.

  Definition second_isomorphism_equiv : QH <~> QHN
    := Build_Equiv _ _ second_iso_map second_isomorphism.

End Second.
