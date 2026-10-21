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

    Contents:
    1. Restricting a normal subgroup
    2. The subgroup of products
    3. The theorem

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, NormalSubgroup, QuotientGroup;
    Hierarchy Operations, Notations, Monoid, AlgebraStructures; HoTT
    Basics, Types, Truncations, Universes, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup.

Section Second.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  (** * 1. Restricting a normal subgroup *)

  Global Instance isnormal_restrict (P : A -> Type) `{!IsSubgroup op e inv P}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}
    : IsNormalSubgroup (subgroup_mul P) (subgroup_one P) (subgroup_neg P)
        (fun u : subgroup_carrier P => N u.1).
  Proof.
    constructor.
    - exact (issubgroup_preimage pr1 N).
    - intros g n p. exact (normal_conj N g.1 n.1 p).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 2. The subgroup of products *)

  Context (H : A -> Type) `{!IsSubgroup op e inv H} (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  Definition products (x : A) : Type := merely {h : A & {n : A & H h * N n * (x = op h n)}}.

  Global Instance issubgroup_products : IsSubgroup op e inv products.
  Proof.
    srefine (Build_IsSubgroup A op e inv products _ _ _ _).
    - exact (tr (e; (e; (subgroup_unit H, subgroup_unit N, (monoid_unit_l e)^)))).
    - intros x y px py. unfold products in *. strip_truncations.
      destruct px as [h [n [[ph pn] px]]], py as [h' [n' [[ph' pn'] py]]].
      refine (tr (op h h'; (op (op (inv h') (op n (inv (inv h')))) n'; _))).
      refine (subgroup_op H _ _ ph ph', subgroup_op N _ _ (normal_conj N _ n pn) pn', _).
      rewrite px, py. group_paths op e inv.
    - intros x px. unfold products in *. strip_truncations. destruct px as [h [n [[ph pn] px]]].
      refine (tr (inv h; (op h (op (inv n) (inv h)); _))).
      refine (subgroup_inv H _ ph, normal_conj N h _ (subgroup_inv N _ pn), _).
      rewrite px. group_paths op e inv.
  Qed.

  Definition products_in (h : A) (ph : H h) : products h
    := tr (h; (e; (ph, subgroup_unit N, (monoid_unit_r h)^))).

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
    := Build_IsGroupHom _ _ _ _ second_incl
         (fun u v => path_sigma_hprop (second_incl (mulH u v))
                      (mulHN (second_incl u) (second_incl v)) idpath).

  Global Instance isgrouphom_second_proj : IsGroupHom mulH (qmul NHN) (fun u => clsHN (second_incl u))
    := isgrouphom_compose _ _.

  Definition second_iso_map : QH -> QHN
    := quotient_rec NH (fun u => clsHN (second_incl u))
         (fun u p => qclass_normal NHN (second_incl u) p).

  Example second_iso_map_class (u : SH) : second_iso_map (clsH u) = clsHN (second_incl u) := idpath.

  Context `{Univalence}.

  Theorem second_isomorphism : IsEquiv second_iso_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. srapply Quotient_ind_hprop. intros [x px].
      pose proof px as q. unfold products in q. strip_truncations.
      destruct q as [h [n [[ph pn] p]]].
      refine (tr (clsH (h; ph); qglue _)). change (N (op (inv h) x)).
      rewrite p. refine (transport N _ pn). group_paths op e inv.
    - apply isembedding_isinj_hset. hnf. srapply Quotient_ind2_hprop.
      intros u v p. apply qglue. exact (qclass_path_coset NHN _ _ p).
  Qed.

  Definition second_isomorphism_equiv : QH <~> QHN
    := Build_Equiv _ _ second_iso_map second_isomorphism.

End Second.
