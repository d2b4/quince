(** The third isomorphism theorem. For normal subgroups [N ⊆ M] of a
    group [G], the image [M / N] of [M] in [G / N] is a normal subgroup,
    since conjugating the class of [m] by the class of [g] gives the
    class of [g m g⁻¹]. The projection [G / N -> G / M], defined because
    [N ⊆ M], vanishes on [M / N] and so induces a homomorphism
    [(G / N) / (M / N) -> G / M]. It is surjective, every class of
    [G / M] being the image of the class of a representative, and,
    the quotient by [M] being effective under Univalence, injective:
    two elements with the same class in [G / M] differ by an element of
    [M], whose class lies in [M / N].

    Re-proved from the statement of Coq-HoTT
    Classes.theory.ua_third_isomorphism ([isomorphic_third_isomorphism])
    for groups onto the Quince tower: [M / N] as the image predicate of
    a homomorphism into the quotient group.

    Contents:
    1. The image of [M] in [G / N]
    2. The induced map
    3. The theorem

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, KernelImage, NormalSubgroup,
    QuotientGroup; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types, Truncations, Universes,
    Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup QuotientGroup.

Section Third.

  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}
    (M : A -> Type) `{!IsNormalSubgroup op e inv M} (incl : forall x, N x -> M x).

  Local Notation QN := (quotient (op := op) (inv := inv) N).
  Local Notation clsN := (qclass (op := op) (inv := inv) N).
  Local Notation mulN := (qmul (op := op) (e := e) (inv := inv) N).
  Local Notation oneN := (qone (op := op) (e := e) (inv := inv) N).
  Local Notation invN := (qinv (op := op) (e := e) (inv := inv) N).
  Local Notation QM := (quotient (op := op) (inv := inv) M).
  Local Notation clsM := (qclass (op := op) (inv := inv) M).

  (** * 1. The image of [M] in [G / N] *)

  Definition proj_sub (u : subgroup_carrier M) : QN := clsN u.1.

  Global Instance isgrouphom_proj_sub
    : IsGroupHom (subgroup_mul (op := op) (e := e) (inv := inv) M) mulN proj_sub
    := Build_IsGroupHom _ _ _ _ proj_sub (fun _ _ => idpath).

  Definition quotient_sub : QN -> Type := image proj_sub.

  Example quotient_sub_class (m : A) (pm : M m) : quotient_sub (clsN m)
    := image_in proj_sub (m; pm).

  Global Instance isnormal_quotient_sub : IsNormalSubgroup mulN oneN invN quotient_sub.
  Proof.
    constructor.
    - exact (issubgroup_image proj_sub).
    - srapply Quotient_ind_hprop. intros x q p. unfold quotient_sub, image in p.
      strip_truncations. destruct p as [u p]. destruct p.
      exact (tr ((op x (op u.1 (inv x)); normal_conj M x u.1 u.2); idpath)).
  Defined.

  (** * 2. The induced map *)

  Definition proj_quotients : QN -> QM := quotient_rec N clsM (fun x p => qclass_normal M x (incl x p)).

  Example proj_quotients_class (x : A) : proj_quotients (clsN x) = clsM x := idpath.

  Lemma proj_quotients_vanish (q : QN)
    : quotient_sub q -> proj_quotients q = qone (op := op) (e := e) (inv := inv) M.
  Proof.
    intro p. unfold quotient_sub, image in p. strip_truncations. destruct p as [u p]. destruct p.
    exact (qclass_normal M u.1 u.2).
  Qed.

  Local Notation QQ := (quotient (op := mulN) (inv := invN) quotient_sub).
  Local Notation clsQ := (qclass (op := mulN) (inv := invN) quotient_sub).

  Definition third_iso_map : QQ -> QM := quotient_rec quotient_sub proj_quotients proj_quotients_vanish.

  Example third_iso_map_class (x : A) : third_iso_map (clsQ (clsN x)) = clsM x := idpath.

  (** * 3. The theorem *)

  Theorem third_isomorphism : IsEquiv third_iso_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. srapply Quotient_ind_hprop. intro x.
      exact (tr (clsQ (clsN x); idpath)).
    - apply isembedding_isinj_hset. hnf.
      srapply Quotient_ind2_hprop. srapply Quotient_ind2_hprop.
      intros x y p. apply qglue.
      exact (tr ((op (inv x) y; qclass_path_coset M x y p); idpath)).
  Defined.

  Definition third_isomorphism_equiv : QQ <~> QM := Build_Equiv _ _ third_iso_map third_isomorphism.

End Third.
