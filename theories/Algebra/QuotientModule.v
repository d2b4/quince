(** Quotient modules. A submodule [P] of a left module is a normal
    subgroup of the additive group, which is abelian, so its cosets
    form the additive group of the quotient. Scalars descend: if
    [-m + m'] lies in [P] so does [-(r m) + r m' = r (-m + m')]. The
    module laws hold on classes, so the quotient is a module; the
    projection is a homomorphism, and under Univalence its kernel is
    [P]. A homomorphism vanishing on [P] factors through the quotient
    by a unique homomorphism. For a homomorphism [f], the map induced
    on the quotient by its kernel is injective under Funext, and an
    equivalence with a homomorphism for inverse when [f] is
    surjective: the first isomorphism theorem.

    Re-proved from Coq-HoTT Algebra.Rings.Module
    ([isleftmodule_quotientabgroup], [QuotientLeftModule],
    [lm_first_iso]; the module names no author) onto the Quince tower,
    over the quotient group of [QuotientGroup] with operation-class
    instances on its carrier; the universal property added.
    [lm_first_iso], an isomorphism onto the image, is here the injective
    induced map and the surjective case.

    Contents:
    1. The quotient module
    2. The projection and the universal property
    3. The first isomorphism theorem

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Module; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 718 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup QuotientGroup
  Module ModuleHom Submodule.

Local Open Scope hierarchy_scope.

Global Instance isnormal_submodule {R M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
  `{!IsAbGroup (A := M) plus zero neg} (P : M -> Type) `{!IsSubmodule (R := R) P}
  : IsNormalSubgroup (A := M) plus zero neg P := isnormal_abelian P.

Section QuotientModule.

  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} (P : M -> Type) `{!IsSubmodule (R := R) P}.

  (** * 1. The quotient module *)

  Definition qm_carrier : Type := quotient (op := plus) (inv := neg) P.

  Definition qm_class (m : M) : qm_carrier := qclass (op := plus) (inv := neg) P m.

  Global Instance plus_qm : Plus qm_carrier := qmul (op := plus) (e := zero) (inv := neg) P.
  Global Instance zero_qm : Zero qm_carrier := qone (op := plus) (e := zero) (inv := neg) P.
  Global Instance neg_qm : Neg qm_carrier := qinv (op := plus) (e := zero) (inv := neg) P.

  Global Instance scalar_qm : Scalar R qm_carrier.
  Proof.
    intro r. srapply (Quotient_rec (qrel (op := plus) (inv := neg) P) qm_carrier
                        (fun m => qm_class (scalar r m))).
    intros m m' p. apply qglue. unfold qrel, coset in *.
    refine (transport P _ (submodule_scalar P r _ p)).
    exact (scalar_plus_r r _ _ @ ap (fun w => w + _) (scalar_neg_r r m)).
  Defined. (* data: an instance whose fields are computed with *)

  Example qm_scalar_class (r : R) (m : M) : scalar r (qm_class m) = qm_class (scalar r m) := idpath.

  Global Instance isleftmodule_qm : IsLeftModule R qm_carrier.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _ _ _) _ _ _ _).
    - exact (isgroup_quotient P).
    - srapply Quotient_ind2_hprop. intros m n. exact (ap qm_class (abgroup_comm m n)).
    - intros r s. srapply Quotient_ind_hprop. intro m. exact (ap qm_class (scalar_plus_l r s m)).
    - intro r. srapply Quotient_ind2_hprop. intros m n. exact (ap qm_class (scalar_plus_r r m n)).
    - intros r s. srapply Quotient_ind_hprop. intro m. exact (ap qm_class (scalar_mult r s m)).
    - srapply Quotient_ind_hprop. intro m. exact (ap qm_class (scalar_one m)).
  Qed.

  (** * 2. The projection and the universal property *)

  Global Instance ismodulehom_qm_class : IsModuleHom (R := R) qm_class
    := Build_IsModuleHom _ _ _ _ _ _ _ qm_class (fun _ _ => idpath) (fun _ _ => idpath).

  Lemma qm_class_sub (m : M) : P m -> qm_class m = 0.
  Proof. exact (qclass_normal P m). Qed.

  Theorem kernel_qm_class `{Univalence} (m : M) : qm_class m = 0 <-> P m.
  Proof. exact (kernel_qclass P m). Qed.

  Context {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    (f : M -> N) `{!IsModuleHom (R := R) f} (vanish : forall m, P m -> f m = 0).

  Definition qm_rec : qm_carrier -> N
    := quotient_rec (op := plus) (e := zero) (inv := neg) (eB := zero) (invB := neg) P f vanish.

  Example qm_rec_class (m : M) : qm_rec (qm_class m) = f m := idpath.

  Global Instance ismodulehom_qm_rec : IsModuleHom (R := R) qm_rec.
  Proof.
    constructor.
    - srapply Quotient_ind2_hprop. exact (modulehom_plus f).
    - intro r. srapply Quotient_ind_hprop. exact (modulehom_scalar f r).
  Qed.

  Theorem qm_rec_unique (g : qm_carrier -> N) (h : forall m, g (qm_class m) = f m)
    : forall q, g q = qm_rec q.
  Proof. srapply Quotient_ind_hprop. exact h. Qed.

End QuotientModule.

(** * 3. The first isomorphism theorem *)

Section FirstIsomorphism.

  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    (f : M -> N) `{!IsModuleHom (R := R) f}.

  Local Notation K := (kernel (eB := 0) f).

  Definition module_first_iso_map : qm_carrier K -> N := qm_rec K f (fun _ p => p).

  Example module_first_iso_map_class (m : M) : module_first_iso_map (qm_class K m) = f m := idpath.

  Global Instance isinjective_module_first_iso_map `{Funext} : IsInjective module_first_iso_map.
  Proof.
    intros q q'. revert q q'. srapply Quotient_ind2_hprop. intros x y p. apply qglue.
    change (f x = f y) in p. change (f (- x + y) = 0).
    rewrite (modulehom_plus f), (modulehom_neg f), p.
    exact (group_inv_l _).
  Qed.

  Theorem module_first_isomorphism `{Funext} (surj : IsSurjection f)
    : IsEquiv module_first_iso_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intro n. pose proof (@center _ (surj n)) as c.
      strip_truncations. destruct c as [m p]. exact (tr (qm_class K m; p)).
    - apply isembedding_isinj_hset. exact _.
  Qed.

  Definition module_first_iso_equiv `{Funext} (surj : IsSurjection f) : qm_carrier K <~> N
    := Build_Equiv _ _ module_first_iso_map (module_first_isomorphism surj).

  Definition ismodulehom_module_first_iso_inv `{Funext} (surj : IsSurjection f)
    : IsModuleHom (R := R) (module_first_iso_equiv surj)^-1
    := ismodulehom_inverse (IsEquiv0 := module_first_isomorphism surj) module_first_iso_map.

End FirstIsomorphism.
