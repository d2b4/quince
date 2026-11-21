(** The abelianisation of a group. The quotient of a group [A] by
    its derived subgroup, [A / [A, A]], is abelian; every homomorphism
    from [A] to an abelian group factors through the projection by a
    unique homomorphism; and a homomorphism of groups induces one of
    their abelianisations, functorially. The class of abelianisations,
    of which this is one, is Algebra/AbelianizationUnique.

    Re-proved from Coq-HoTT Algebra.AbGroups.Abelianization
    ([abel], [abel_unit], [grp_homo_abel_rec], [is0functor_abel],
    [is1functor_abel]) and Algebra.Groups.Commutator
    ([commutative_grp_derived_quotient], [abgroup_derived_quotient],
    [abgroup_derived_quotient_rec]) onto the Quince tower.
    Differences: upstream builds [abel] as a higher inductive type and
    shows the derived quotient is also an abelianisation; here the
    derived quotient is the abelianisation, so the two constructions
    are one; upstream's [abel_unit], the projection, is [abel_class],
    and [abel_unit] is the unit of [abel]; the functor laws hold
    pointwise; of [is1functor_abel], the identity and composition laws
    are stated ([abel_map_id], [abel_map_compose]), its action on
    homotopic homomorphisms is not.

    Contents:
    1. The derived quotient is abelian
    2. Its universal property
    3. Functoriality

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.Abelianization (`abel`,
    its recursor, functoriality), Algebra.Groups.Commutator (the derived
    quotient); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 923 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup
  SubgroupGenerated QuotientGroup Commutator CommutatorSubgroup.

(** * 1. The derived quotient is abelian *)

Section Abelianization.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation D := (derived_subgroup (op := op) (e := e) (inv := inv)).

  Definition abel : Type := quotient (op := op) (inv := inv) D.

  Definition abel_class : A -> abel := qclass (op := op) (inv := inv) D.

  Definition abel_op : abel -> abel -> abel := qmul (op := op) (inv := inv) D.
  Definition abel_unit : abel := qone (op := op) (e := e) (inv := inv) D.
  Definition abel_inv : abel -> abel := qinv (op := op) (inv := inv) D.

  Example abel_op_class (x y : A) : abel_op (abel_class x) (abel_class y) = abel_class (op x y)
    := idpath.

  Global Instance isabgroup_abel : IsAbGroup abel_op abel_unit abel_inv.
  Proof.
    constructor; [exact (isgroup_quotient D) |].
    srapply Quotient_ind2_hprop. intros x y. apply qglue. unfold qrel, coset.
    refine (transport D _ (derived_subgroup_in (inv y) (inv x))).
    unfold commutator. group_paths op e inv.
  Qed.

  Definition abel_group : AbGroup := Build_AbGroup abel abel_op abel_unit abel_inv _.

  Global Instance isgrouphom_abel_class : IsGroupHom op abel_op abel_class
    := isgrouphom_qclass D.

  Global Instance issurj_abel_class : IsSurjection abel_class := issurj_qclass D.

  (** * 2. Its universal property *)

  Context {C : Type} {opC : C -> C -> C} {eC : C} {invC : C -> C} `{!IsAbGroup opC eC invC}
    (f : A -> C) `{!IsGroupHom op opC f}.

  Lemma derived_vanish (x : A) : D x -> f x = eC.
  Proof.
    apply (commutator_subgroup_rec (kernel (eB := eC) f)). intros y z _ _.
    unfold kernel. refine (grouphom_commutator f y z @ _). exact (commutator_abgroup _ _).
  Qed.

  Definition abel_rec : abel -> C := quotient_rec D f derived_vanish.

  Example abel_rec_class (x : A) : abel_rec (abel_class x) = f x := idpath.

  Global Instance isgrouphom_abel_rec : IsGroupHom abel_op opC abel_rec
    := isgrouphom_quotient_rec D f derived_vanish.

  Lemma abel_rec_unique (g : abel -> C) (h : forall x, g (abel_class x) = f x)
    : forall q, g q = abel_rec q.
  Proof. exact (quotient_rec_unique D f derived_vanish g h). Qed.

End Abelianization.

(** * 3. Functoriality *)

Section Functor.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {A' : Type} {op' : A' -> A' -> A'} {e' : A'} {inv' : A' -> A'} `{!IsGroup op' e' inv'}.

  (** The homomorphism of abelianisations induced by [f]. *)
  Definition abel_map (f : A -> A') `{!IsGroupHom op op' f}
    : abel (op := op) (e := e) (inv := inv) -> abel (op := op') (e := e') (inv := inv')
    := abel_rec (abel_class o f).

  Example abel_map_class (f : A -> A') `{!IsGroupHom op op' f} (x : A)
    : abel_map f (abel_class x) = abel_class (f x) := idpath.

  Global Instance isgrouphom_abel_map (f : A -> A') `{!IsGroupHom op op' f}
    : IsGroupHom abel_op abel_op (abel_map f) := _.

End Functor.

Lemma abel_map_id {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
  : forall q, abel_map (op := op) (e := e) (inv := inv) (op' := op) (e' := e) (inv' := inv)
                idmap q = q.
Proof. srapply Quotient_ind_hprop. intro x. reflexivity. Qed.

Lemma abel_map_compose {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} {A' : Type} {op' : A' -> A' -> A'} {e' : A'} {inv' : A' -> A'}
  `{!IsGroup op' e' inv'} {A'' : Type} {op'' : A'' -> A'' -> A''} {e'' : A''}
  {inv'' : A'' -> A''} `{!IsGroup op'' e'' inv''}
  (f : A -> A') `{!IsGroupHom op op' f} (g : A' -> A'') `{!IsGroupHom op' op'' g}
  : forall q, abel_map (e := e) (inv := inv) (e' := e'') (inv' := inv'') (g o f) q
              = abel_map (e := e') (inv := inv') (e' := e'') (inv' := inv'') g
                  (abel_map (e := e) (inv := inv) (e' := e') (inv' := inv') f q).
Proof. srapply Quotient_ind_hprop. intro x. reflexivity. Qed.

(** The abelianisation of [Bool] under [xorb]: [true + true = false]. *)
Example abel_xorb
  : abel_op (IsGroup0 := @abgroup_group _ _ _ _ isabgroup_xorb)
      (abel_class true) (abel_class true) = abel_class false
  := idpath.
