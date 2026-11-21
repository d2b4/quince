(** The abelian group of homomorphisms. For a group [A] and an abelian
    group [B], the homomorphisms [A -> B] are closed under the pointwise
    operation [(f + g) x = f x + g x], since [B] is commutative, under
    the constant unit and under pointwise inverses; under Funext they
    form an abelian group; the pointwise sum of two homomorphisms is
    one, and so is negation in an abelian group. Precomposing with a homomorphism of groups
    and postcomposing with a homomorphism of abelian groups are
    homomorphisms between these groups.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbHom ([sgop_hom],
    [inverse_hom], [grp_hom], [ab_hom], and the action of [ab_hom] on
    maps in each variable, [is0functor_ab_hom01] and
    [is0functor_ab_hom10]) onto the Quince tower: homomorphisms as maps
    with an [IsGroupHom] instance over explicit operations, and
    pointwise operations defined directly rather than through
    biproducts. The functor laws ([is1functor_ab_hom01],
    [is1functor_ab_hom10]) and the bifunctor instances are not stated.

    Contents:
    1. Pointwise operations on homomorphisms
    2. The abelian group of homomorphisms
    3. Pre- and postcomposition

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.AbHom (the action of
    `ab_hom` on maps in each variable; its functor laws and bifunctor
    instances not stated); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    143 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom.

Section Hom.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsAbGroup opB eB invB}.

  (** * 1. Pointwise operations on homomorphisms *)

  Definition hom_carrier : Type := {f : A -> B & IsGroupHom opA opB f}.

  Definition hom_add (f g : hom_carrier) : hom_carrier.
  Proof.
    refine (fun x => opB (f.1 x) (g.1 x); _). constructor. intros x y.
    rewrite (@grouphom_op _ _ _ _ f.1 f.2), (@grouphom_op _ _ _ _ g.1 g.2).
    exact (abgroup_interchange _ _ _ _).
  Defined. (* data: its value is computed with *)

  Definition hom_zero : hom_carrier
    := (fun _ => eB; Build_IsGroupHom _ _ _ _ _ (fun _ _ => (monoid_unit_l eB)^)).

  Definition hom_neg (f : hom_carrier) : hom_carrier.
  Proof.
    refine (fun x => invB (f.1 x); _). constructor. intros x y.
    rewrite (@grouphom_op _ _ _ _ f.1 f.2). exact (abgroup_inv_op _ _).
  Defined. (* data: its value is computed with *)

  Example hom_add_apply (f g : hom_carrier) (x : A) : (hom_add f g).1 x = opB (f.1 x) (g.1 x)
    := idpath.

  Example hom_zero_apply (x : A) : hom_zero.1 x = eB := idpath.

  Example hom_neg_apply (f : hom_carrier) (x : A) : (hom_neg f).1 x = invB (f.1 x) := idpath.

  (** The pointwise sum of two homomorphisms, as a map. *)
  Global Instance isgrouphom_pointwise_op (f g : A -> B)
    `{hf : !IsGroupHom opA opB f} `{hg : !IsGroupHom opA opB g}
    : IsGroupHom opA opB (fun x => opB (f x) (g x))
    := (hom_add (f; hf) (g; hg)).2.

  (** * 2. The abelian group of homomorphisms *)

  Context `{Funext}.

  Definition path_hom {f g : hom_carrier} (h : forall x, f.1 x = g.1 x) : f = g
    := path_sigma_hprop f g (path_forall _ _ h).

  Global Instance isabgroup_hom : IsAbGroup hom_add hom_zero hom_neg.
  Proof.
    snrefine (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
               (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _).
    - exact _.
    - intros f g h. apply path_hom. intro x. exact (sg_assoc _ _ _).
    - intro f. apply path_hom. intro x. exact (monoid_unit_l _).
    - intro f. apply path_hom. intro x. exact (monoid_unit_r _).
    - intro f. apply path_hom. intro x. exact (group_inv_l _).
    - intro f. apply path_hom. intro x. exact (group_inv_r _).
    - intros f g. apply path_hom. intro x. exact (abgroup_comm _ _).
  Qed.

  Definition ab_hom : AbGroup := Build_AbGroup hom_carrier hom_add hom_zero hom_neg isabgroup_hom.

  Example ab_hom_unit : abgroup_unit ab_hom = hom_zero := idpath.

End Hom.

(** Negation in an abelian group is a homomorphism; not an instance,
    as its map is a variable. *)
Definition isgrouphom_abgroup_neg {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B}
  `{!IsAbGroup opB eB invB}
  : IsGroupHom opB opB invB
  := (hom_neg (opA := opB) (eB := eB) (invB := invB) (idmap; isgrouphom_id opB)).2.

(** * 3. Pre- and postcomposition *)

Section Compose.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B} {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsGroup opA eA invA}.

  Definition hom_precompose (h : A -> C) `{!IsGroupHom opA opC h}
    (f : hom_carrier (opA := opC) (opB := opB)) : hom_carrier (opA := opA) (opB := opB)
    := (f.1 o h; @isgrouphom_compose _ _ _ _ _ _ h f.1 _ f.2).

  Example hom_precompose_apply (h : A -> C) `{!IsGroupHom opA opC h}
    (f : hom_carrier (opA := opC) (opB := opB)) (x : A) : (hom_precompose h f).1 x = f.1 (h x)
    := idpath.

  Lemma isgrouphom_precompose `{Funext} `{!IsGroup opC eC invC} `{!IsAbGroup opB eB invB}
    (h : A -> C) `{!IsGroupHom opA opC h}
    : IsGroupHom (hom_add (eB := eB) (invB := invB)) (hom_add (eB := eB) (invB := invB))
        (hom_precompose h).
  Proof. constructor. intros f g. apply path_hom. intro x. reflexivity. Qed.

  Definition hom_postcompose (k : B -> C) `{!IsGroupHom opB opC k}
    (f : hom_carrier (opA := opA) (opB := opB)) : hom_carrier (opA := opA) (opB := opC)
    := (k o f.1; @isgrouphom_compose _ _ _ _ _ _ f.1 k f.2 _).

  Lemma isgrouphom_postcompose `{Funext} `{!IsAbGroup opB eB invB} `{!IsAbGroup opC eC invC}
    (k : B -> C) `{!IsGroupHom opB opC k}
    : IsGroupHom (hom_add (eB := eB) (invB := invB)) (hom_add (eB := eC) (invB := invC))
        (hom_postcompose k).
  Proof. constructor. intros f g. apply path_hom. intro x. exact (grouphom_op k _ _). Qed.

End Compose.
