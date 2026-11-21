(** The biproduct of two abelian groups as a functor. The biproduct
    [A × B] of two abelian groups is an abelian group,
    [abgroup_biprod A B]. Two homomorphisms [f : A -> A'] and
    [g : B -> B'] give the homomorphism [f × g : A × B -> A' × B'],
    which is an embedding when both are and a surjection when both are.
    The swap [A × B -> B × A] and the twist
    [(A × B) × C -> (C × B) × A] are homomorphisms.

    Re-proved from Coq-HoTT Algebra.AbGroups.Biproduct
    ([functor_ab_biprod], [functor_ab_biprod_embedding],
    [functor_ab_biprod_surjection], [direct_sum_swap],
    [ab_biprod_twist]). The action on homomorphisms is HoTT's
    [functor_prod] with a homomorphism instance, where Coq-HoTT's is a
    group homomorphism built from [ab_biprod_corec]. The swap and the
    twist are stated as homomorphisms only, where Coq-HoTT's
    [direct_sum_swap] and [ab_biprod_twist] are isomorphisms; their
    inverses are not stated here.

    Contents:
    1. The biproduct of two abelian groups
    2. The action on homomorphisms
    3. Swap and twist

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.Biproduct
    (`functor_ab_biprod`, `functor_ab_biprod_embedding`,
    `functor_ab_biprod_surjection`, `direct_sum_swap`, `ab_biprod_twist`);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 338 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Biproduct.

(** * 1. The biproduct of two abelian groups *)

Definition abgroup_biprod (A B : AbGroup) : AbGroup
  := ab_biprod (opA := abgroup_op A) (eA := abgroup_unit A) (invA := abgroup_inv A)
       (opB := abgroup_op B) (eB := abgroup_unit B) (invB := abgroup_inv B).

Example abgroup_biprod_unit (A B : AbGroup)
  : abgroup_unit (abgroup_biprod A B) = (abgroup_unit A, abgroup_unit B)
  := idpath.

(** * 2. The action on homomorphisms *)

Section Functor.

  Context {A A' B B' : AbGroup} (f : A -> A') (g : B -> B').

  Global Instance isgrouphom_functor_prod
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op B) (abgroup_op B') g}
    : IsGroupHom (abgroup_op (abgroup_biprod A B)) (abgroup_op (abgroup_biprod A' B'))
        (functor_prod f g)
    := Build_IsGroupHom _ _ _ _ (functor_prod f g)
         (fun x y => path_prod' (grouphom_op f _ _) (grouphom_op g _ _)).

  Global Instance isembedding_functor_prod `{!IsEmbedding f} `{!IsEmbedding g}
    : IsEmbedding (functor_prod f g)
    := istruncmap_functor_prod (-1) f g.

  Global Instance issurjection_functor_prod `{!IsSurjection f} `{!IsSurjection g}
    : IsSurjection (functor_prod f g).
  Proof.
    apply BuildIsSurjection; intros [a' b'].
    pose proof (center (merely (hfiber f a'))) as a.
    pose proof (center (merely (hfiber g b'))) as b.
    strip_truncations.
    exact (tr ((a.1, b.1); path_prod' a.2 b.2)).
  Qed.

End Functor.

Example functor_prod_pair {A A' B B' : AbGroup} (f : A -> A') (g : B -> B') (a : A) (b : B)
  : functor_prod f g (a, b) = (f a, g b)
  := idpath.

(** * 3. Swap and twist *)

Definition biprod_swap {A B : Type} (x : A * B) : B * A := (snd x, fst x).

Example biprod_swap_pair {A B : Type} (a : A) (b : B) : biprod_swap (a, b) = (b, a) := idpath.

Global Instance isgrouphom_biprod_swap {A B : AbGroup}
  : IsGroupHom (abgroup_op (abgroup_biprod A B)) (abgroup_op (abgroup_biprod B A)) biprod_swap
  := Build_IsGroupHom _ _ _ _ biprod_swap (fun _ _ => idpath).

(** [((a, b), c) ↦ ((c, b), a)]. *)
Definition biprod_twist {A B C : Type} (x : (A * B) * C) : (C * B) * A
  := ((snd x, snd (fst x)), fst (fst x)).

Example biprod_twist_pair {A B C : Type} (a : A) (b : B) (c : C)
  : biprod_twist ((a, b), c) = ((c, b), a)
  := idpath.

Global Instance isgrouphom_biprod_twist {A B C : AbGroup}
  : IsGroupHom (abgroup_op (abgroup_biprod (abgroup_biprod A B) C))
      (abgroup_op (abgroup_biprod (abgroup_biprod C B) A)) biprod_twist
  := Build_IsGroupHom _ _ _ _ biprod_twist (fun _ _ => idpath).
