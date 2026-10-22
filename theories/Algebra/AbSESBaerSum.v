(** The Baer sum of short exact sequences of abelian groups. The sum
    of [E] and [F] in [AbSES B A] is the direct sum [E ⊕ F], pushed out
    along the codiagonal [A × A -> A] and pulled back along the
    diagonal [B -> B × B]. A morphism of sequences exhibits the pushout
    of its domain along its first component as the pullback of its
    codomain along its third, so pushing out and pulling back commute.
    Pulling back along a sum of maps, or pushing out along one, is the
    Baer sum of the two; from this the Baer sum is commutative, has the
    split sequence as unit on both sides, and has the pullback along
    negation as inverse.

    Re-proved from Coq-HoTT Algebra.AbSES.BaerSum ([abses_baer_sum] to
    [baer_sum_distributive_pushouts]), without the bifunctor instances
    on [AbGroup^op] ([is0bifunctor_abses'], [is1bifunctor_abses']),
    for want of a wild category of abelian groups, as in
    [AbSESPullbackFiber]; [abses_reorder_pullback_pushout], a second
    copy of [abses_pushout_pullback_reorder], is left out. The sum of
    maps is the pointwise sum [AbHom.isgrouphom_pointwise_op], and
    negation is [AbHom.isgrouphom_abgroup_neg]. Where Coq-HoTT uses
    that two composites of maps are equal by definition, the instances
    proving them homomorphisms differ here, and the step is
    [abses_pullback_homotopic] or [abses_pushout_homotopic] at a
    pointwise [idpath].

    Contents:
    1. The Baer sum
    2. Pushing out and pulling back commute
    3. Sums of maps
    4. Commutativity, units and inverses

    Layer: Algebra.
    Dependencies: GroupHom, Biproduct, BiprodFunctor, AbHom,
    GroupPullback, AbSES,
    AbSESPath, AbSESMorphism, AbSESDirectSum, AbSESPullback,
    AbSESPullbackLaws, AbSESPullbackComplex, AbSESPushout,
    AbSESPushoutLaws; Hierarchy Operations, Notations, Monoid, Group,
    AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Biproduct BiprodFunctor AbHom GroupPullback AbSES
  AbSESPath AbSESMorphism AbSESDirectSum AbSESPullback AbSESPullbackLaws AbSESPullbackComplex
  AbSESPushout AbSESPushoutLaws.

(** * 1. The Baer sum *)

(** [E + F]: the direct sum, pushed out along the codiagonal and pulled
    back along the diagonal. *)
Definition abses_baer_sum `{Univalence} {B A : AbGroup} (E F : AbSES B A) : AbSES B A
  := abses_pullback (B := abgroup_biprod B B) ab_diagonal
       (abses_pushout (A := abgroup_biprod A A) ab_codiagonal (abses_direct_sum E F)).

(** [a] goes to [a] in the pushout, over the diagonal. *)
Example abses_baer_sum_inclusion_pr1 `{Univalence} {B A : AbGroup} (E F : AbSES B A) (a : A)
  : grp_pullback_pr1 _ _ (abses_inclusion (abses_baer_sum E F) a)
    = abses_inclusion (abses_pushout (A := abgroup_biprod A A) ab_codiagonal
        (abses_direct_sum E F)) a
  := idpath.

Example abses_baer_sum_projection_apply `{Univalence} {B A : AbGroup} (E F : AbSES B A)
  (x : abses_baer_sum E F)
  : abses_projection (abses_baer_sum E F) x = grp_pullback_pr2 _ _ x
  := idpath.

(** * 2. Pushing out and pulling back commute *)

Definition abses_pushout_is_pullback' `{Univalence} {A A' B B' : AbGroup}
  {E : AbSES B A} {E' : AbSES B' A'} (f : AbSESMorphism E E')
  : abses_path_data_iso (abses_pushout (component1 f) E) (abses_pullback (component3 f) E')
  (** [f] factors through the pushout by a morphism whose first
      component is the identity. *)
  := abses_pullback_component1_id' (abses_pushout_morphism_rec f) (fun _ => idpath).

Definition abses_pushout_is_pullback `{Univalence} {A A' B B' : AbGroup}
  {E : AbSES B A} {E' : AbSES B' A'} (f : AbSESMorphism E E')
  : abses_pushout (component1 f) E = abses_pullback (component3 f) E'
  := equiv_path_abses_iso (abses_pushout_is_pullback' f).

Definition abses_pushout_pullback_reorder' `{Univalence} {A A' B B' : AbGroup}
  (E : AbSES B A) (f : A -> A') (g : B' -> B)
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op B') (abgroup_op B) g}
  : abses_path_data_iso (abses_pushout f (abses_pullback g E)) (abses_pullback g (abses_pushout f E)).
Proof.
  (** The composite [E_g -> E -> f E] has components [f] and [g]. *)
  pose (F := absesmorphism_compose (abses_pushout_morphism E f) (abses_pullback_morphism E g)).
  exact (abses_pushout_is_pullback' (Build_AbSESMorphism (E := abses_pullback g E)
    (F := abses_pushout f E) f (component2 F) g (left_square F) (right_square F))).
Defined. (* data: path data, read by abses_pushout_pullback_reorder *)

Definition abses_pushout_pullback_reorder `{Univalence} {A A' B B' : AbGroup}
  (E : AbSES B A) (f : A -> A') (g : B' -> B)
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op B') (abgroup_op B) g}
  : abses_pushout f (abses_pullback g E) = abses_pullback g (abses_pushout f E)
  := equiv_path_abses_iso (abses_pushout_pullback_reorder' E f g).

(** * 3. Sums of maps *)

Lemma baer_sum_distributive_pullbacks `{Univalence} {A B B' : AbGroup}
  (E : AbSES B A) (f g : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} `{!IsGroupHom (abgroup_op B') (abgroup_op B) g}
  : abses_pullback (fun b => abgroup_op B (f b) (g b)) E
    = abses_baer_sum (abses_pullback f E) (abses_pullback g E).
Proof.
  (** [f + g] is the codiagonal after [(f, g)], and [(f, g)] is [f × g]
      after the diagonal. *)
  refine (abses_pullback_homotopic _ (ab_codiagonal o biprod_corec f g) (fun _ => idpath) E @ _).
  refine ((abses_pullback_compose (B1 := abgroup_biprod B B) (biprod_corec f g) ab_codiagonal E)^
          @ _).
  refine (ap (abses_pullback (B := abgroup_biprod B B) (biprod_corec f g))
            (abses_pushout_is_pullback (abses_codiagonal E))^ @ _).
  refine (abses_pullback_homotopic _ _ (fun _ => idpath) _
          @ (abses_pullback_compose (B1 := abgroup_biprod B' B') (B2 := abgroup_biprod B B)
               ab_diagonal (functor_prod f g) _)^ @ _).
  refine (ap (abses_pullback (B := abgroup_biprod B' B') ab_diagonal)
            (abses_pushout_pullback_reorder _ _ _)^ @ _).
  exact (ap (fun X => abses_pullback (B := abgroup_biprod B' B') ab_diagonal
                        (abses_pushout (A := abgroup_biprod A A) ab_codiagonal X))
           (abses_directsum_distributive_pullbacks f g)).
Defined. (* data: a path of sequences, read by baer_sum_unit_r *)

Lemma baer_sum_distributive_pushouts `{Univalence} {A A' B : AbGroup}
  (E : AbSES B A') (f g : A' -> A)
  `{!IsGroupHom (abgroup_op A') (abgroup_op A) f} `{!IsGroupHom (abgroup_op A') (abgroup_op A) g}
  : abses_pushout (fun a => abgroup_op A (f a) (g a)) E
    = abses_baer_sum (abses_pushout f E) (abses_pushout g E).
Proof.
  refine (abses_pushout_homotopic _ _ (fun _ => idpath) E
          @ abses_pushout_compose (A1 := abgroup_biprod A A) (biprod_corec f g) ab_codiagonal E @ _).
  refine (ap (abses_pushout (A := abgroup_biprod A A) ab_codiagonal) _ @ _).
  1: exact (abses_pushout_homotopic _ _ (fun _ => idpath) E
            @ abses_pushout_compose (A1 := abgroup_biprod A' A') (A2 := abgroup_biprod A A)
                ab_diagonal (functor_prod f g) E).
  refine (ap (fun X => abses_pushout (A := abgroup_biprod A A) ab_codiagonal
                         (abses_pushout (A := abgroup_biprod A' A') (A' := abgroup_biprod A A)
                            (functor_prod f g) X))
            (abses_pushout_is_pullback (abses_diagonal E)) @ _).
  refine (ap (abses_pushout (A := abgroup_biprod A A) ab_codiagonal)
            (abses_pushout_pullback_reorder _ _ _) @ _).
  refine (abses_pushout_pullback_reorder _ _ _ @ _).
  exact (ap (fun X => abses_pullback (B := abgroup_biprod B B) ab_diagonal
                        (abses_pushout (A := abgroup_biprod A A) ab_codiagonal X))
           (abses_directsum_distributive_pushouts f g)).
Defined. (* data: a path of sequences, computed with *)

(** * 4. Commutativity, units and inverses *)

Lemma baer_sum_commutative `{Univalence} {A B : AbGroup} (E F : AbSES B A)
  : abses_baer_sum E F = abses_baer_sum F E.
Proof.
  unfold abses_baer_sum.
  (** The diagonal is the swap after the diagonal. *)
  refine (ap (abses_pullback (B := abgroup_biprod B B) ab_diagonal) _
          @ abses_pullback_compose (B1 := abgroup_biprod B B) (B2 := abgroup_biprod B B)
              ab_diagonal biprod_swap _
          @ abses_pullback_homotopic _ _ (fun _ => idpath) _).
  (** The codiagonal is the codiagonal after the swap, as [A] is
      abelian. *)
  refine (abses_pushout_homotopic _ _ _ _
          @ abses_pushout_compose (A0 := abgroup_biprod A A) (A1 := abgroup_biprod A A) (A2 := A)
              biprod_swap ab_codiagonal _ @ _).
  1: intros [a a']; exact (abgroup_comm a a').
  refine (ap (abses_pushout (A := abgroup_biprod A A) ab_codiagonal)
            (abses_pushout_is_pullback (abses_swap_morphism E F)) @ _).
  exact (abses_pushout_pullback_reorder _ _ _).
Defined. (* data: a path of sequences, read by baer_sum_unit_l *)

Lemma baer_sum_unit_r `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_baer_sum E (abses_split B A) = E.
Proof.
  (** The split sequence is the pullback along zero, and [id + 0] is
      [id]. *)
  refine (ap (abses_baer_sum E) (abses_pullback_const E) @ _).
  refine (ap (fun F => abses_baer_sum F (abses_pullback (fun _ : B => abgroup_unit B) E))
            (abses_pullback_id E)^ @ _).
  refine ((baer_sum_distributive_pullbacks E idmap _)^ @ _).
  refine (abses_pullback_homotopic _ idmap (fun b => monoid_unit_r b) E @ _).
  apply abses_pullback_id.
Defined. (* data: a path of sequences, read by baer_sum_unit_l *)

Definition baer_sum_unit_l `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_baer_sum (abses_split B A) E = E
  := baer_sum_commutative _ _ @ baer_sum_unit_r _.

Local Existing Instance isgrouphom_abgroup_neg.

Lemma baer_sum_inverse_l `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_baer_sum E (abses_pullback (abgroup_inv B) E) = abses_split B A.
Proof.
  (** [id - id] is zero. *)
  refine (ap (fun F => abses_baer_sum F (abses_pullback (abgroup_inv B) E))
            (abses_pullback_id E)^ @ _).
  refine ((baer_sum_distributive_pullbacks E idmap _)^ @ _).
  refine (abses_pullback_homotopic _ (fun _ : B => abgroup_unit B) (fun b => group_inv_r b) E @ _).
  exact (abses_pullback_const E)^.
Defined. (* data: a path of sequences, read by baer_sum_inverse_r *)

Definition baer_sum_inverse_r `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_baer_sum (abses_pullback (abgroup_inv B) E) E = abses_split B A
  := baer_sum_commutative _ _ @ baer_sum_inverse_l _.
