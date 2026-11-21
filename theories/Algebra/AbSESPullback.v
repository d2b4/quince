(** Pullbacks of short exact sequences of abelian groups. A sequence
    [A -> E -> B] pulls back along a homomorphism [f : B' -> B] to
    [A -> E ×_B B' -> B'], whose middle is the pullback of the
    projection and [f]. The pulled-back sequence maps to [E]; every
    morphism of sequences factors through the pullback of its codomain
    along its third component (that the factorisation is unique is
    not stated, here or in Coq-HoTT, whose comment claims it); a
    morphism whose first
    component is the identity exhibits its domain as that pullback.
    Pulling back the direct sum along [f × g] is the direct sum of the
    pullbacks.

    Re-proved from Coq-HoTT Algebra.AbSES.Pullback ([abses_pullback] to
    [abses_path_pullback_projection_commsq]). Exactness is
    [GroupExact.IsGroupExact], proved directly where Coq-HoTT goes
    through [hfiber_pullback_along_pointed]; the inclusion's map to
    the second factor is the constant map, [abgroup_const];
    [abses_pullback_morphism_corec_beta] closes with
    [AbSESMorphism.path_absesmorphism].

    Contents:
    1. The pulled-back sequence
    2. Its universal property
    3. Direct sums

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Pullback (`abses_pullback`
    to `abses_path_pullback_projection_commsq`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 501 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom KernelImage GroupExact Biproduct BiprodFunctor
  GroupPullback AbPullback AbSES AbSESPath AbSESMorphism AbSESDirectSum.

(** * 1. The pulled-back sequence *)

(** The constant homomorphism. *)
Definition abgroup_const {A B : AbGroup} : IsGroupHom (abgroup_op A) (abgroup_op B)
  (fun _ => abgroup_unit B)
  := Build_IsGroupHom _ _ (abgroup_op A) (abgroup_op B) _ (fun _ _ => (monoid_unit_l _)^).

Section Pullback.

  Context {A B B' : AbGroup} (f : B' -> B) `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}
    (E : AbSES B A).

  Local Notation P := (ab_pullback (abses_projection E) f).

  (** [a ↦ (i a, 0)]. *)
  Definition abses_pullback_inclusion : A -> P
    := grp_pullback_corec (abses_projection E) f (abses_inclusion E) (fun _ => abgroup_unit B')
         (fun a => iscomplex_abses E a @ (grouphom_unit f)^).

  Definition abses_pullback_projection_map : P -> B'
    := grp_pullback_pr2 (abses_projection E) f.

  Global Instance isabses_pullback
    : IsAbSES abses_pullback_inclusion abses_pullback_projection_map.
  Proof.
    snapply Build_IsAbSES.
    - exact (isgrouphom_grp_pullback_corec _ _ _ _ _ (IsGroupHom3 := abgroup_const)).
    - exact _.
    - apply isembedding_isinj_hset; intros a a' q.
      exact (isinj_embedding (abses_inclusion E) _ a a' (ap (fun x => fst x.1) q)).
    - exact _.
    - snapply Build_IsGroupExact.
      + intro a; reflexivity.
      + intros [[e b'] q] k; cbn in q; unfold kernel in k.
        assert (k' : kernel (eB := abgroup_unit B) (abses_projection E) e).
        { exact (q @ ap f k @ grouphom_unit f). }
        pose proof (exact_kernel_image _ _ (isexact_abses _ _) e k') as a.
        strip_truncations; destruct a as [a r].
        refine (tr (a; _)); apply path_sigma_hprop.
        exact (path_prod' r k^).
  Defined. (* data: the class fields, read by abses_pullback *)

  (** [A -> E ×_B B' -> B']. *)
  Definition abses_pullback : AbSES B' A := Build_AbSES P abses_pullback_inclusion
    abses_pullback_projection_map.

End Pullback.

Arguments abses_pullback {A B B'} f {_} E.

Example abses_pullback_inclusion_pr1 {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (E : AbSES B A) (a : A)
  : grp_pullback_pr1 _ _ (abses_inclusion (abses_pullback f E) a) = abses_inclusion E a
  := idpath.

Example abses_pullback_projection_apply {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (E : AbSES B A) (x : abses_pullback f E)
  : abses_projection (abses_pullback f E) x = grp_pullback_pr2 (abses_projection E) f x
  := idpath.

(** * 2. Its universal property *)

(** The pulled-back sequence maps to [E]. *)
Definition abses_pullback_morphism {A B B' : AbGroup} (E : AbSES B A) (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}
  : AbSESMorphism (abses_pullback f E) E
  := Build_AbSESMorphism (E := abses_pullback f E) (F := E) idmap (grp_pullback_pr1 _ _) f
       (fun _ => idpath) (grp_pullback_commsq _ _).

Example abses_pullback_morphism_component3 {A B B' : AbGroup} (E : AbSES B A) (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (b : B')
  : component3 (abses_pullback_morphism E f) b = f b
  := idpath.

(** A morphism [E -> F] factors through the pullback of [F] along
    its third component. *)
Definition abses_pullback_morphism_corec {A B X Y : AbGroup}
  {E : AbSES B A} {F : AbSES Y X} (f : AbSESMorphism E F)
  : AbSESMorphism E (abses_pullback (component3 f) F).
Proof.
  snapply (Build_AbSESMorphism (E := E) (F := abses_pullback (component3 f) F)
             (component1 f) _ idmap).
  - exact (grp_pullback_corec (abses_projection F) (component3 f) (component2 f)
             (abses_projection E) (right_square f)).
  - exact _.
  - exact _.
  - exact _.
  - intro a; apply path_sigma_hprop.
    exact (path_prod' (left_square f a) (iscomplex_abses E a)^).
  - intro e; reflexivity.
Defined. (* data: a morphism of sequences, computed with *)

Example abses_pullback_morphism_corec_component1 {A B X Y : AbGroup}
  {E : AbSES B A} {F : AbSES Y X} (f : AbSESMorphism E F) (a : A)
  : component1 (abses_pullback_morphism_corec f) a = component1 f a
  := idpath.

(** The morphism is the factorisation followed by the map from the
    pullback. *)
Definition abses_pullback_morphism_corec_beta `{Funext}
  {A B X Y : AbGroup} {E : AbSES B A} {F : AbSES Y X} (f : AbSESMorphism E F)
  : f = absesmorphism_compose (abses_pullback_morphism F (component3 f))
          (abses_pullback_morphism_corec f)
  := path_absesmorphism f (absesmorphism_compose (abses_pullback_morphism F (component3 f))
       (abses_pullback_morphism_corec f)) (fun _ => idpath) (fun _ => idpath) (fun _ => idpath).

(** A morphism whose first component is the identity gives path data
    from its domain to the pullback of its codomain. *)
Definition abses_pullback_component1_id' {A B B' : AbGroup}
  {E : AbSES B A} {F : AbSES B' A}
  (f : AbSESMorphism E F) (h : forall a, component1 f a = a)
  : abses_path_data_iso E (abses_pullback (component3 f) F).
Proof.
  pose (g := abses_pullback_morphism_corec f).
  exact (abses_path_data_to_iso (component2 g; (_,
    fun a => (left_square g a)^ @ ap (abses_inclusion _) (h a), fun e => idpath))).
Defined. (* data: path data, read by abses_pullback_component1_id *)

Definition abses_pullback_component1_id `{Univalence} {A B B' : AbGroup}
  {E : AbSES B A} {F : AbSES B' A}
  (f : AbSESMorphism E F) (h : forall a, component1 f a = a)
  : E = abses_pullback (component3 f) F
  := equiv_path_abses_iso (abses_pullback_component1_id' f h).

(** A path from the pullback of [E] along [f] to [F] gives a map of
    middles over [f]. *)
Definition abses_path_pullback_projection_commsq {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}
  (E : AbSES B A) (F : AbSES B' A) (p : abses_pullback f E = F)
  : {phi : F -> E & IsGroupHom (abgroup_op F) (abgroup_op E) phi
      * (forall x, abses_projection E (phi x) = f (abses_projection F x))}.
Proof.
  destruct p.
  exact (grp_pullback_pr1 _ _; (_, grp_pullback_commsq _ _)).
Defined. (* data: a map of middles, computed with *)

(** * 3. Direct sums *)

(** Maps from the pullbacks give a map from their direct sum. *)
Definition abses_directsum_pullback_morphism {A B B' C D D' : AbGroup}
  {E : AbSES B A} {F : AbSES D C} (f : B' -> B) (g : D' -> D)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} `{!IsGroupHom (abgroup_op D') (abgroup_op D) g}
  : AbSESMorphism (abses_direct_sum (abses_pullback f E) (abses_pullback g F))
      (abses_direct_sum E F)
  := functor_abses_directsum (abses_pullback_morphism E f) (abses_pullback_morphism F g).

(** Pulling back a direct sum along [f × g] is the direct sum of the
    pullbacks. *)
Definition abses_directsum_distributive_pullbacks `{Univalence}
  {A B B' C D D' : AbGroup} {E : AbSES B A} {F : AbSES D C} (f : B' -> B) (g : D' -> D)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} `{!IsGroupHom (abgroup_op D') (abgroup_op D) g}
  : abses_pullback (B := abgroup_biprod B D) (B' := abgroup_biprod B' D') (functor_prod f g)
      (abses_direct_sum E F)
    = abses_direct_sum (abses_pullback f E) (abses_pullback g F)
  := (abses_pullback_component1_id (abses_directsum_pullback_morphism f g) (fun _ => idpath))^.

Example abses_directsum_pullback_morphism_component3 {A B B' C D D' : AbGroup}
  {E : AbSES B A} {F : AbSES D C} (f : B' -> B) (g : D' -> D)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} `{!IsGroupHom (abgroup_op D') (abgroup_op D) g}
  (b : B') (d : D')
  : component3 (abses_directsum_pullback_morphism (E := E) (F := F) f g) (b, d) = (f b, g d)
  := idpath.
