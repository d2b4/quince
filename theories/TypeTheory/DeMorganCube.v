(** The de Morgan cube category. The de Morgan terms in [n] names are a
    relative monad on [Fin] in sets, the unit the names and the Kleisli
    extension substitution; the opposite of its Kleisli category is the
    cube category of Cohen, Coquand, Huber and Mörtberg, whose
    morphisms from [m] to [n] are the [n]-tuples of de Morgan terms in
    [m] names. Its hom-sets have decidable paths. Reading a lattice
    term as a de Morgan term is a morphism of relative monads, so a
    functor from the cube category with connections, injective on
    morphisms. Reversing every name is an involution of each cube; on
    the interval it exchanges the two endpoints, and it carries the
    meet connection to the join of the reversed names, as de Morgan's
    law says.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory: a constructive interpretation of the univalence
    axiom", TYPES 2015, arXiv 1611.02108v1, section 8.1 (page 17): the
    category of cubes has a morphism from [J] to [I] for each map
    [I -> dM(J)] into the free de Morgan algebra, with identities and
    composition from the Kleisli category of [dM]; Buchholtz and
    Morehouse, "Varieties of cubical sets", RAMiCS 2017, arXiv
    1701.08189v2, page 7: [C_dM], the cube category of de Morgan
    algebras, which satisfy the laws of Table 1 except Kleene's law.

    Contents:
    1. The relative monad of de Morgan terms
    2. The de Morgan cube category
    3. The inclusion of the cubes with connections
    4. Reversal

    Layer: TypeTheory.
    Dependencies: SyntaxMonad, CartesianCube, CubicalSet, MonotoneBool,
    DedekindCube, DeMorganBool; Categories Category, Functor,
    RelativeMonad, RelativeMonadMor, RelativeKleisli,
    RelativeKleisliMor; Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeMonadMor
  RelativeKleisli RelativeKleisliMor.
From Quince.TypeTheory Require Import SyntaxMonad CartesianCube CubicalSet MonotoneBool
  DedekindCube DeMorganBool.

Section DeMorganCube.

  Context `{Funext}.

  (** * 1. The relative monad of de Morgan terms *)

  Definition dm_term (n : nat) : HSet := Build_HSet (dm_bool n).

  Definition dm_relmonad : RelMonad fin_functor.
  Proof.
    snapply (Build_RelMonad scope_precategory hset_precategory fin_functor dm_term
               (fun n => dm_var) (fun m n σ => dm_bind σ)).
    - intros m n σ. apply path_forall. exact (dm_bind_var σ).
    - intro m. apply path_forall. exact dm_var_bind.
    - intros l m n σ τ. apply path_forall. exact (dm_bind_bind σ τ).
  Defined. (* data: the cube category below composes with it *)

  (** * 2. The de Morgan cube category *)

  Definition demorgan_cube : PreCategory := cube_cat_of dm_relmonad.

  Definition dmcube (n : nat) : demorgan_cube := rkl (C := scope_precategory) n.

  Example demorgan_cube_hom (m n : nat) : hom (dmcube m) (dmcube n) = (Fin n -> dm_bool m)
    := idpath.

  Global Instance decidablepaths_dmcube_hom (m n : nat)
    : DecidablePaths (hom (dmcube m) (dmcube n))
    := decidablepaths_fin_fun n (dm_bool m).

  (** * 3. The inclusion of the cubes with connections *)

  Definition dlat_to_dm : RelMonadMor dlat_relmonad dm_relmonad.
  Proof.
    exists (fun n => mbf_to_dm). split.
    - intro n. reflexivity.
    - intros m n k. reflexivity.
  Defined. (* data: the functor below computes with it *)

  Definition dedekind_to_demorgan : Functor dedekind_cube demorgan_cube
    := functor_opp (rel_kleisli_mor dlat_to_dm).

  Example dedekind_to_demorgan_fmor (m n : nat) (f : hom (dcube m) (dcube n)) (j : Fin n)
    : @fmor _ _ dedekind_to_demorgan (dcube m) (dcube n) f j = mbf_to_dm (f j)
    := idpath.

  (** The inclusion is faithful. *)
  Lemma isinj_dedekind_to_demorgan {m n : nat} (f g : hom (dcube m) (dcube n))
    (p : fmor dedekind_to_demorgan f = fmor dedekind_to_demorgan g)
    : f = g.
  Proof.
    apply path_forall. intro j. exact (isinj_mbf_to_dm _ _ (ap10 p j)).
  Qed.

  Definition dmcube_face (n : nat) (k : Fin (S n)) (e : Bool) : hom (dmcube n) (dmcube (S n))
    := fmor dedekind_to_demorgan (dcube_face n k e).

  Definition dmcube_meet : hom (dmcube 2) (dmcube 1) := fmor dedekind_to_demorgan dcube_meet.

  Definition dmcube_join : hom (dmcube 2) (dmcube 1) := fmor dedekind_to_demorgan dcube_join.

  (** * 4. Reversal *)

  (** Reverse every name of the [n]-cube. *)
  Definition dmcube_rev (n : nat) : hom (dmcube n) (dmcube n) := fun j => dm_covar j.

  Lemma dmcube_rev_rev (n : nat)
    : cat_comp (dmcube_rev n) (dmcube_rev n) = cat_id (dmcube n).
  Proof.
    apply path_forall. intro j. apply path_dm_bool. intros v w. exact (negb_negb (v j)).
  Qed.

  (** Reversing the interval exchanges its endpoints. *)
  Lemma dmcube_face_rev (e : Bool)
    : cat_comp (dmcube_face 0 (inr tt) e) (dmcube_rev 1) = dmcube_face 0 (inr tt) (negb e).
  Proof.
    apply path_forall. intros [[]|[]]. apply path_dm_bool. intros v w. reflexivity.
  Qed.

  (** De Morgan's law: the reversal of the meet connection is the join
      of the reversed names. *)
  Lemma dmcube_meet_rev
    : cat_comp dmcube_meet (dmcube_rev 1) = cat_comp (dmcube_rev 2) dmcube_join.
  Proof.
    apply path_forall. intros [[]|[]]. apply path_dm_bool. intros v w. cbn.
    destruct (w (inl (inr tt))), (w (inr tt)); reflexivity.
  Qed.

  (** Reversal is not the identity. *)
  Example dmcube_rev_ne_id
    : match dec_paths (dmcube_rev 1) (cat_id (dmcube 1)) with inl _ => false | inr _ => true end
      = true
    := idpath.

End DeMorganCube.
