(** Pushouts of short exact sequences of abelian groups. A sequence
    [A -> E -> B] pushes out along a homomorphism [f : A -> A'] to
    [A' -> A' ⊔_A E -> B], whose middle is the pushout of [f] and the
    inclusion. [E] maps to the pushed-out sequence; every morphism of
    sequences factors through the pushout of its domain along its first
    component, uniquely; a morphism whose third component is the
    identity exhibits its codomain as that pushout. Pushing the direct
    sum out along [f × g] is the direct sum of the pushouts.

    Re-proved from Coq-HoTT Algebra.AbSES.Pushout ([abses_pushout] to
    [abses_path_pushout_inclusion_commsq]). Exactness is
    [GroupExact.IsGroupExact], proved on representatives by
    [AbPushout.ab_pushout_split] where Coq-HoTT moves terms across a
    coset; the projection's square in [abses_pushout_morphism_rec] is
    checked on representatives, where Coq-HoTT uses that the quotient
    map is an epimorphism; [abses_pushout_morphism_rec_beta] closes with
    [AbSESMorphism.path_absesmorphism]. The constant map is
    [AbSESPullback.abgroup_const].

    Contents:
    1. The pushed-out sequence
    2. Its universal property
    3. Direct sums

    Layer: Algebra.
    Dependencies: GroupHom, KernelImage, QuotientGroup, GroupExact,
    Biproduct, BiprodFunctor, AbPushout, AbPushoutMaps, AbSES, AbSESPath,
    AbSESMorphism, AbSESDirectSum, AbSESPullback; Hierarchy Operations,
    Notations, Monoid, Group, AlgebraStructures; HoTT Basics, Types,
    Truncations, Universes.HSet, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom KernelImage QuotientGroup GroupExact Biproduct
  BiprodFunctor AbPushout AbPushoutMaps AbSES AbSESPath AbSESMorphism AbSESDirectSum
  AbSESPullback.

(** * 1. The pushed-out sequence *)

#[local] Existing Instance abgroup_const.

Section Pushout.

  Context `{Univalence} {A A' B : AbGroup} (f : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (E : AbSES B A).

  Local Notation P := (ab_pushout (eA := abgroup_unit A) (invA := abgroup_inv A)
    (eB := abgroup_unit A') (invB := abgroup_inv A') (eC := abgroup_unit E) (invC := abgroup_inv E)
    f (abses_inclusion E)).

  (** [a' ↦ [(a', 0)]]. *)
  Definition abses_pushout_inl : A' -> P
    := ab_pushout_inl (opB := abgroup_op A') (opC := abgroup_op E) (invB := abgroup_inv A')
         (eC := abgroup_unit E) (invC := abgroup_inv E) f (abses_inclusion E).

  (** [e ↦ [(0, e)]]. *)
  Definition abses_pushout_inr : E -> P
    := ab_pushout_inr (opB := abgroup_op A') (opC := abgroup_op E) (eB := abgroup_unit A')
         (invB := abgroup_inv A') (invC := abgroup_inv E) f (abses_inclusion E).

  (** [[(a', e)] ↦ p e]. *)
  Definition abses_pushout_projection_map : P -> B
    := ab_pushout_rec f (abses_inclusion E) (opY := abgroup_op B) (fun _ => abgroup_unit B)
         (abses_projection E) (fun a => (iscomplex_abses E a)^).

  Global Instance isabses_pushout
    : IsAbSES abses_pushout_inl abses_pushout_projection_map.
  Proof.
    snapply Build_IsAbSES.
    - exact _.
    - exact _.
    - apply isembedding_isinj_hset.
      exact (isinj_ab_pushout_inl f (abses_inclusion E) (isinj_embedding _ _)).
    - apply BuildIsSurjection; intro b.
      refine (Trunc_functor (-1) _
                (@center _ (issurjection_abses_projection (i := abses_inclusion E) b))).
      intros [e q]; exists (abses_pushout_inr e).
      exact (ab_pushout_rec_beta_inr _ _ _ _ _ e @ q).
    - snapply Build_IsGroupExact.
      + intro a'; exact (ab_pushout_rec_beta_inl _ _ _ _ _ a').
      + srapply Quotient_ind_hprop; intros [a' e] k.
        assert (k' : kernel (eB := abgroup_unit B) (abses_projection E) e).
        { exact ((monoid_unit_l _)^ @ k). }
        pose proof (exact_kernel_image _ _ (isexact_abses _ _) e k') as m.
        strip_truncations; destruct m as [a r].
        (** [[(a', i a)] = [(a', 0)] + [(0, i a)] = [(a' + f a, 0)]]. *)
        refine (tr (abgroup_op A' a' (f a); _)).
        refine (grouphom_op abses_pushout_inl a' (f a) @ _
                @ (ab_pushout_split f (abses_inclusion E) (a', e))^).
        exact (ap (ab_pushout_mul f (abses_inclusion E) (abses_pushout_inl a'))
                 (ab_pushout_commsq f (abses_inclusion E) a @ ap _ r)).
  Defined. (* data: the class fields, read by abses_pushout *)

  (** [A' -> A' ⊔_A E -> B]. *)
  Definition abses_pushout : AbSES B A' := Build_AbSES P abses_pushout_inl
    abses_pushout_projection_map.

End Pushout.

Arguments abses_pushout {_ A A' B} f {_} E.
Arguments abses_pushout_inr {A A' B} f {_} E _.

Example abses_pushout_projection_class `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (E : AbSES B A) (a' : A') (e : E)
  : abses_projection (abses_pushout f E) (qclass _ (a', e))
    = abgroup_op B (abgroup_unit B) (abses_projection E e)
  := idpath.

(** * 2. Its universal property *)

(** [E] maps to its pushout. *)
Definition abses_pushout_morphism `{Univalence} {A A' B : AbGroup} (E : AbSES B A) (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
  : AbSESMorphism E (abses_pushout f E)
  := Build_AbSESMorphism (E := E) (F := abses_pushout f E) f (abses_pushout_inr f E) idmap
       (ab_pushout_commsq f (abses_inclusion E)) (ab_pushout_rec_beta_inr _ _ _ _ _).

Example abses_pushout_morphism_component2 `{Univalence} {A A' B : AbGroup} (E : AbSES B A)
  (f : A -> A') `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (e : E)
  : component2 (abses_pushout_morphism E f) e = qclass _ (abgroup_unit A', e)
  := idpath.

(** A morphism [E -> F] factors through the pushout of [E] along its
    first component. *)
Definition abses_pushout_morphism_rec `{Univalence} {A B X Y : AbGroup}
  {E : AbSES B A} {F : AbSES Y X} (f : AbSESMorphism E F)
  : AbSESMorphism (abses_pushout (component1 f) E) F.
Proof.
  snapply (Build_AbSESMorphism (E := abses_pushout (component1 f) E) (F := F) idmap _
             (component3 f)).
  - exact (ab_pushout_rec (component1 f) (abses_inclusion E) (abses_inclusion F)
             (component2 f) (left_square f)).
  - exact _.
  - exact _.
  - exact _.
  - intro x; exact (ab_pushout_rec_beta_inl _ _ _ _ _ x)^.
  - srapply Quotient_ind_hprop; intros [x e]; cbn.
    refine (grouphom_op (abses_projection F) _ _ @ _ @ (grouphom_op (component3 f) _ _)^).
    exact (ap011 (abgroup_op Y) (iscomplex_abses F x @ (grouphom_unit (component3 f))^)
             (right_square f e)).
Defined. (* data: a morphism of sequences, computed with *)

Example abses_pushout_morphism_rec_class `{Univalence} {A B X Y : AbGroup}
  {E : AbSES B A} {F : AbSES Y X} (f : AbSESMorphism E F) (x : X) (e : E)
  : component2 (abses_pushout_morphism_rec f) (qclass _ (x, e))
    = abgroup_op F (abses_inclusion F x) (component2 f e)
  := idpath.

(** The morphism is the map to the pushout followed by the
    factorisation. *)
Definition abses_pushout_morphism_rec_beta `{Univalence} {A B X Y : AbGroup}
  {E : AbSES B A} {F : AbSES Y X} (f : AbSESMorphism E F)
  : f = absesmorphism_compose (abses_pushout_morphism_rec f)
          (abses_pushout_morphism E (component1 f)).
Proof.
  snapply path_absesmorphism.
  1,3: intro; reflexivity.
  intro e; cbn.
  symmetry; apply ab_pushout_rec_beta_inr.
Defined. (* data: a path of morphisms, computed with *)

(** A morphism whose third component is the identity gives path data
    from the pushout of its domain to its codomain. *)
Definition abses_pushout_component3_id' `{Univalence} {A A' B : AbGroup}
  {E : AbSES B A'} {F : AbSES B A}
  (f : AbSESMorphism E F) (h : forall b, component3 f b = b)
  : abses_path_data_iso (abses_pushout (component1 f) E) F.
Proof.
  pose (g := abses_pushout_morphism_rec f).
  exact (abses_path_data_to_iso (component2 g; (_,
    fun a => (left_square g a)^, fun z => (right_square g z @ h _)^))).
Defined. (* data: path data, read by abses_pushout_component3_id *)

Definition abses_pushout_component3_id `{Univalence} {A A' B : AbGroup}
  {E : AbSES B A'} {F : AbSES B A}
  (f : AbSESMorphism E F) (h : forall b, component3 f b = b)
  : abses_pushout (component1 f) E = F
  := equiv_path_abses_iso (abses_pushout_component3_id' f h).

(** A path from the pushout of [E] along [f] to [F] gives a map of
    middles under [f]. *)
Definition abses_path_pushout_inclusion_commsq `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
  (E : AbSES B A) (F : AbSES B A') (p : abses_pushout f E = F)
  : {phi : E -> F & IsGroupHom (abgroup_op E) (abgroup_op F) phi
      * (forall a, abses_inclusion F (f a) = phi (abses_inclusion E a))}.
Proof.
  destruct p.
  exact (abses_pushout_inr f E; (_, ab_pushout_commsq f (abses_inclusion E))).
Defined. (* data: a map of middles, computed with *)

(** * 3. Direct sums *)

(** Maps to the pushouts give a map to their direct sum. *)
Definition abses_directsum_pushout_morphism `{Univalence} {A A' B C C' D : AbGroup}
  {E : AbSES B A} {F : AbSES D C} (f : A -> A') (g : C -> C')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op C) (abgroup_op C') g}
  : AbSESMorphism (abses_direct_sum E F)
      (abses_direct_sum (abses_pushout f E) (abses_pushout g F))
  := functor_abses_directsum (abses_pushout_morphism E f) (abses_pushout_morphism F g).

(** Pushing a direct sum out along [f × g] is the direct sum of the
    pushouts. *)
Definition abses_directsum_distributive_pushouts `{Univalence}
  {A A' B C C' D : AbGroup} {E : AbSES B A} {F : AbSES D C} (f : A -> A') (g : C -> C')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op C) (abgroup_op C') g}
  : abses_pushout (A := abgroup_biprod A C) (A' := abgroup_biprod A' C') (functor_prod f g)
      (abses_direct_sum E F)
    = abses_direct_sum (abses_pushout f E) (abses_pushout g F)
  := abses_pushout_component3_id (abses_directsum_pushout_morphism f g) (fun _ => idpath).

Example abses_directsum_pushout_morphism_component1 `{Univalence} {A A' B C C' D : AbGroup}
  {E : AbSES B A} {F : AbSES D C} (f : A -> A') (g : C -> C')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} `{!IsGroupHom (abgroup_op C) (abgroup_op C') g}
  (a : A) (c : C)
  : component1 (abses_directsum_pushout_morphism (E := E) (F := F) f g) (a, c) = (f a, g c)
  := idpath.
