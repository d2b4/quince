(** Sequences that split after pulling back along an inclusion descend.
    Let [E : AbSES C B] be [B -> E -> C] and [F : AbSES E A] be
    [A -> F -> E], and let the pullback of [F] along [E]'s inclusion
    split, by path data [p] to [A -> A × B -> B]. Then [b ↦ (0, b)],
    carried back by [p] and projected to [F], is an inclusion
    [B -> F] over [E]'s inclusion, and [A -> F / B -> C] is a short
    exact sequence whose pullback along [E]'s projection is [F]: what
    splits on [B] comes from [C].

    Re-proved from Coq-HoTT Algebra.AbSES.PullbackFiberSequence
    ([abses_pullback_inclusion_transpose_map] to
    [abses_pullback_inclusion0_map']). Differences: the map [B -> F] is
    an embedding because its projection to [E] is [E]'s inclusion, an
    embedding, where Coq-HoTT composes embeddings through the pullback;
    the new inclusion [A -> F / B] is an embedding by the same
    projection, where Coq-HoTT lifts the coset relation to [A × B];
    exactness is [GroupExact.IsGroupExact], proved on representatives;
    the quotient is [AbSESKernel.ab_cokernel] of the map [B -> F].

    Contents:
    1. The inclusion of [B] in [F]
    2. The descended sequence
    3. It pulls back to [F]

    Layer: Algebra.
    Dependencies: GroupHom, KernelImage, NormalSubgroup, QuotientGroup,
    GroupExact, Biproduct,
    GroupPullback, AbGroupPath, AbSES, AbSESPath, AbSESWild,
    AbSESMorphism, AbSESKernel, AbSESPullback; Categories WildCore;
    Hierarchy Operations, Notations, Monoid, Group, AlgebraStructures;
    HoTT Basics, Types, Truncations, Colimits.Quotient, Universes.HSet.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Colimits.Quotient Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore.
From Quince.Algebra Require Import GroupHom KernelImage NormalSubgroup QuotientGroup GroupExact
  Biproduct GroupPullback
  AbGroupPath AbSES AbSESPath AbSESWild AbSESMorphism AbSESKernel AbSESPullback.

Local Open Scope wild_scope.

Section Preimage.

  Context {A B C : AbGroup} (E : AbSES C B) (F : AbSES E A)
    (p : abses_pullback (abses_inclusion E) F $-> abses_split B A).

  (** * 1. The inclusion of [B] in [F] *)

  (** [b ↦ pr1 (p⁻¹ (0, b))]. *)
  Definition abses_pullback_inclusion_transpose_map : B -> F
    := grp_pullback_pr1 _ _ o (p^$).1 o biprod_inr (eA := abgroup_unit A).

  Local Notation t := abses_pullback_inclusion_transpose_map.

  Global Instance isgrouphom_abses_pullback_inclusion_transpose_map
    : IsGroupHom (abgroup_op B) (abgroup_op F) t.
  Proof. unfold abses_pullback_inclusion_transpose_map; rapply isgrouphom_compose. Defined. (* data: a homomorphism, read by its cokernel *)

  (** Over [E]'s inclusion. *)
  Lemma abses_pullback_inclusion_transpose_beta (b : B)
    : abses_projection F (t b) = abses_inclusion E b.
  Proof.
    refine (grp_pullback_commsq _ _ _ @ ap (abses_inclusion E) _).
    exact (snd (p^$).2 _)^.
  Qed.

  Global Instance isembedding_abses_pullback_inclusion_transpose_map : IsEmbedding t.
  Proof.
    apply isembedding_isinj_hset; intros b b' q.
    apply (isinj_embedding (abses_inclusion E) _).
    exact ((abses_pullback_inclusion_transpose_beta b)^ @ ap _ q
           @ abses_pullback_inclusion_transpose_beta b').
  Qed.

  (** * 2. The descended sequence *)

  (** [F / B]. *)
  Definition abses_pullback_inclusion_transpose_endpoint : AbGroup := ab_cokernel t.

  Local Notation Q := abses_pullback_inclusion_transpose_endpoint.

  Definition abses_pullback_trivial_preimage_inclusion : A -> Q
    := ab_cokernel_map t o abses_inclusion F.

  Definition abses_pullback_trivial_preimage_projection : Q -> C.
  Proof.
    refine (quotient_rec (image t) (abses_projection E o abses_projection F)
              (IsGroupHom0 := isgrouphom_compose _ _) _).
    intros x b; strip_truncations; destruct b as [b q]; destruct q.
    exact (ap (abses_projection E) (abses_pullback_inclusion_transpose_beta b)
           @ iscomplex_abses E b).
  Defined. (* data: the projection, computed with *)

  (** [A -> F / B -> C]. *)
  Definition abses_pullback_trivial_preimage `{Univalence} : AbSES C A.
  Proof.
    snapply (Build_AbSES Q abses_pullback_trivial_preimage_inclusion
               abses_pullback_trivial_preimage_projection).
    snapply Build_IsAbSES.
    1: unfold abses_pullback_trivial_preimage_inclusion; rapply isgrouphom_compose.
    1: unfold abses_pullback_trivial_preimage_projection; exact _.
    - apply isembedding_isinj_hset.
      refine (fst (injective_kernel_trivial (opA := abgroup_op A) (eA := abgroup_unit A)
        (invA := abgroup_inv A) (opB := abgroup_op Q) (eB := abgroup_unit Q)
        (invB := abgroup_inv Q) abses_pullback_trivial_preimage_inclusion) _).
      intros a k.
      (** [i a] is merely [t b]; projecting to [E], [b] is zero. *)
      pose proof (fst (kernel_qclass (IsNormalSubgroup0 := isnormal_abelian _) (image t)
                         (abses_inclusion F a)) k) as m.
      strip_truncations; destruct m as [b r].
      assert (s : b = abgroup_unit B).
      { apply (isinj_embedding (abses_inclusion E) _).
        exact ((abses_pullback_inclusion_transpose_beta b)^ @ ap (abses_projection F) r
               @ iscomplex_abses F a @ (grouphom_unit _)^). }
      apply (isinj_embedding (abses_inclusion F) _).
      exact (r^ @ ap t s @ grouphom_unit _ @ (grouphom_unit _)^).
    - apply BuildIsSurjection; intro c.
      pose proof (center (merely (hfiber (abses_projection E) c))) as e.
      strip_truncations; destruct e as [e q].
      pose proof (center (merely (hfiber (abses_projection F) e))) as f.
      strip_truncations; destruct f as [f r].
      exact (tr (ab_cokernel_map _ f; ap (abses_projection E) r @ q)).
    - snapply Build_IsGroupExact.
      + intro a. exact (ap (abses_projection E) (iscomplex_abses F a) @ grouphom_unit _).
      + srapply Quotient_ind_hprop; intros f k.
        (** [p f] is merely [i b], so [f - t b] is merely [i a]. *)
        pose proof (exact_kernel_image (abses_inclusion E) (abses_projection E)
                      (isexact_abses _ _) (abses_projection F f) k) as b.
        strip_truncations; destruct b as [b q].
        assert (k' : kernel (eB := abgroup_unit E) (abses_projection F)
                       (abgroup_op F f (abgroup_inv F (t b)))).
        { refine (grouphom_op _ _ _ @ ap (abgroup_op E _) (grouphom_inv _ _) @ _).
          refine (ap (fun x => abgroup_op E _ (abgroup_inv E x))
                    (abses_pullback_inclusion_transpose_beta b @ q) @ _).
          exact (group_inv_r _). }
        pose proof (exact_kernel_image (abses_inclusion F) (abses_projection F)
                      (isexact_abses _ _) _ k') as a.
        strip_truncations; destruct a as [a r].
        refine (tr (a; ap (ab_cokernel_map _) r @ _)).
        apply qglue; unfold qrel, coset.
        refine (tr (b; _)); group_paths (abgroup_op F) (abgroup_unit F) (abgroup_inv F).
  Defined. (* data: a short exact sequence, computed with *)

  (** * 3. It pulls back to [F] *)

  (** The class of [pr1 (p⁻¹ (a, b))] is that of [i a]. *)
  Lemma abses_pullback_trivial_preimage_class (a : A) (b : B)
    : ab_cokernel_map t (grp_pullback_pr1 (abses_projection F) (abses_inclusion E)
                           ((p.1)^-1 (a, b)))
      = abses_pullback_trivial_preimage_inclusion a.
  Proof.
    (** [(a, b) = (a, 0) + (0, b)], and [(0, b)] goes to [t b]. *)
    refine (ap (fun y => ab_cokernel_map _ (grp_pullback_pr1 (abses_projection F)
                                              (abses_inclusion E) ((p.1)^-1 y)))
              (path_prod' (monoid_unit_r a)^ (monoid_unit_l b)^
               : (a, b) = abgroup_op (abses_split B A) (a, abgroup_unit B) (abgroup_unit A, b))
            @ _).
    refine (ap (fun y => ab_cokernel_map _ (grp_pullback_pr1 (abses_projection F)
                                              (abses_inclusion E) y))
              (grouphom_op (abgroup_iso_inverse p.1) _ _) @ _).
    refine (ap (ab_cokernel_map _)
              (grouphom_op (grp_pullback_pr1 (abses_projection F) (abses_inclusion E)) _ _) @ _).
    refine (grouphom_op (ab_cokernel_map _) _ _ @ _).
    refine (ap011 (abgroup_op _)
              (ap (fun y => ab_cokernel_map _ (grp_pullback_pr1 (abses_projection F)
                                                 (abses_inclusion E) y))
                 (fst (p^$).2 a))
              (qclass_normal (IsNormalSubgroup0 := isnormal_abelian _) _ _ (image_in _ b)) @ _).
    exact (monoid_unit_r _).
  Qed.

  (** [F -> F / B], over [E]'s projection. *)
  Definition abses_pullback_inclusion0_map `{Univalence}
    : AbSESMorphism F abses_pullback_trivial_preimage
    := Build_AbSESMorphism (E := F) (F := abses_pullback_trivial_preimage) idmap
         (ab_cokernel_map t) (abses_projection E) (fun _ => idpath) (fun _ => idpath).

  (** Its first component is the identity, so [F] is the pullback. *)
  Definition abses_pullback_trivial_preimage_pullback' `{Univalence}
    : F $-> abses_pullback (abses_projection E) abses_pullback_trivial_preimage
    := abses_pullback_component1_id' abses_pullback_inclusion0_map (fun _ => idpath).

End Preimage.

Example abses_pullback_trivial_preimage_projection_class `{Univalence} {A B C : AbGroup}
  (E : AbSES C B) (F : AbSES E A) (p : abses_pullback (abses_inclusion E) F $-> abses_split B A)
  (f : F)
  : abses_projection (abses_pullback_trivial_preimage E F p) (ab_cokernel_map _ f)
    = abses_projection E (abses_projection F f)
  := idpath.

Example abses_pullback_inclusion0_map_component2 `{Univalence} {A B C : AbGroup}
  (E : AbSES C B) (F : AbSES E A) (p : abses_pullback (abses_inclusion E) F $-> abses_split B A)
  (f : F)
  : component2 (abses_pullback_inclusion0_map E F p) f = ab_cokernel_map _ f
  := idpath.
