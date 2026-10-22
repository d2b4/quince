(** The contravariant six-term sequence of [Hom] and [Ext], at the
    [Ext] groups. For a short exact sequence [A -> E -> B] and a
    coefficient group [G], the sequence
    [Hom(A, G) -> Ext(B, G) -> Ext(E, G) -> Ext(A, G)], pushing [E] out
    and then pulling back along [E]'s projection and its inclusion, is
    exact at [Ext(B, G)] and at [Ext(E, G)]; with [AbSESSixTerm] the
    whole six-term sequence
    [0 -> Hom(B, G) -> Hom(E, G) -> Hom(A, G) -> Ext(B, G) -> Ext(E, G)
    -> Ext(A, G)] is exact. At [Ext(B, G)], a sequence [F] whose
    pullback to [E] splits receives a morphism from [E] over the
    identity of [B], so it is the pushout of [E] along that morphism's
    first component. At [Ext(E, G)] exactness is [AbSESPullbackExact]'s
    fibre sequence, truncated.

    Re-proved from Coq-HoTT Algebra.AbSES.SixTerm
    ([isexact_ext_contra_sixterm_iv_mor],
    [isexact_ext_contra_sixterm_iv], [isexact_ext_contra_sixterm_v]).
    Differences: exactness is GroupExact's [IsGroupExact] of
    homomorphisms, upstream's [IsExact (Tr (-1))] of pointed maps;
    the morphism [E -> F] is built from a section of the pullback's
    projection, where Coq-HoTT reads it off a path to the split
    sequence; the pullback of a pushout along the projection splits by
    the section [e ↦ (inr e, e)], where Coq-HoTT reorders pushout and
    pullback and uses that pushouts of the split sequence split.

    Contents:
    1. Exactness at [Ext(B, G)]
    2. Exactness at [Ext(E, G)]

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, KernelImage, GroupExact, Subgroup,
    AbGroupPath, GroupPullback, AbSES, AbSESPathData, AbSESMorphism, AbSESKernel,
    AbSESPullback, AbSESPullbackFunctor, AbSESPullbackComplex,
    AbSESPullbackExact, AbSESPushout, AbExt; Hierarchy Operations,
    Notations, Monoid, Group, AlgebraStructures; HoTT Basics, Types,
    Truncations.Core, Truncations.SeparatedTrunc, Pointed.Core,
    Homotopy.ExactSequence, Modalities.Identity.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.SeparatedTrunc Pointed.Core
  Homotopy.ExactSequence Modalities.Identity.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom KernelImage GroupExact Subgroup AbGroupPath
  GroupPullback AbSES AbSESPathData AbSESMorphism AbSESKernel AbSESPullback AbSESPullbackFunctor
  AbSESPullbackComplex AbSESPullbackExact AbSESPushout AbExt.

Local Open Scope pointed_scope.

Section SixTermExt.

  Context `{Univalence} {B A G : AbGroup} (E : AbSES B A).

  Local Notation hom X Y := (hom_carrier (opA := abgroup_op X) (opB := abgroup_op Y)).

  (** * 1. Exactness at [Ext(B, G)] *)

  (** Pulling back the pushout of [E] along its own projection splits,
      by [e ↦ (inr e, e)]. *)
  Definition abses_pullback_pushout_section (g : A -> G)
    `{!IsGroupHom (abgroup_op A) (abgroup_op G) g}
    : E -> abses_pullback (abses_projection E) (abses_pushout g E)
    := grp_pullback_corec (abses_projection (abses_pushout g E)) (abses_projection E)
         (abses_pushout_inr g E) idmap (right_square (abses_pushout_morphism E g)).

  Local Instance isgrouphom_abses_pullback_pushout_section (g : A -> G)
    `{!IsGroupHom (abgroup_op A) (abgroup_op G) g}
    : IsGroupHom (abgroup_op E)
        (abgroup_op (abses_pullback (abses_projection E) (abses_pushout g E)))
        (abses_pullback_pushout_section g)
    := isgrouphom_grp_pullback_corec _ _ _ _ _
         (IsGroupHom2 := isgrouphom_component2 _ _ (abses_pushout_morphism E g))
         (IsGroupHom3 := isgrouphom_id _).

  (** A section [s] of the pullback of [F] to [E] gives a morphism
      [E -> F] over the identity of [B]: [pr1 ∘ s] on the middles, and
      on the left the map it induces between the kernels of the
      projections. *)
  Section Morphism.

    Context (F : AbSES B G)
      (s : E -> abses_pullback (abses_projection E) F)
      `{!IsGroupHom (abgroup_op E) (abgroup_op (abses_pullback (abses_projection E) F)) s}
      (hs : forall e, abses_projection (abses_pullback (abses_projection E) F) (s e) = e).

    Local Definition phi : E -> F := fun e => grp_pullback_pr1 _ _ (s e).

    Local Instance isgrouphom_phi : IsGroupHom (abgroup_op E) (abgroup_op F) phi
      := isgrouphom_compose s _.

    Local Definition phi_projection (e : E) : abses_projection F (phi e) = abses_projection E e
      := grp_pullback_commsq _ _ (s e) @ ap (abses_projection E) (hs e).

    Local Definition phi_kernel (a : A) : ab_kernel (abses_projection F)
      := (phi (abses_inclusion E a); phi_projection _ @ iscomplex_abses E a).

    Local Instance isgrouphom_phi_kernel
      : IsGroupHom (abgroup_op A) (abgroup_op (ab_kernel (abses_projection F))) phi_kernel.
    Proof.
      constructor; intros a a'. apply path_sigma_hprop.
      exact (ap phi (grouphom_op _ a a') @ grouphom_op phi _ _).
    Qed.

    Definition abses_sixterm_iv_mor : AbSESMorphism E F.
    Proof.
      pose (iso := abses_kernel_iso (abses_inclusion F) (abses_projection F) (isexact_abses _ _)).
      refine (Build_AbSESMorphism (abgroup_iso_inverse iso o phi_kernel) phi idmap
                (isgrouphom_component1 := isgrouphom_compose phi_kernel (abgroup_iso_inverse iso))
                (isgrouphom_component3 := isgrouphom_id _) _ phi_projection).
      intro a. exact (abses_kernel_iso_inv_beta _ _ _ (phi_kernel a)).
    Defined. (* data: a morphism, read by isexact_ext_contra_sixterm_iv *)

  End Morphism.

  (** [Hom(A, G) -> Ext(B, G) -> Ext(E, G)] is exact. *)
  Theorem isexact_ext_contra_sixterm_iv
    : IsGroupExact (eC := abext_zero E G) (abses_pushout_ext E)
        (ab_ext_pullback (A := G) (abses_projection E)).
  Proof.
    snapply Build_IsGroupExact.
    - intro g. apply iff_ab_ext_trivial_split. apply tr.
      exists (abses_pullback_pushout_section g.1 (IsGroupHom0 := g.2)).
      split; [exact _ | intro e; reflexivity].
    - intros x q; revert x q; refine (Trunc_ind _ _); intros F q.
      pose proof ((iff_ab_ext_trivial_split _)^-1 q) as m; strip_truncations.
      destruct m as [s [hs h]].
      pose (f := abses_sixterm_iv_mor F s h).
      refine (tr ((component1 f; _); _)).
      exact (ap tr (abses_pushout_component3_id f (fun _ => idpath))).
  Qed.

  (** * 2. Exactness at [Ext(E, G)] *)

  (** [Ext(B, G) -> Ext(E, G) -> Ext(A, G)] is exact. *)
  Theorem isexact_ext_contra_sixterm_v
    : IsGroupExact (eC := abext_zero A G) (ab_ext_pullback (A := G) (abses_projection E))
        (ab_ext_pullback (abses_inclusion E)).
  Proof.
    snapply Build_IsGroupExact.
    - refine (Trunc_ind _ _); intro F.
      exact (ap tr (iscomplex_pullback_abses (A := G) E F)).
    - intros x q; revert x q; refine (Trunc_ind _ _); intros F q.
      pose proof ((equiv_path_Tr _ _)^-1 q) as m; strip_truncations.
      destruct (isexact_preimage purely (abses_pullback_pmap (A := G) (abses_projection E))
                  (abses_pullback_pmap (abses_inclusion E)) (X := pabses E G) F m) as [y r].
      exact (tr (tr y; ap tr r)).
  Qed.

End SixTermExt.

Example abses_pullback_pushout_section_pr1 `{Univalence} {B A G : AbGroup} (E : AbSES B A)
  (g : A -> G) `{!IsGroupHom (abgroup_op A) (abgroup_op G) g} (e : E)
  : grp_pullback_pr1 _ _ (abses_pullback_pushout_section E g e) = abses_pushout_inr g E e
  := idpath.

Example abses_sixterm_iv_mor_component2 `{Univalence} {B A G : AbGroup} (E : AbSES B A)
  (F : AbSES B G) (s : E -> abses_pullback (abses_projection E) F)
  `{!IsGroupHom (abgroup_op E) (abgroup_op (abses_pullback (abses_projection E) F)) s}
  (hs : forall e, abses_projection (abses_pullback (abses_projection E) F) (s e) = e) (e : E)
  : component2 (abses_sixterm_iv_mor E F s hs) e = grp_pullback_pr1 _ _ (s e)
  := idpath.
