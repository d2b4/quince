(** Short exact sequences of abelian groups from an inclusion and from
    a surjection. An injective homomorphism [i : A -> E] gives the
    sequence [A -> E -> E / im i] ([abses_from_inclusion]), and a
    surjective homomorphism [p : E -> B] the sequence
    [ker p -> E -> B] ([abses_from_surjection]). Conversely, in a
    sequence [A -> E -> B] the group [A] is the kernel of the
    projection ([abses_kernel_iso]), and [B] the cokernel of the
    inclusion ([abses_cokernel_iso]); each needs only the exactness at
    [E] and the injectivity, or the surjectivity, at its own end.
    [abses_cokernel_iso] and [abses_cokernel_iso_inv_beta] assume
    [Funext], as Coq-HoTT's do: injectivity needs only that related
    elements have equal classes, not that the quotient is effective.
    [ab_cokernel] takes an abelian domain, where Coq-HoTT's takes any
    group.

    Re-proved from Coq-HoTT Algebra.AbSES.Core ([abses_from_inclusion],
    [abses_kernel_iso], [abses_kernel_iso_inv_beta],
    [abses_from_surjection], [abses_cokernel_iso],
    [abses_cokernel_iso_inv_beta]), with Algebra.AbGroups.AbelianGroup
    ([ab_kernel], [ab_cokernel]). The
    kernel is the subgroup [GroupExact] reads exactness with, and the
    cokernel the quotient by the image, of [QuotientGroup]; the kernel
    isomorphism is [GroupExact.grp_cxfib].

    Contents:
    1. Kernels and cokernels
    2. The sequence of an inclusion
    3. The sequence of a surjection

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Core
    (`abses_from_inclusion` to the end), with
    HoTT.Algebra.AbGroups.AbelianGroup (`ab_kernel`, `ab_cokernel`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1086 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup KernelImage QuotientGroup
  GroupExact AbGroupPath AbSES.

(** * 1. Kernels and cokernels *)

(** Every subgroup of an abelian group is normal; here, an image. *)
Local Instance isnormal_ab_image {A E : AbGroup} (i : A -> E)
  `{!IsGroupHom (abgroup_op A) (abgroup_op E) i}
  : IsNormalSubgroup (abgroup_op E) (abgroup_unit E) (abgroup_inv E) (image i)
  := isnormal_abelian _.

Section KernelCokernel.

  Context {A E : AbGroup}.

  (** The kernel of [p], as an abelian group. *)
  Definition ab_kernel (p : A -> E) `{!IsGroupHom (abgroup_op A) (abgroup_op E) p} : AbGroup
    := subgroup_abgroup A (kernel (eB := abgroup_unit E) p).

  (** The cokernel of [i], the quotient by its image. *)
  Definition ab_cokernel (i : A -> E) `{!IsGroupHom (abgroup_op A) (abgroup_op E) i}
    : AbGroup
    := quotient_abgroup (image i).

  Definition ab_cokernel_map (i : A -> E) `{!IsGroupHom (abgroup_op A) (abgroup_op E) i}
    : E -> ab_cokernel i
    := qclass (op := abgroup_op E) (inv := abgroup_inv E) _.

End KernelCokernel.

Example ab_kernel_unit {A E : AbGroup} (p : A -> E) `{!IsGroupHom (abgroup_op A) (abgroup_op E) p}
  : (abgroup_unit (ab_kernel p)).1 = abgroup_unit A
  := idpath.

(** * 2. The sequence of an inclusion *)

Section Inclusion.

  Context {A E : AbGroup} (i : A -> E) `{!IsGroupHom (abgroup_op A) (abgroup_op E) i}.

  Global Instance isgrouphom_ab_cokernel_map
    : IsGroupHom (abgroup_op E) (abgroup_op (ab_cokernel i)) (ab_cokernel_map i)
    := isgrouphom_qclass _.

  (** [A -> E -> E / im i]. *)
  Definition abses_from_inclusion `{Univalence} `{!IsEmbedding i}
    : AbSES (ab_cokernel i) A.
  Proof.
    snapply (Build_AbSES E i (ab_cokernel_map i)).
    snapply Build_IsAbSES; [exact _ | exact _ | exact _ | exact (issurj_qclass _) |].
    snapply Build_IsGroupExact.
    - intro a. exact (qclass_normal _ (i a) (image_in i a)).
    - intros e k. exact (fst (kernel_qclass _ e) k).
  Defined. (* data: a short exact sequence, computed with *)

End Inclusion.

(** In a sequence [A -> E -> B], [A] is the kernel of [E -> B]. *)
Section KernelIso.

  Context {A E B : AbGroup} (i : A -> E) (p : E -> B)
    `{!IsGroupHom (abgroup_op A) (abgroup_op E) i} `{!IsGroupHom (abgroup_op E) (abgroup_op B) p}
    `{!IsEmbedding i} (ex : IsGroupExact (eC := abgroup_unit B) i p).

  Definition abses_kernel_iso : AbGroupIso A (ab_kernel p).
  Proof.
    snrefine (Build_Equiv _ _ (grp_cxfib i p (exact_complex i p ex)) _; _).
    - exact (isequiv_grp_cxfib i p (HSet.isinj_embedding i _) ex).
    - constructor; intros x y. apply path_sigma_hprop. exact (grouphom_op i x y).
  Defined. (* data: an isomorphism, computed with *)

  Lemma abses_kernel_iso_inv_beta (x : ab_kernel p)
    : i (abgroup_iso_inverse abses_kernel_iso x) = x.1.
  Proof. exact (grp_cxfib_inverse_beta i p _ ex x). Qed.

End KernelIso.

(** * 3. The sequence of a surjection *)

(** [ker p -> E -> B]. *)
Definition abses_from_surjection {E B : AbGroup} (p : E -> B)
  `{!IsGroupHom (abgroup_op E) (abgroup_op B) p} `{!IsSurjection p}
  : AbSES B (ab_kernel p).
Proof.
  snapply (Build_AbSES E (fun x : ab_kernel p => x.1) p).
  snapply Build_IsAbSES; [exact (isgrouphom_subgroup_incl _) | exact _ | | exact _ |].
  - apply HSet.isembedding_isinj_hset; intros x y q. exact (path_sigma_hprop x y q).
  - snapply Build_IsGroupExact.
    + intros [e k]. exact k.
    + intros e k. exact (tr ((e; k); idpath)).
Defined. (* data: a short exact sequence, computed with *)

(** In a sequence [A -> E -> B], [B] is the cokernel of [A -> E]. *)
Section CokernelIso.

  Context `{Funext} {A E B : AbGroup} (f : A -> E) (g : E -> B)
    `{!IsGroupHom (abgroup_op A) (abgroup_op E) f} `{!IsGroupHom (abgroup_op E) (abgroup_op B) g}
    `{!IsSurjection g} (ex : IsGroupExact (eC := abgroup_unit B) f g).

  Definition abses_cokernel_map : ab_cokernel f -> B.
  Proof.
    refine (quotient_rec (image f) g _).
    intros x k; strip_truncations; destruct k as [a q].
    exact (ap g q^ @ exact_complex f g ex a).
  Defined. (* data: its value is computed with *)

  Definition abses_cokernel_iso : AbGroupIso (ab_cokernel f) B.
  Proof.
    snrefine (Build_Equiv _ _ abses_cokernel_map _; _).
    - apply isequiv_surj_emb.
      + apply BuildIsSurjection; intro b.
        refine (Trunc_functor (-1) _ (center (merely (hfiber g b)))).
        exact (fun r => ((ab_cokernel_map f r.1; r.2) : hfiber abses_cokernel_map b)).
      + apply HSet.isembedding_isinj_hset.
        srapply Quotient_ind2_hprop; intros x y q.
        apply qglue; unfold qrel, coset.
        refine (exact_kernel_image f g ex _ _).
        refine (grouphom_op g _ _ @ _).
        refine (ap (fun z => abgroup_op B z (g y)) (grouphom_inv g x) @ _).
        refine (ap (abgroup_op B _) q^ @ _).
        exact (group_inv_l _).
    - exact (isgrouphom_quotient_rec _ g _).
  Defined. (* data: an isomorphism, computed with *)

  Lemma abses_cokernel_iso_inv_beta (e : E)
    : abgroup_iso_inverse abses_cokernel_iso (g e) = ab_cokernel_map f e.
  Proof. apply moveR_equiv_V. reflexivity. Qed.

End CokernelIso.

Example abses_from_surjection_inclusion {E B : AbGroup} (p : E -> B)
  `{!IsGroupHom (abgroup_op E) (abgroup_op B) p} `{!IsSurjection p} (x : ab_kernel p)
  : abses_inclusion (abses_from_surjection p) x = x.1
  := idpath.

Example abses_kernel_iso_apply {A E B : AbGroup} (i : A -> E) (p : E -> B)
  `{!IsGroupHom (abgroup_op A) (abgroup_op E) i} `{!IsGroupHom (abgroup_op E) (abgroup_op B) p}
  `{!IsEmbedding i} (ex : IsGroupExact (eC := abgroup_unit B) i p) (a : A)
  : (abses_kernel_iso i p ex a).1 = i a
  := idpath.

Example abses_cokernel_map_class `{Funext} {A E B : AbGroup} (f : A -> E) (g : E -> B)
  `{!IsGroupHom (abgroup_op A) (abgroup_op E) f} `{!IsGroupHom (abgroup_op E) (abgroup_op B) g}
  (ex : IsGroupExact (eC := abgroup_unit B) f g) (e : E)
  : abses_cokernel_map f g ex (ab_cokernel_map f e) = g e
  := idpath.
