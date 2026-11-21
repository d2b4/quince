(** A split projection splits through its kernel. If the projection
    [p] of a sequence [A -> E -> B] has a section [s], a homomorphism
    with [p (s b) = b], then [e |-> e - s (p e)] maps [E] into the
    kernel of [p] ([projection_split_to_kernel]); on [A] it is the
    isomorphism [A ≅ ker p] of [AbSESKernel]
    ([projection_split_to_kernel_beta]); and with [p] it gives an
    isomorphism [E ≅ ker p ⊕ B] ([projection_split_iso1]), whose
    inverse is [(k, b) |-> k + s b].

    Re-proved from Coq-HoTT Algebra.AbSES.Core
    ([projection_split_to_kernel], [projection_split_to_kernel_beta],
    [projection_split_iso1]). Coq-HoTT composes [projection_split_iso1]
    with [A ≅ ker p] to get its [projection_split_iso : E ≅ A ⊕ B];
    [AbSESSplit] builds that one directly, by the short five lemma.
    Differences: the kernel is [AbSESKernel]'s [ab_kernel], a subgroup
    of [E] as an abelian group, and its inclusion is the first
    projection; the composite on [A] is compared with
    [abses_kernel_iso], Coq-HoTT's [grp_cxfib].

    Contents:
    1. The map to the kernel
    2. The isomorphism [E ≅ ker p ⊕ B]

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Core
    (`projection_split_to_kernel`, `projection_split_to_kernel_beta`,
    `projection_split_iso1`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    51 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage AbHom Biproduct AbGroupPath
  AbSES AbSESKernel.

(** * 1. The map to the kernel *)

Section SplitKernel.

  Context {B A : AbGroup} (E : AbSES B A) (s : B -> E)
    `{!IsGroupHom (abgroup_op B) (abgroup_op E) s}
    (h : forall b, abses_projection E (s b) = b).

  Local Notation p := (abses_projection E).
  Local Notation K := (ab_kernel (abses_projection E)).

  (** [e - s (p e)], as a map of [E] to itself. *)
  Definition projection_split_diff (e : E) : E
    := abgroup_op E e (abgroup_inv E (s (p e))).

  Global Instance isgrouphom_projection_split_diff
    : IsGroupHom (abgroup_op E) (abgroup_op E) projection_split_diff.
  Proof.
    exact (isgrouphom_pointwise_op idmap (fun e => abgroup_inv E (s (p e)))
             (hf := isgrouphom_id _)
             (hg := isgrouphom_compose (fun e => s (p e)) (abgroup_inv E)
                      (IsGroupHom1 := isgrouphom_abgroup_neg))).
  Qed.

  Lemma kernel_projection_split_diff (e : E) : p (projection_split_diff e) = abgroup_unit B.
  Proof.
    unfold projection_split_diff.
    refine (grouphom_op p _ _ @ _).
    refine (ap (abgroup_op B (p e)) (grouphom_inv p _ @ ap (abgroup_inv B) (h (p e))) @ _).
    exact (group_inv_r _).
  Qed.

  (** The map [E -> ker p]. *)
  Definition projection_split_to_kernel (e : E) : K
    := (projection_split_diff e; kernel_projection_split_diff e).

  Global Instance isgrouphom_projection_split_to_kernel
    : IsGroupHom (abgroup_op E) (abgroup_op K) projection_split_to_kernel.
  Proof.
    constructor; intros x y. apply path_sigma_hprop. exact (grouphom_op projection_split_diff x y).
  Qed.

  (** On [A] it is the isomorphism [A ≅ ker p]. *)
  Lemma projection_split_to_kernel_beta (a : A)
    : projection_split_to_kernel (abses_inclusion E a)
      = abses_kernel_iso (abses_inclusion E) p (isexact_abses _ _) a.
  Proof.
    apply path_sigma_hprop; cbn. unfold projection_split_diff.
    refine (ap (fun b => abgroup_op E _ (abgroup_inv E (s b))) (iscomplex_abses E a) @ _).
    refine (ap (fun x => abgroup_op E _ (abgroup_inv E x)) (grouphom_unit s) @ _).
    refine (ap (abgroup_op E _) group_inv_unit @ _).
    exact (monoid_unit_r _).
  Qed.

  (** * 2. The isomorphism [E ≅ ker p ⊕ B] *)

  Local Notation biprod := (ab_biprod (opA := abgroup_op K) (eA := abgroup_unit K)
    (invA := abgroup_inv K) (opB := abgroup_op B) (eB := abgroup_unit B)
    (invB := abgroup_inv B)).

  (** [(k, b) |-> k + s b]. *)
  Definition projection_split_iso1_inv (x : biprod) : E
    := abgroup_op E (fst x).1 (s (snd x)).

  Definition projection_split_iso1 : AbGroupIso E biprod.
  Proof.
    snrefine (equiv_adjointify (fun e => (projection_split_to_kernel e, p e))
                projection_split_iso1_inv _ _; _).
    - intros [[k q] b]; unfold projection_split_iso1_inv; cbn.
      assert (r : p (abgroup_op E k (s b)) = b).
      { refine (grouphom_op p _ _ @ _). refine (ap011 (abgroup_op B) q (h b) @ _).
        exact (monoid_unit_l b). }
      apply path_prod'; [|exact r].
      apply path_sigma_hprop; cbn. unfold projection_split_diff. rewrite r.
      exact ((sg_assoc _ _ _)^ @ ap (abgroup_op E k) (group_inv_r _) @ monoid_unit_r k).
    - intro e; unfold projection_split_iso1_inv, projection_split_diff; cbn.
      exact ((sg_assoc _ _ _)^ @ ap (abgroup_op E e) (group_inv_l _) @ monoid_unit_r e).
    - exact (isgrouphom_biprod_corec _ _).
  Defined. (* data: an isomorphism, computed with *)

End SplitKernel.

Example projection_split_diff_apply {B A : AbGroup} (E : AbSES B A) (s : B -> E) (e : E)
  : projection_split_diff E s e
    = abgroup_op E e (abgroup_inv E (s (abses_projection E e)))
  := idpath.

Example projection_split_to_kernel_apply {B A : AbGroup} (E : AbSES B A) (s : B -> E)
  `{!IsGroupHom (abgroup_op B) (abgroup_op E) s} (h : forall b, abses_projection E (s b) = b)
  (e : E)
  : (projection_split_to_kernel E s h e).1 = projection_split_diff E s e
  := idpath.

Example projection_split_iso1_inv_apply {B A : AbGroup} (E : AbSES B A) (s : B -> E)
  (k : ab_kernel (abses_projection E)) (b : B)
  : projection_split_iso1_inv E s (k, b) = abgroup_op E k.1 (s b)
  := idpath.

Example projection_split_iso1_apply {B A : AbGroup} (E : AbSES B A) (s : B -> E)
  `{!IsGroupHom (abgroup_op B) (abgroup_op E) s} (h : forall b, abses_projection E (s b) = b)
  (e : E)
  : projection_split_iso1 E s h e = (projection_split_to_kernel E s h e, abses_projection E e)
  := idpath.
