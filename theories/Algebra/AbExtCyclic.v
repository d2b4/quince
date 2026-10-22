(** [Ext(Z/n, A) ≅ A/n]. For a non-zero integer [n], multiplication
    by [n] embeds the integers in themselves, with cokernel the cyclic
    group [Z/n]; this is a short exact sequence [Z -> Z -> Z/n]. Its
    six-term sequence with coefficients in [A], read through
    [Hom(Z, A) ≅ A], begins [A -> A -> Ext(Z/n, A) -> Ext(Z, A)], the
    first map multiplication by [n] and the second pushing the sequence
    out along [k ↦ a ^ k]. [Ext(Z, A)] is trivial, the integers being
    projective, so the second map is surjective, and its kernel is the
    image of the first: [Ext(Z/n, A)] is the cokernel [A/n] of
    multiplication by [n].

    Re-proved from Coq-HoTT Algebra.AbSES.SixTerm ([cyclic'],
    [isexact_ext_cyclic_ab_iii], [ext_cyclic_exact], [ext_cyclic_ab]).
    Differences: [n] is a non-zero integer, and the embedding
    [Z -> Z] is proved from it, where Coq-HoTT takes [n : nat] and
    assumes [IsEmbedding (Z1_mul_nat n)]; the cyclic group [ab_cyclic n]
    is the cokernel of multiplication by [n], Cyclic's [cyclic n] by
    the image of [k ↦ n k] instead of the multiples [k n], the two
    subgroups agreeing by [image_int_mul_by_iff]; exactness is moved
    across [Hom(Z, A) ≅ A] at each element, by IntPower's [pow_unique]
    and Cyclic's [pow_mul], where Coq-HoTT uses [moveL_isexact_equiv]
    and [isexact_equiv_fiber] on pointed maps; no universe is named.

    Contents:
    1. The sequence [Z -> Z -> Z/n]
    2. Exactness of [A -> A -> Ext(Z/n, A)]
    3. [Ext(Z/n, A) ≅ A/n]

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, KernelImage, GroupExact,
    IdealGenerated, AbGroupPath, IntPower, Cyclic, AbSES, AbSESKernel,
    AbSESPushout, AbExt, AbSESSixTerm, AbSESSixTermExt, AbIntHom; Numbers Int;
    Hierarchy Operations, Notations, Monoid, Group, AlgebraStructures;
    HoTT Basics, Types, Truncations.Core, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom AbHom KernelImage GroupExact IdealGenerated
  AbGroupPath IntPower Cyclic AbSES AbSESKernel AbSESPushout AbExt AbSESSixTerm AbSESSixTermExt
  AbIntHom.

(** * 1. The sequence [Z -> Z -> Z/n] *)

Global Instance isembedding_int_mul_by (n : Int) (nz : n <> zero) : IsEmbedding (int_mul_by n)
  := HSet.isembedding_isinj_hset _ (isinj_int_mul_by n nz).

(** [Z/n], as the cokernel of multiplication by [n]. *)
Definition ab_cyclic (n : Int) : AbGroup
  := ab_cokernel (A := ab_int) (E := ab_int) (int_mul_by n).

(** Its subgroup is Cyclic's multiples of [n]. *)
Lemma image_int_mul_by_iff (n x : Int)
  : image (int_mul_by n) x <-> multiples_of n x.
Proof.
  split; apply Trunc_functor; intros [k p];
    exact (k; int_mul_comm _ _ @ p).
Qed.

Definition abses_cyclic `{Univalence} (n : Int) (nz : n <> zero) : AbSES (ab_cyclic n) ab_int
  := abses_from_inclusion (A := ab_int) (E := ab_int) (int_mul_by n)
       (IsEmbedding0 := isembedding_int_mul_by n nz).

Example abses_cyclic_inclusion `{Univalence} (n : Int) (nz : n <> zero) (k : Int)
  : abses_inclusion (abses_cyclic n nz) k = int_mul n k
  := idpath.

Section ExtCyclic.

  Context `{Univalence} (n : Int) (nz : n <> zero) {A : AbGroup}.

  Local Notation E := (abses_cyclic n nz).

  (** * 2. Exactness of [A -> A -> Ext(Z/n, A)] *)

  (** [a ↦] the pushout of [Z -> Z -> Z/n] along [k ↦ a ^ k]. *)
  Definition ext_cyclic_map (a : A) : abext (ab_cyclic n) A
    := abses_pushout_ext E (int_hom_pow A a).

  Global Instance isgrouphom_ext_cyclic_map
    : IsGroupHom (abgroup_op A) abext_op ext_cyclic_map
    := isgrouphom_compose (abgroup_iso_inverse (ab_int_hom_iso A)) (abses_pushout_ext E).

  (** Precomposing [k ↦ a ^ k] with multiplication by [n] is
      [k ↦ (a ^ n) ^ k]. *)
  Lemma int_hom_pow_mul (a : A)
    : hom_precompose (opB := abgroup_op A) (int_mul_by n) (int_hom_pow A a)
      = int_hom_pow A (ab_mul n a).
  Proof. apply path_hom. intro k. exact (pow_mul a n k). Qed.

  Theorem isexact_ext_cyclic
    : IsGroupExact (eC := abext_zero (ab_cyclic n) A) (ab_mul n) ext_cyclic_map.
  Proof.
    pose proof (isexact_ext_contra_sixterm_iii (G := A) E) as ex.
    snapply Build_IsGroupExact.
    - intro a. unfold ext_cyclic_map.
      refine (ap (abses_pushout_ext E) (int_hom_pow_mul a)^ @ _).
      exact (exact_complex _ _ ex _).
    - intros a q.
      refine (Trunc_functor (-1) _ (exact_kernel_image _ _ ex _ q)).
      intros [f p]. exists (f.1 1%int).
      refine ((pow_unique (f.1 1%int) f.1 (IsGroupHom0 := f.2) idpath n)^ @ _).
      refine (ap f.1 (int_mul_1_r n)^ @ _).
      exact (ap10 (ap pr1 p) 1%int @ pow_one a).
  Qed.

  (** [Ext(Z, A)] is trivial, so every class of [Ext(Z/n, A)] comes
      from [A]. *)
  Global Instance issurj_ext_cyclic_map : IsSurjection ext_cyclic_map.
  Proof.
    apply BuildIsSurjection. intro x.
    pose proof (isexact_ext_contra_sixterm_iv (G := A) E) as ex.
    refine (Trunc_functor (-1) _
              (exact_kernel_image _ _ ex x (@path_contr _ (contr_abext_int A) _ _))).
    intros [g p]. exists (g.1 1%int).
    exact (ap (abses_pushout_ext E) (int_hom_pow_eval A g) @ p).
  Qed.

  (** * 3. [Ext(Z/n, A) ≅ A/n] *)

  Theorem ext_cyclic_ab
    : AbGroupIso (ab_cokernel (ab_mul (A := A) n)) (ab_ext (ab_cyclic n) A).
  Proof.
    exact (abses_cokernel_iso (B := ab_ext (ab_cyclic n) A) (ab_mul n) ext_cyclic_map
             isexact_ext_cyclic).
  Defined. (* data: an isomorphism, computed with *)

End ExtCyclic.

Example ext_cyclic_map_apply `{Univalence} (n : Int) (nz : n <> zero) {A : AbGroup} (a : A)
  : ext_cyclic_map n nz a = tr (abses_pushout (int_hom_pow A a).1 (abses_cyclic n nz))
  := idpath.

Example ext_cyclic_ab_class `{Univalence} (n : Int) (nz : n <> zero) {A : AbGroup} (a : A)
  : ext_cyclic_ab n nz (ab_cokernel_map (ab_mul n) a) = ext_cyclic_map n nz a
  := idpath.
