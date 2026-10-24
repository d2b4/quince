(** The first isomorphism theorem of universal algebra. For a
    homomorphism [f] from [A] to [B], the class of [x] in the quotient
    of [A] by the kernel of [f] goes to [f x] in the image of [f]; the
    map is well defined because related elements have equal images. It
    is a homomorphism, since on classes of representatives the
    operations of the quotient and of the image are those of [A] and
    [B]; injective, since equal images make elements related; and
    surjective, since an element of the image merely comes from one of
    [A]. So the quotient by the kernel is isomorphic to the image. When
    [f] is surjective the image is all of [B], and the quotient is
    isomorphic to [B]; when [f] is injective the kernel is equality,
    and [A] is isomorphic to the image.

    Re-proved from Coq-HoTT Classes.theory.ua_first_isomorphism
    ([def_first_isomorphism], [is_homomorphism_first_isomorphism],
    [hom_first_isomorphism], [embedding_first_isomorphism],
    [surjection_first_isomorphism], [is_isomorphism_first_isomorphism],
    [hom_first_isomorphism_surjection],
    [isomorphic_first_isomorphism_surjection],
    [hom_first_isomorphism_inj], [isomorphic_first_isomorphism_inj];
    the module names no author), for the uncurried finite arities of
    [UAlgebra]. The isomorphisms are stated as [IsUAIso] under Funext;
    the paths of algebras under Univalence ([id_first_isomorphism]) are
    left out, and injectivity on the quotient uses [qglue] directly, so
    no step needs Univalence.

    Contents:
    1. The map from the quotient by the kernel to the image
    2. The first isomorphism theorem
    3. Surjective and injective homomorphisms

    Layer: Algebra.
    Dependencies: UAlgebra, UAHom, UACongruence, UAQuotient,
    UASubalgebra; HoTT Basics, Types, Truncations, Universes.HSet,
    Hierarchy/FinSets, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Truncations.Connectedness Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import FinQuotient UAlgebra UAHom UACongruence UAQuotient
  UASubalgebra.

Section FirstIsomorphism.

  Context `{Funext} {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s)
    `{!IsUAHom f}.

  Local Notation Q := (quotient_algebra A (cong_ker f)).

  Local Notation I := (subalgebra B (in_image f)).

  (** * 1. The map from the quotient by the kernel to the image *)

  Definition first_iso_map (s : ua_sort σ) : Q s -> I s
    := Quotient_rec (cong_ker f s) (I s) (fun x => (f s x; tr (x; idpath)))
         (fun x y p => path_sigma_hprop (f s x; _) (f s y; _) p).

  Example first_iso_map_class (s : ua_sort σ) (x : A s)
    : (first_iso_map s (qa_class (cong_ker f) s x)).1 = f s x := idpath.

  Global Instance isuahom_first_iso_map : IsUAHom first_iso_map.
  Proof.
    intro u. refine (fin_quotient_ind_hprop _ (fun i => cong_ker f (ua_dom u i)) _ _). intro a.
    refine (ap (first_iso_map _) (qa_op_beta A (cong_ker f) u a) @ _).
    apply path_sigma_hprop. exact (oppreserving_hom f u a).
  Qed.

  Definition first_iso_hom : UAHom Q I := Build_UAHom first_iso_map.

  Lemma isinj_first_iso_map (s : ua_sort σ) (x y : Q s)
    : first_iso_map s x = first_iso_map s y -> x = y.
  Proof.
    revert x. refine (Quotient_ind_hprop _ _ _). intro x.
    revert y. refine (Quotient_ind_hprop _ _ _). intros y p.
    apply qglue. exact (ap pr1 p).
  Qed.

  Global Instance issurj_first_iso_map (s : ua_sort σ) : IsSurjection (first_iso_map s).
  Proof.
    apply BuildIsSurjection. intros [y m]. refine (Trunc_rec _ m). intros [x p].
    apply tr. exists (qa_class (cong_ker f) s x). by apply path_sigma_hprop.
  Qed.

  (** * 2. The first isomorphism theorem *)

  Theorem first_isomorphism : IsUAIso first_iso_map.
  Proof.
    constructor; [exact _ |]. intro s. apply isequiv_surj_emb; [exact _ |].
    apply isembedding_isinj_hset. intros x y. exact (isinj_first_iso_map s x y).
  Qed.

  (** * 3. Surjective and injective homomorphisms *)

  Definition first_iso_surj_map (s : ua_sort σ) : Q s -> B s
    := sub_inc (in_image f) s o first_iso_map s.

  Theorem first_isomorphism_surj (S : forall s, IsSurjection (f s)) : IsUAIso first_iso_surj_map.
  Proof.
    pose proof first_isomorphism.
    pose proof (isuaiso_sub_inc B (in_image f) (fun s y => center _ (S s y))).
    exact (isuaiso_compose (fun s => sub_inc (in_image f) s) first_iso_map).
  Qed.

  Definition first_iso_inj_map (s : ua_sort σ) : A s -> I s
    := first_iso_map s o qa_class (cong_ker f) s.

  Example first_iso_inj_map_value (s : ua_sort σ) (x : A s)
    : (first_iso_inj_map s x).1 = f s x := idpath.

  Theorem first_isomorphism_inj (inj : forall s x y, f s x = f s y -> x = y)
    : IsUAIso first_iso_inj_map.
  Proof.
    pose proof first_isomorphism.
    assert (IsUAIso (qa_class (A := A) (cong_ker f))).
    { constructor; [exact _ |]. exact (isequiv_qa_class A (cong_ker f) inj). }
    exact (isuaiso_compose first_iso_map (qa_class (cong_ker f))).
  Qed.

End FirstIsomorphism.
