(** The first isomorphism theorem. For a homomorphism [f : A -> B] the
    map [A / ker f -> B], [[x] ↦ f x], is a well-defined homomorphism
    and is injective, since [f x = f y] puts [x⁻¹ · y] in the kernel.
    Its corestriction to the image of [f] is an equivalence of groups
    [A / ker f ≃ im f], and when [f] is surjective the map itself is an
    equivalence [A / ker f ≃ B]. The quotient need not be effective
    here: injectivity is proved by gluing classes, not by separating
    them, so no Univalence is used; function extensionality makes the
    injectivity statement a proposition on the quotient.

    Re-proved from Coq-HoTT Algebra.Groups.QuotientGroup
    ([grp_image_quotient], [isequiv_grp_image_quotient], [grp_first_iso]),
    with the surjective form from Classes.theory.ua_first_isomorphism
    ([isomorphic_first_isomorphism_surjection], stated there for an
    algebra over any signature under Univalence; here its group case,
    under Funext), onto the Quince tower:
    the quotient by the coset relation of the kernel, the image as a
    subgroup predicate.

    Contents:
    1. The induced map and its injectivity
    2. The theorem for surjective homomorphisms
    3. The theorem onto the image

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.QuotientGroup,
    Classes.theory.ua_first_isomorphism; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 687 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup QuotientGroup.

Section FirstIsomorphism.

  Context `{Funext} {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom opA opB f}.

  Local Notation K := (kernel (eB := eB) f).
  Local Notation Q := (quotient (op := opA) (inv := invA) K).
  Local Notation cls := (qclass (op := opA) (inv := invA) K).
  Local Notation I := (subgroup_carrier (image f)).

  (** * 1. The induced map and its injectivity *)

  Definition first_iso_map : Q -> B := quotient_rec K f (fun _ p => p).

  Example first_iso_map_class (x : A) : first_iso_map (cls x) = f x := idpath.

  Global Instance isgrouphom_first_iso_map : IsGroupHom (qmul K) opB first_iso_map := _.

  Global Instance isinjective_first_iso_map : IsInjective first_iso_map.
  Proof.
    hnf. srapply Quotient_ind2_hprop. intros x y p. apply qglue.
    change (f (opA (invA x) y) = eB).
    refine (grouphom_op f _ _ @ ap (fun w => opB w (f y)) (grouphom_inv f x) @ _).
    exact (ap (fun w => opB (invB w) (f y)) p @ group_inv_l (f y)).
  Qed.

  (** * 2. The theorem for surjective homomorphisms *)

  Theorem first_isomorphism_surj (surj : IsSurjection f) : IsEquiv first_iso_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intro b.
      pose proof (@center (merely (hfiber f b)) (surj b)) as h. strip_truncations.
      exact (tr (cls h.1; h.2)).
    - apply isembedding_isinj_hset. exact _.
  Qed.

  (** * 3. The theorem onto the image *)

  Definition corestrict (x : A) : I := (f x; image_in f x).

  Example corestrict_pr1 (x : A) : (corestrict x).1 = f x := idpath.

  Global Instance isgrouphom_corestrict
    : IsGroupHom opA (subgroup_mul (op := opB) (e := eB) (inv := invB) (image f)) corestrict
    := Build_IsGroupHom _ _ _ _ corestrict
         (fun x y => path_sigma_hprop (corestrict (opA x y)) (_; _) (grouphom_op f x y)).

  Definition first_iso_image : Q -> I
    := quotient_rec K corestrict (fun x p => path_sigma_hprop (corestrict x) (_; _) p).

  Example first_iso_image_class (x : A) : (first_iso_image (cls x)).1 = f x := idpath.

  Lemma first_iso_image_pr1 (q : Q) : (first_iso_image q).1 = first_iso_map q.
  Proof. revert q. srapply Quotient_ind_hprop. intro x. reflexivity. Qed.

  Theorem first_isomorphism : IsEquiv first_iso_image.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intros [y im]. strip_truncations. destruct im as [x p].
      exact (tr (cls x; path_sigma_hprop (corestrict x) (_; _) p)).
    - apply isembedding_isinj_hset. intros q q' p.
      apply (injective first_iso_map).
      exact ((first_iso_image_pr1 q)^ @ ap pr1 p @ first_iso_image_pr1 q').
  Qed.

  Definition first_isomorphism_equiv : Q <~> I := Build_Equiv _ _ first_iso_image first_isomorphism.

End FirstIsomorphism.
