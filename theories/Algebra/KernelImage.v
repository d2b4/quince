(** Kernels and images of group homomorphisms. The kernel of a
    homomorphism [f] is the family [f x = e], a subgroup because [f]
    preserves the unit, the operation and inverses and the target is a
    set. The image is the family [merely {x & f x = y}], a subgroup by
    the same preservation laws under the truncation. A homomorphism is
    injective exactly when its kernel is trivial: if only the unit is
    sent to the unit, then [f x = f y] gives [f (x · y⁻¹) = e], so
    [x · y⁻¹ = e] and [x = y].

    Re-proved from Coq-HoTT Algebra.Groups.Subgroup ([grp_kernel],
    [isembedding_istrivial_kernel], [istrivial_kernel_isembedding],
    [grp_image], [grp_image_in]) onto the Quince tower: the kernel and image are
    predicates with [IsSubgroup] instances, not bundled subgroups. Upstream
    concludes [IsEmbedding f] and, under Funext, an equivalence of the two
    propositions ([equiv_istrivial_kernel_isembedding]); here it is
    injectivity, the same for a map into a set, and a logical
    equivalence.

    Contents:
    1. The kernel
    2. The image
    3. Injectivity and the kernel

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Subgroup; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1382 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup.

Section KernelImage.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom opA opB f}.

  (** * 1. The kernel *)

  Definition kernel (x : A) : Type := f x = eB.

  Global Instance issubgroup_kernel : IsSubgroup opA eA invA kernel.
  Proof.
    srefine (Build_IsSubgroup A opA eA invA kernel _ (grouphom_unit f) _ _).
    - intros x y px py. unfold kernel in *.
      exact (grouphom_op f x y @ ap011 opB px py @ monoid_unit_l eB).
    - intros x px. unfold kernel in *.
      exact (grouphom_inv f x @ ap invB px @ group_inv_unit).
  Qed.

  Example kernel_unit : kernel eA := grouphom_unit f.

  (** * 2. The image *)

  Definition image (y : B) : Type := merely {x : A & f x = y}.

  Global Instance issubgroup_image : IsSubgroup opB eB invB image.
  Proof.
    srefine (Build_IsSubgroup B opB eB invB image _ (tr (eA; grouphom_unit f)) _ _).
    - intros y y' py py'. unfold image in *. strip_truncations.
      destruct py as [x px], py' as [x' px'].
      exact (tr (opA x x'; grouphom_op f x x' @ ap011 opB px px')).
    - intros y py. unfold image in *. strip_truncations. destruct py as [x px].
      exact (tr (invA x; grouphom_inv f x @ ap invB px)).
  Qed.

  Definition image_in (x : A) : image (f x) := tr (x; idpath).

  Example image_in_unit : image (f eA) := image_in eA.

  (** * 3. Injectivity and the kernel *)

  Theorem injective_kernel_trivial
    : (forall x : A, kernel x -> x = eA) <-> (forall x y : A, f x = f y -> x = y).
  Proof.
    split.
    - intros k x y p.
      assert (q : opA x (invA y) = eA).
      { apply k. unfold kernel.
        refine (grouphom_op f x (invA y) @ ap011 opB p (grouphom_inv f y) @ _).
        exact (group_inv_r (f y)). }
      refine ((group_inv_inv x)^ @ _ @ group_inv_inv y).
      apply ap. symmetry. exact (group_inv_unique x (invA y) q).
    - intros i x p. apply i. exact (p @ (grouphom_unit f)^).
  Qed.

End KernelImage.
