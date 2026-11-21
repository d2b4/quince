(** Exact pairs. In an abelian precategory, [f : x -> y] and
    [g : y -> z] are exact at [y] when [f · g = 0] and the factorisation
    of [f] through the kernel of [g] is epi: the image of [f] fills the
    kernel. Then every [b : d -> y] with [b · g = 0] has a cover along
    [f], an epi [E : Y -> d] and a lift [a] with [a · f = E · b],
    pulled back from the epi onto the kernel; conversely, covers of the
    kernel arrow make the factorisation epi. At the ends of a sequence,
    [0 -> x -> y] is exact exactly when the map is monic and
    [x -> y -> 0] exactly when it is epi, and a kernel arrow is exact
    with its morphism.

    Translated from UniMath CategoryTheory.ShortExactSequences
    ([isExact], [isExactisMonic], [isExactisEpi],
    [make_ShortShortExact_isKernel]) and CategoryTheory.PseudoElements
    ([PEq_isExact]); the modules name no author; into the Coq-HoTT
    foundation. UniMath's exactness asks that the image of [f], the
    kernel of its cokernel, be a kernel of [g]; here the factorisation
    through the kernel of [g] is epi, the formulation that needs no
    image, and covers stand in for the pseudo-elements of
    [PEq_isExact]. UniMath proves only that a monic, or an epi, is
    exact at the end of a sequence; the converses are added here.

    Contents:
    1. Exact pairs
    2. Exactness by covers
    3. The ends of a sequence; kernels

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.ShortExactSequences,
    PseudoElements; commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1678
    upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category ZeroObject MonicEpi Kernel Preadditive
  PreadditiveKernel Additive Abelian AbelianPullback.

(** * 1. Exact pairs *)

Section Exact.

  Context (A : Abelian) {x y z : A} (f : hom x y) (g : hom y z).

  Local Notation Z := (ad_zero A).
  Local Notation K := (ab_ker A g).

  Record IsExact := {
    exact_zero : cat_comp f g = zero_arrow Z x z ;
    exact_epi : IsEpi (ker_in K f exact_zero) }.

  (** * 2. Exactness by covers *)

  Definition exact_cover (E : IsExact) {d : A} (b : hom d y) (p : cat_comp b g = zero_arrow Z d z)
    : Cover f b.
  Proof.
    pose (C := epi_cover A _ (exact_epi E) (ker_in K b p)).
    refine {| cover_ob := cover_ob C ; cover_epi := cover_epi C ; cover_lift := cover_lift C ;
              cover_isepi := cover_isepi C ; cover_comm := _ |}.
    refine (ap (cat_comp _) (ker_beta K f (exact_zero E))^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (cover_comm C) @ assoc' _ _ _ @ ap (cat_comp _) (ker_beta K b p)).
  Defined. (* data: its value is computed with *)

  Example exact_cover_epi (E : IsExact) {d : A} (b : hom d y) (p : cat_comp b g = zero_arrow Z d z)
    : cover_epi (exact_cover E b p) = pb_pr2 A (ker_in K f (exact_zero E)) (ker_in K b p) := idpath.

  Theorem exact_of_covers (p : cat_comp f g = zero_arrow Z x z)
    (H : forall (d : A) (b : hom d y), cat_comp b g = zero_arrow Z d z -> Cover f b) : IsExact.
  Proof.
    refine {| exact_zero := p ; exact_epi := _ |}. apply isepi_cover_id.
    pose (C := H _ (ker_arrow K) (ker_comp K)).
    refine {| cover_ob := cover_ob C ; cover_epi := cover_epi C ; cover_lift := cover_lift C ;
              cover_isepi := cover_isepi C ; cover_comm := _ |}.
    apply (ismonic_ker_arrow _ _ K).
    refine (assoc' _ _ _ @ ap (cat_comp _) (ker_beta K f p) @ cover_comm C @ _).
    exact (ap (fun w => cat_comp w _) (id_right _))^.
  Qed.

End Exact.

Arguments exact_zero {A x y z f g} _.
Arguments exact_epi {A x y z f g} _.
Arguments exact_cover {A x y z f g} E {d} b p.

(** * 3. The ends of a sequence; kernels *)

Section Ends.

  Context (A : Abelian) {x y : A}.

  Local Notation Z := (ad_zero A).

  Theorem ismonic_exact (g : hom x y) : IsMonic g <-> IsExact A (zero_from Z x) g.
  Proof.
    split.
    - intro m. apply exact_of_covers; [exact (zero_from_unique Z _ _) |]. intros d b p.
      exact {| cover_ob := d ; cover_epi := cat_id d ; cover_lift := zero_to Z d ;
               cover_isepi := isepi_id d ;
               cover_comm := (m _ _ _ (p @ (zero_arrow_comp_l Z g)^))^ @ (id_left b)^ |}.
    - intro E. apply (snd (ismonic_vanish (padd := pa_add A) (pzero := pa_zero A) (pneg := pa_neg A) g)).
      intros d b p. pose (C := exact_cover E b (p @ (zero_arrow_unit Z d y)^)).
      apply (fst (isepi_vanish (padd := pa_add A) (pzero := pa_zero A) (pneg := pa_neg A) _)
               (cover_isepi C)).
      exact ((cover_comm C)^ @ zero_arrow_eq Z _ _ @ zero_arrow_unit Z _ _).
  Qed.

  Theorem isepi_exact (f : hom x y) : IsEpi f <-> IsExact A f (zero_to Z y).
  Proof.
    split.
    - intro e. apply exact_of_covers; [exact (zero_to_unique Z _ _) |]. intros d b _.
      exact (epi_cover A f e b).
    - intro E. apply isepi_cover_id. exact (exact_cover E (cat_id y) (zero_to_unique Z _ _)).
  Qed.

  Definition exact_kernel {z : A} (g : hom y z) : IsExact A (ker_arrow (ab_ker A g)) g.
  Proof.
    refine {| exact_zero := ker_comp _ ; exact_epi := _ |}.
    rewrite ker_in_arrow. exact (isepi_id _).
  Defined. (* data: its value is computed with *)

  Example exact_kernel_zero {z : A} (g : hom y z) : exact_zero (exact_kernel g) = ker_comp _
    := idpath.

End Ends.
