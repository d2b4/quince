(** Cokernels, dually to kernels. In a precategory with a zero object,
    a cokernel of [f : a -> b] is an arrow [c : b -> q] with
    [f · c = 0] through which every [h : b -> w] with [f · h = 0]
    factors uniquely. The cokernel arrow is epi; the factorisation
    [coker_out h] satisfies [c · coker_out h = h] and is the only such
    map, and factoring [c] itself gives the identity. Two cokernels of
    the same morphism have isomorphic objects. The zero object, with the
    arrow from [a], is a cokernel of the identity of [a]. A cokernel of
    [f] is a kernel of [f] in the opposite precategory, and each of
    these facts is the kernel's there.

    Translated from UniMath CategoryTheory.Limits.Cokernels
    ([isCokernel], [Cokernel], [CokernelArrow], [CokernelCompZero],
    [CokernelOut], [CokernelCommutes], [CokernelOutsEq],
    [CokernelArrowisEpi], [CokernelEndo_is_identity],
    [are_inverses_from_Cokernel_to_Cokernel],
    [iso_from_Cokernel_to_Cokernel], [CokernelOfIdentity]; the module
    names no author) into the Coq-HoTT foundation; the universal
    property as [Contr] of the factorisations.
    [CokernelEndo_is_identity] is stated for the factorisation of [c]
    itself, as [coker_out_arrow]. [CokernelOutComp], factoring a
    composite, is not ported.

    Contents:
    1. Cokernels and their factorisations
    2. Cokernels as kernels of the opposite
    3. Uniqueness up to isomorphism
    4. The cokernel of the identity

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Cokernels;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 555 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Iso ZeroObject MonicEpi Kernel.

(** * 1. Cokernels and their factorisations *)

Section Cokernel.

  Context {C : PreCategory} (Z : ZeroObject C) {a b : C} (f : hom a b).

  Definition IsCokernel {q : C} (c : hom b q) : Type
    := (cat_comp f c = zero_arrow Z a q)
       * (forall (w : C) (h : hom b w), cat_comp f h = zero_arrow Z a w
            -> Contr {h' : hom q w & cat_comp c h' = h}).

  Record Cokernel := {
    coker_ob : C ;
    coker_arrow : hom b coker_ob ;
    coker_is : IsCokernel coker_arrow }.

  Context (K : Cokernel).

  Definition coker_comp : cat_comp f (coker_arrow K) = zero_arrow Z a (coker_ob K)
    := fst (coker_is K).

  Definition coker_out {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    : hom (coker_ob K) w
    := (@center _ (snd (coker_is K) w h p)).1.

  Example coker_out_unfold {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    : coker_out h p = (@center _ (snd (coker_is K) w h p)).1 := idpath.

End Cokernel.

Arguments coker_ob {C Z a b f} _.
Arguments coker_arrow {C Z a b f} _.
Arguments coker_is {C Z a b f} _.
Arguments coker_comp {C Z a b f} K.
Arguments coker_out {C Z a b f} K {w} h p.

(** * 2. Cokernels as kernels of the opposite *)

Section Opposite.

  Context {C : PreCategory} (Z : ZeroObject C) {a b : C} {f : hom a b}.

  (** A cokernel of [f] is a kernel of [f] in the opposite. *)
  Definition opposite_kernel (K : Cokernel Z f)
    : Kernel (C := opposite C) (opposite_zero Z) (a := b) (b := a) f
    := @Build_Kernel (opposite C) (opposite_zero Z) b a f (coker_ob K) (coker_arrow K) (coker_is K).

  Example opposite_kernel_ob (K : Cokernel Z f) : ker_ob (opposite_kernel K) = coker_ob K
    := idpath.

  Definition opposite_cokernel (K : Kernel Z f)
    : Cokernel (C := opposite C) (opposite_zero Z) (a := b) (b := a) f
    := @Build_Cokernel (opposite C) (opposite_zero Z) b a f (ker_ob K) (ker_arrow K) (ker_is K).

  Example opposite_cokernel_ob (K : Kernel Z f) : coker_ob (opposite_cokernel K) = ker_ob K
    := idpath.

End Opposite.

(** The factorisation laws are those of [Kernel] in the opposite. *)

Section Laws.

  Context {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b} (K : Cokernel Z f).

  Lemma coker_beta {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    : cat_comp (coker_arrow K) (coker_out K h p) = h.
  Proof. exact (ker_beta (opposite_kernel Z K) h p). Qed.

  Lemma coker_unique {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    (h' : hom (coker_ob K) w) : cat_comp (coker_arrow K) h' = h -> h' = coker_out K h p.
  Proof. exact (ker_unique (opposite_kernel Z K) h p h'). Qed.

  Lemma coker_vanish {w : C} (g : hom (coker_ob K) w)
    : cat_comp f (cat_comp (coker_arrow K) g) = zero_arrow Z a w.
  Proof. exact (ker_vanish (opposite_kernel Z K) g). Qed.

  Lemma coker_out_arrow : coker_out K (coker_arrow K) (coker_comp K) = cat_id (coker_ob K).
  Proof. exact (ker_in_arrow (opposite_kernel Z K)). Qed.

End Laws.

Arguments coker_beta {C Z a b f} K {w} h p.
Arguments coker_unique {C Z a b f} K {w} h p h' _.
Arguments coker_vanish {C Z a b f} K {w} g.
Arguments coker_out_arrow {C Z a b f} K.

Theorem isepi_coker_arrow {C : PreCategory} (Z : ZeroObject C) {a b : C} (f : hom a b) (K : Cokernel Z f)
  : IsEpi (coker_arrow K).
Proof. exact (ismonic_ker_arrow (opposite_zero Z) f (opposite_kernel Z K)). Qed.

(** * 3. Uniqueness up to isomorphism *)

Lemma coker_out_comp {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Cokernel Z f)
  : cat_comp (coker_out K (coker_arrow K') (coker_comp K')) (coker_out K' (coker_arrow K) (coker_comp K))
    = cat_id (coker_ob K).
Proof. exact (ker_in_comp (opposite_kernel Z K) (opposite_kernel Z K')). Qed.

Definition iso_cokernel {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Cokernel Z f) : Iso (coker_ob K) (coker_ob K')
  := iso_of_opposite (iso_kernel (opposite_kernel Z K') (opposite_kernel Z K)).

Example iso_cokernel_mor {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Cokernel Z f) : iso_mor (iso_cokernel K K') = coker_out K (coker_arrow K') (coker_comp K')
  := idpath.

(** * 4. The cokernel of the identity *)

Definition cokernel_id {C : PreCategory} (Z : ZeroObject C) (a : C) : Cokernel Z (cat_id a)
  := let K := kernel_id (C := opposite C) (opposite_zero Z) a in
     @Build_Cokernel C Z a a (cat_id a) (ker_ob K) (ker_arrow K) (ker_is K).

Example cokernel_id_ob {C : PreCategory} (Z : ZeroObject C) (a : C)
  : coker_ob (cokernel_id Z a) = zero_ob Z := idpath.
