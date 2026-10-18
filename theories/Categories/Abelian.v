(** Abelian categories. An abelian precategory is an additive one with a
    chosen kernel and cokernel of every morphism, in which every monic
    is a kernel of its cokernel and every epi a cokernel of its kernel.
    A morphism that is both monic and epi is then an isomorphism: its
    cokernel arrow vanishes, so the identity factors through the monic
    as a kernel, and the factorisation is the inverse. The opposite of
    an abelian precategory is abelian, kernels and cokernels exchanging
    roles, and the one-object precategory is abelian.

    Translated from UniMath CategoryTheory.Abelian ([AbelianPreCat],
    [MonicsAreKernels], [EpisAreCokernels], [MonicToKernel],
    [EpiToCokernel], [monic_epi_is_iso], [monic_epi_z_iso],
    [Abelian_opp]; the module names no author) into the Coq-HoTT
    foundation. UniMath asks for a zero object, binary products and
    coproducts, and proves the groups of morphisms separately; here the
    abelian precategory extends the additive one of [Additive], the
    textbook definition, so the groups of morphisms are part of the
    data.

    Contents:
    1. Abelian precategories
    2. Monics as kernels, epis as cokernels
    3. A monic epimorphism is an isomorphism
    4. The opposite; the one-object precategory

    Layer: Categories.
    Dependencies: Category, Iso, ZeroObject, MonicEpi, Kernel, Cokernel,
    Preadditive, DirectSum, Additive; Hierarchy Operations, Notations;
    HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso ZeroObject MonicEpi Kernel Cokernel
  Preadditive DirectSum Additive.

(** * 1. Abelian precategories *)

Record Abelian := {
  ab_add :> Additive ;
  ab_ker : forall (a b : ab_add) (f : hom a b), Kernel (ad_zero ab_add) f ;
  ab_coker : forall (a b : ab_add) (f : hom a b), Cokernel (ad_zero ab_add) f ;
  ab_monic_kernel : forall (a b : ab_add) (f : hom a b),
    IsMonic f -> IsKernel (ad_zero ab_add) (coker_arrow (ab_coker a b f)) f ;
  ab_epi_cokernel : forall (a b : ab_add) (f : hom a b),
    IsEpi f -> IsCokernel (ad_zero ab_add) (ker_arrow (ab_ker a b f)) f }.

Arguments ab_ker _ {a b} f.
Arguments ab_coker _ {a b} f.
Arguments ab_monic_kernel _ {a b} f _.
Arguments ab_epi_cokernel _ {a b} f _.

Section Abelian.

  Context (A : Abelian).

  Local Notation Z := (ad_zero A).

  (** * 2. Monics as kernels, epis as cokernels *)

  Definition monic_kernel {a b : A} (f : hom a b) (m : IsMonic f)
    : Kernel Z (coker_arrow (ab_coker A f))
    := {| ker_ob := a ; ker_arrow := f ; ker_is := ab_monic_kernel A f m |}.

  Example monic_kernel_arrow {a b : A} (f : hom a b) (m : IsMonic f)
    : ker_arrow (monic_kernel f m) = f := idpath.

  Definition epi_cokernel {a b : A} (f : hom a b) (e : IsEpi f)
    : Cokernel Z (ker_arrow (ab_ker A f))
    := {| coker_ob := b ; coker_arrow := f ; coker_is := ab_epi_cokernel A f e |}.

  Example epi_cokernel_arrow {a b : A} (f : hom a b) (e : IsEpi f)
    : coker_arrow (epi_cokernel f e) = f := idpath.

  (** * 3. A monic epimorphism is an isomorphism *)

  Context {a b : A} (f : hom a b) (m : IsMonic f) (e : IsEpi f).

  Local Notation c := (coker_arrow (ab_coker A f)).

  Lemma monic_epi_coker_zero : cat_comp (cat_id b) c = zero_arrow Z b _.
  Proof.
    refine (id_left _ @ _). apply e.
    exact (coker_comp (ab_coker A f) @ (zero_arrow_comp_r Z f)^).
  Qed.

  Definition monic_epi_inv : hom b a := ker_in (monic_kernel f m) (cat_id b) monic_epi_coker_zero.

  Lemma monic_epi_retr : cat_comp monic_epi_inv f = cat_id b.
  Proof. exact (ker_beta (monic_kernel f m) _ _). Qed.

  Lemma monic_epi_sect : cat_comp f monic_epi_inv = cat_id a.
  Proof.
    apply m. refine (assoc' _ _ _ @ ap (cat_comp f) monic_epi_retr @ _).
    exact (id_right f @ (id_left f)^).
  Qed.

  Theorem monic_epi_isiso : IsIso f.
  Proof. exact (Build_IsIso _ _ _ f monic_epi_inv monic_epi_sect monic_epi_retr). Defined.

  Definition monic_epi_iso : Iso a b := Build_Iso _ _ _ f monic_epi_isiso.

  Example monic_epi_iso_mor : iso_mor monic_epi_iso = f := idpath.

End Abelian.

(** * 4. The opposite; the one-object precategory *)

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

Definition opposite_abelian (A : Abelian) : Abelian
  := {| ab_add := opposite_additive A ;
        ab_ker := fun a b f => opposite_kernel (ad_zero A) (ab_coker A (a := b) (b := a) f) ;
        ab_coker := fun a b f => opposite_cokernel (ad_zero A) (ab_ker A (a := b) (b := a) f) ;
        ab_monic_kernel := fun a b f m => ab_epi_cokernel A (a := b) (b := a) f m ;
        ab_epi_cokernel := fun a b f e => ab_monic_kernel A (a := b) (b := a) f e |}.

Example opposite_abelian_ker (A : Abelian) (a b : A) (f : hom a b)
  : ker_arrow (ab_ker (opposite_abelian A) (a := b) (b := a) f) = coker_arrow (ab_coker A f)
  := idpath.

Lemma unit_iskernel {a b k : unit_precategory} (f : hom a b) (i : hom k a) : IsKernel unit_zero f i.
Proof. split; [reflexivity | intros; exact _]. Defined.

Lemma unit_iscokernel {a b q : unit_precategory} (f : hom a b) (c : hom b q)
  : IsCokernel unit_zero f c.
Proof. split; [reflexivity | intros; exact _]. Defined.

Definition unit_abelian : Abelian
  := {| ab_add := unit_additive ;
        ab_ker := fun a b f => {| ker_ob := (tt : unit_precategory) ; ker_arrow := tt ;
                                  ker_is := unit_iskernel (k := tt) f tt |} ;
        ab_coker := fun a b f => {| coker_ob := (tt : unit_precategory) ; coker_arrow := tt ;
                                    coker_is := unit_iscokernel (q := tt) f tt |} ;
        ab_monic_kernel := fun a b f _ => unit_iskernel _ _ ;
        ab_epi_cokernel := fun a b f _ => unit_iscokernel _ _ |}.

Example unit_abelian_ker
  : ker_ob (ab_ker unit_abelian (a := tt) (b := tt) tt) = (tt : unit_precategory)
  := idpath.
