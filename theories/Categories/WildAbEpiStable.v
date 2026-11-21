(** Epi-stable wild categories enriched in abelian groups, and exactness
    defined by generalized elements. A pair [f : B $-> C], [g : C $-> D]
    is exact when [f] then [g] is zero and every generalized element of
    [C] that [g] sends to zero lifts through [f] after an epimorphism.
    This needs no kernels, cokernels or images. A morphism is epic
    exactly when it and the zero map out of its target are exact, and
    monic exactly when the zero map into its source and it are exact; a
    morphism is monic when only zero is sent to zero.

    Composition is diagrammatic, as in [WildCore]: [cat_comp f g] is
    [f] then [g], where Coq-HoTT writes [g $o f].

    Re-proved from Coq-HoTT WildCat.EpiStable ([IsAbEpiStable],
    [CatIsAbExact], [epic_isabexact_nil_morphism],
    [isabexact_nil_morphism_epic], [ismonic'], [monic_via_elt_isemb_ab],
    [isabexact_nil_morphism_monic], [monic_isabexact_nil_morphism]; the
    module names no author). Coq-HoTT's tactics [fix_lift],
    [elt_lift_epic] and [elt_lift_exact] rewrite with
    [WildCat.SetoidRewrite] and are not ported; its [rewrite_with_assoc]
    and [rewrite_with_assoc_opp] are the 2-cells [assoc_rewrite_l] and
    [assoc_rewrite_r] here, composed by hand.

    Contents:
    1. Reassociating a commuting square
    2. Abelian epi-stable categories and exactness
    3. Monomorphisms and epimorphisms as exact pairs

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.EpiStable (`IsAbEpiStable`,
    `CatIsAbExact`, monos and epis as exact pairs with zero); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 324 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category WildCore WildGroupoid WildEpiStable
  WildAbGroup0Gpd WildAbEnriched.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

(** * 1. Reassociating a commuting square *)

Section Assoc.

  Context {A : Type} `{Is1Cat A}.

  (** A square [a] then [b] equal to [a'] then [b'] stays one after
      [c] is put in front, or [d] behind. *)
  Definition assoc_rewrite_l {X Y Y' Z W : A} (c : hom W X)
    {a : hom X Y} {b : hom Y Z} {a' : hom X Y'} {b' : hom Y' Z}
    (h : cat_comp a b $== cat_comp a' b')
    : cat_comp (cat_comp c a) b $== cat_comp (cat_comp c a') b'
    := cat_assoc_opp _ _ _ $@ (c $@L h) $@ cat_assoc _ _ _.

  Definition assoc_rewrite_r {X Y Y' Z W : A}
    {a : hom X Y} {b : hom Y Z} {a' : hom X Y'} {b' : hom Y' Z}
    (h : cat_comp a b $== cat_comp a' b') (d : hom Z W)
    : cat_comp a (cat_comp b d) $== cat_comp a' (cat_comp b' d)
    := cat_assoc _ _ _ $@ (h $@R d) $@ cat_assoc_opp _ _ _.

End Assoc.

(** * 2. Abelian epi-stable categories and exactness *)

Class IsAbEpiStable (A : Type) `{Is1Cat A} := {
  isepistable_abepistable :: IsEpiStable A ;
  isabenriched_abepistable :: IsAbEnriched A }.

Section AbEpiStable.

  Context {A : Type} `{IsAbEpiStable A}.

  (** Exactness, defined with generalized elements. In a category with
      kernels and images it makes the map from the image to the kernel
      monic and epic. *)
  Class CatIsAbExact {B C D : A} (f : hom B C) (g : hom C D) := {
    isabcomplex : cat_comp f g $== 0 ;
    isabexact : forall (P : A) (b : hom P C), cat_comp b g $== 0 -> Lift b f }.

  (** * 3. Monomorphisms and epimorphisms as exact pairs *)

  (** If [f] and the zero map out of its target are exact, [f] is
      epic. *)
  Definition epic_isabexact_nil_morphism {B C D : A} (f : hom B C)
    `{!CatIsAbExact f (0 : hom C D)}
    : Epic f
    := epic_elt_lift f (fun P c => isabexact P c (precomp_zero c)).

  (** An epimorphism and the zero map out of its target are exact. *)
  Definition isabexact_nil_morphism_epic {B C D : A} (f : Epi B C)
    : CatIsAbExact (hom_epi f) (0 : hom C D)
    := {| isabcomplex := precomp_zero _ ;
          isabexact := fun P c _ => elt_lift_epic (hom_epi f) c |}.

  (** A monomorphism sends only zero to zero. *)
  Definition ismonic' {B C : A} (f : hom B C) `{!Monic f} {P : A} (b : hom P B)
    (h : cat_comp b f $== 0)
    : b $== 0
    := ismonic f b 0 (h $@ (postcomp_zero f)^$).

  (** A morphism that sends only zero to zero is monic. *)
  Definition monic_via_elt_isemb_ab {B C : A} (f : hom B C)
    (h : forall (P : A) (b : hom P B), cat_comp b f $== 0 -> b $== 0)
    : Monic f
    := monic_via_elt f (fun P b b' p =>
         moveL_0M_0gpd (h P (b - b') (postcomp_op_inv f b b' $@ inverse_r_homotopy_0gpd p))).

  (** The zero map into the source of a monomorphism and the
      monomorphism are exact. *)
  Definition isabexact_nil_morphism_monic {B C D : A} (f : Mono C D)
    : CatIsAbExact (0 : hom B C) (hom_mono f).
  Proof.
    refine {| isabcomplex := postcomp_zero _ |}; intros P b h.
    exists P, (id_epi P), (0 : hom P B).
    exact (precomp_zero _ $@ (ismonic' (hom_mono f) b h)^$ $@ (cat_idl b)^$).
  Defined. (* data: a lift, computed with *)

  (** If the zero map into the source of [f] and [f] are exact, [f] is
      monic. *)
  Definition monic_isabexact_nil_morphism {B C D : A} (f : hom C D)
    `{!CatIsAbExact (0 : hom B C) f}
    : Monic f.
  Proof.
    snapply monic_via_elt; intros P b b' h.
    destruct (isabexact P (b - b') (postcomp_op_inv f b b' $@ inverse_r_homotopy_0gpd h))
      as [P' [e [b'' l]]].
    apply moveL_0M_0gpd, (isepic (hom_epi e)).
    exact (l^$ $@ precomp_zero b'' $@ (precomp_zero (hom_epi e))^$).
  Defined. (* data: a monomorphism's cancellation, computed with *)

End AbEpiStable.

Example isabcomplex_nil_morphism_epic {A : Type} `{IsAbEpiStable A} {B C D : A}
  (f : Epi B C)
  : @isabcomplex A _ _ _ _ _ _ B C D _ _ (isabexact_nil_morphism_epic f) = precomp_zero _
  := idpath.

Example lift_nil_morphism_monic {A : Type} `{IsAbEpiStable A} {B C D P : A}
  (f : Mono C D) (b : hom P C) (h : cat_comp b (hom_mono f) $== 0)
  : (@isabexact A _ _ _ _ _ _ B C D _ _ (isabexact_nil_morphism_monic f) P b h).1 = P
  := idpath.
