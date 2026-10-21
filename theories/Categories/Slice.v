(** Slice precategories. Over an object [x] of [C], the objects of
    [C / x] are morphisms [f : a -> x] and a morphism from [f] to
    [g : b -> x] is an [h : a -> b] with [f = h · g]; two are equal when
    their underlying morphisms are, the commutation being a path in a
    set. Forgetting the maps to [x] is a functor to [C]. An isomorphism
    in [C / x] is an isomorphism of [C] commuting with the maps to
    [x]. When [C] is univalent so is [C / x] (HoTT Book exercise 9.1):
    the isomorphisms out of [f] form, after reassociating, the based
    isomorphisms of [C] out of its source, which are contractible,
    followed by the based paths out of [f].

    Translated from UniMath CategoryTheory.slicecat ([slicecat_ob],
    [slicecat_mor], [slice_precat], [eq_mor_slicecat],
    [slicecat_to_cat], [weq_z_iso], [id_weq_z_iso_slicecat],
    [is_univalent_slicecat]; Anders Mörtberg, Benedikt Ahrens) into the
    Coq-HoTT foundation; reproved onto the operation classes, and
    univalence by contractibility of the total space of isomorphisms.

    Contents:
    1. The slice precategory
    2. The forgetful functor
    3. Isomorphisms in a slice
    4. Univalence

    Layer: Categories.
    Dependencies: Category, Functor, Iso, Univalent, CategoryEquality;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Iso Univalent CategoryEquality.

Section Slice.

  Context (C : PreCategory) (x : C).

  (** * 1. The slice precategory *)

  Definition slice_ob : Type := {a : C & hom a x}.

  #[local] Instance hom_slice : Hom slice_ob
    := fun f g => {h : hom f.1 g.1 & f.2 = cat_comp h g.2}.

  #[local] Instance catid_slice : CatId slice_ob := fun f => (cat_id f.1; (id_left f.2)^).

  #[local] Instance catcomp_slice : CatComp slice_ob
    := fun f g k s t => (cat_comp s.1 t.1; s.2 @ ap (cat_comp s.1) t.2 @ assoc _ _ _).

  Lemma path_slice_mor {f g : slice_ob} (s t : hom f g) : s.1 = t.1 -> s = t.
  Proof. intro e. exact (path_sigma_hprop s t e). Qed.

  #[local] Instance isprecategory_slice : IsPreCategory slice_ob.
  Proof.
    snapply Build_IsPreCategory.
    - intros f g. unfold hom, hom_slice. exact _.
    - intros f g s. apply path_slice_mor. exact (id_left s.1).
    - intros f g s. apply path_slice_mor. exact (id_right s.1).
    - intros f g k l s t u. apply path_slice_mor. exact (assoc s.1 t.1 u.1).
  Qed.

  Definition slice : PreCategory := Build_PreCategory slice_ob _ _ _ _.

  Example slice_comp_mor (f g k : slice) (s : hom f g) (t : hom g k)
    : (cat_comp s t).1 = cat_comp s.1 t.1 := idpath.

  (** * 2. The forgetful functor *)

  Definition slice_forget : Functor slice C
    := Build_Functor slice C pr1 (fun f g s => s.1) (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Example slice_forget_fobj (f : slice) : slice_forget f = f.1 := idpath.

  (** * 3. Isomorphisms in a slice *)

  Definition slice_iso_base {f g : slice} (s : Iso f g) : Iso f.1 g.1
    := Build_Iso C _ _ (iso_mor s).1
         (Build_IsIso C _ _ _ (iso_inv (iso_is_iso s)).1 (ap pr1 (iso_sect (iso_is_iso s)))
            (ap pr1 (iso_retr (iso_is_iso s)))).

  Definition slice_iso_lift {f g : slice} (h : Iso f.1 g.1) (p : f.2 = cat_comp (iso_mor h) g.2)
    : Iso f g.
  Proof.
    pose (hi := iso_inv (iso_is_iso h)).
    assert (q : g.2 = cat_comp hi f.2).
    { refine ((id_left _)^ @ _ @ ap (cat_comp hi) p^).
      refine (ap (fun w => cat_comp w g.2) (iso_retr (iso_is_iso h))^ @ assoc' _ _ _). }
    refine (Build_Iso slice f g (iso_mor h; p) (Build_IsIso slice f g _ (hi; q) _ _)).
    - apply path_slice_mor. exact (iso_sect (iso_is_iso h)).
    - apply path_slice_mor. exact (iso_retr (iso_is_iso h)).
  Defined. (* data: its value is computed with *)

  Definition equiv_iso_slice (f g : slice)
    : Iso f g <~> {h : Iso f.1 g.1 & f.2 = cat_comp (iso_mor h) g.2}.
  Proof.
    refine (equiv_adjointify (fun s => (slice_iso_base s; (iso_mor s).2))
              (fun hp => slice_iso_lift hp.1 hp.2) _ _).
    - intros [h p]. apply path_sigma_hprop. apply path_iso. reflexivity.
    - intro s. apply path_iso. reflexivity.
  Defined. (* data: its value is computed with *)

  (** * 4. Univalence *)

  Lemma contr_based_iso (U : IsUnivalent C) (a : C) : Contr {b : C & Iso a b}.
  Proof.
    exact (contr_equiv' {b : C & a = b}
             (equiv_functor_sigma_id (fun b => Build_Equiv _ _ idtoiso (U a b)))).
  Qed.

  Lemma contr_slice_iso (U : IsUnivalent C) (f : slice) : Contr {g : slice & Iso f g}.
  Proof.
    refine (contr_equiv' _ (equiv_functor_sigma_id (fun g => equiv_iso_slice f g))^-1).
    refine (contr_equiv' _ (equiv_sigma_assoc' (fun b => hom b x)
              (fun b k => {h : Iso f.1 b & f.2 = cat_comp (iso_mor h) k}))).
    refine (contr_equiv' _ (equiv_functor_sigma_id (fun b => equiv_sigma_symm
              (fun (k : hom b x) (h : Iso f.1 b) => f.2 = cat_comp (iso_mor h) k)))^-1).
    refine (contr_equiv' _ (equiv_contr_front f.1 (iso_id f.1) (contr_based_iso U f.1))^-1).
    exact (contr_equiv' {k : hom f.1 x & f.2 = k}
             (equiv_functor_sigma_id (fun k => equiv_concat_r (id_left k)^ f.2))).
  Qed.

  Theorem isunivalent_slice (U : IsUnivalent C) : IsUnivalent slice.
  Proof.
    intros f g. pose proof (contr_slice_iso U f).
    exact (isequiv_from_functor_sigma (fun g => f = g) (fun g => Iso f g) (fun g => idtoiso)
             (IsEquiv0 := isequiv_contr_contr _) g).
  Qed.

End Slice.
