(** Free products of groups. The free product of [H] and [K] is
    AmalgamatedFreeProduct's amalgamation over the trivial group, along
    the constant homomorphisms; the two inclusions are homomorphisms,
    and every pair of homomorphisms out of [H] and [K] extends to a
    homomorphism out of it, restricting to the pair, unique among those
    that restrict to it, and under Funext this is an equivalence.

    Re-proved from Coq-HoTT Algebra.Groups.FreeProduct ([FreeProduct],
    [freeproduct_inl], [freeproduct_inr], [FreeProduct_rec],
    [freeproduct_rec_beta_inl], [freeproduct_rec_beta_inr],
    [freeproduct_ind_homotopy], [equiv_freeproduct_rec]) onto the
    Quince tower. Differences: as for AmalgamatedFreeProduct, the group
    is a presented group, and the induction principle over words
    ([freeproduct_ind_hprop]) and the wild-category coproduct instance
    are left out.

    Contents:
    1. The free product

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.FreeProduct
    (`FreeProduct` and its recursor); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 797 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom AmalgamatedFreeProduct.

(** * 1. The free product *)

(** The free product is the amalgamation over the trivial group, along
    the constant homomorphisms. *)
Section FreeProduct.

  Context {H K : Type} {opH : H -> H -> H} {eH : H} {invH : H -> H}
    {opK : K -> K -> K} {eK : K} {invK : K -> K}
    `{!IsGroup opH eH invH} `{!IsGroup opK eK invK}.

  #[local] Instance isgrouphom_freeproduct_unit_l : IsGroupHom (fun _ _ : Unit => tt) opH (fun _ => eH)
    := Build_IsGroupHom _ _ _ _ _ (fun _ _ => (monoid_unit_l eH)^).

  #[local] Instance isgrouphom_freeproduct_unit_r : IsGroupHom (fun _ _ : Unit => tt) opK (fun _ => eK)
    := Build_IsGroupHom _ _ _ _ _ (fun _ _ => (monoid_unit_l eK)^).

  Definition freeproduct_carrier : Type
    := amal_carrier (G := Unit) (opH := opH) (opK := opK) (fun _ => eH) (fun _ => eK).

  Definition freeproduct_mul : freeproduct_carrier -> freeproduct_carrier -> freeproduct_carrier
    := amal_mul (G := Unit) (opH := opH) (opK := opK) (fun _ => eH) (fun _ => eK).

  Definition free_product : Group
    := amalgamated_free_product (G := Unit) (opH := opH) (opK := opK) (fun _ => eH) (fun _ => eK).

  Definition freeproduct_inl (h : H) : freeproduct_carrier := amal_inl (fun _ => eH) (fun _ => eK) h.

  Definition freeproduct_inr (k : K) : freeproduct_carrier := amal_inr (fun _ => eH) (fun _ => eK) k.

  Example free_product_carrier : group_carrier free_product = freeproduct_carrier := idpath.

  Global Instance isgrouphom_freeproduct_inl : IsGroupHom opH freeproduct_mul freeproduct_inl
    := isgrouphom_amal_inl _ _.

  Global Instance isgrouphom_freeproduct_inr : IsGroupHom opK freeproduct_mul freeproduct_inr
    := isgrouphom_amal_inr _ _.

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}.

  Section Rec.

    Context (a : H -> B) (b : K -> B) `{!IsGroupHom opH opB a} `{!IsGroupHom opK opB b}.

    Definition freeproduct_rec : freeproduct_carrier -> B
      := amal_rec (fun _ => eH) (fun _ => eK) a b (fun _ => grouphom_unit a @ (grouphom_unit b)^).

    Global Instance isgrouphom_freeproduct_rec : IsGroupHom freeproduct_mul opB freeproduct_rec
      := isgrouphom_amal_rec _ _ _ _ _.

    Lemma freeproduct_rec_beta_inl (h : H) : freeproduct_rec (freeproduct_inl h) = a h.
    Proof. exact (amal_rec_beta_inl _ _ _ _ _ h). Qed.

    Lemma freeproduct_rec_beta_inr (k : K) : freeproduct_rec (freeproduct_inr k) = b k.
    Proof. exact (amal_rec_beta_inr _ _ _ _ _ k). Qed.

  End Rec.

  Corollary freeproduct_ind_homotopy (c d : freeproduct_carrier -> B)
    `{!IsGroupHom freeproduct_mul opB c} `{!IsGroupHom freeproduct_mul opB d}
    (qa : forall h, c (freeproduct_inl h) = d (freeproduct_inl h))
    (qb : forall k, c (freeproduct_inr k) = d (freeproduct_inr k))
    : forall z, c z = d z.
  Proof. exact (amal_ind_homotopy _ _ c d qa qb). Qed.

  Definition freeproduct_rec_hom
    (ab : hom_carrier (opA := opH) (opB := opB) * hom_carrier (opA := opK) (opB := opB))
    : hom_carrier (opA := freeproduct_mul) (opB := opB)
    := (@freeproduct_rec (fst ab).1 (snd ab).1 (fst ab).2 (snd ab).2;
        @isgrouphom_freeproduct_rec (fst ab).1 (snd ab).1 (fst ab).2 (snd ab).2).

  Theorem isequiv_freeproduct_rec `{Funext} : IsEquiv freeproduct_rec_hom.
  Proof.
    srapply isequiv_adjointify.
    - intros [c hc]. refine ((c o freeproduct_inl; _), (c o freeproduct_inr; _)); exact _.
    - intros [c hc]. apply path_sigma_hprop. apply path_forall. intro z. symmetry.
      exact (freeproduct_ind_homotopy c _ (fun h => (freeproduct_rec_beta_inl _ _ h)^)
               (fun k => (freeproduct_rec_beta_inr _ _ k)^) z).
    - intros [[a ha] [b hb]]. apply path_prod'; apply path_sigma_hprop; apply path_forall; intro x.
      + exact (@freeproduct_rec_beta_inl a b ha hb x).
      + exact (@freeproduct_rec_beta_inr a b ha hb x).
  Qed.

End FreeProduct.

(** The free product of two copies of the two-element group, mapped
    into it by the identity on both sides, sends the product of the two
    generators to [true ⊕ true = false]. *)
Example freeproduct_rec_xorb
  : freeproduct_rec (opH := xorb) (eH := false) (invH := idmap) (opK := xorb) (eK := false)
      (invK := idmap) (opB := xorb) (eB := false) (invB := idmap)
      (IsGroup0 := abgroup_group (IsAbGroup := isabgroup_xorb))
      (IsGroup1 := abgroup_group (IsAbGroup := isabgroup_xorb))
      (IsGroup2 := abgroup_group (IsAbGroup := isabgroup_xorb))
      idmap idmap
      (freeproduct_mul (opH := xorb) (eH := false) (opK := xorb) (eK := false)
         (freeproduct_inl true) (freeproduct_inr true))
    = false
  := idpath.
