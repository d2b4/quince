(** Amalgamated free products and free products of groups. For
    homomorphisms [f : G -> H] and [g : G -> K], the amalgamated free
    product is the group presented by the elements of [H] and of [K] as
    generators, with the relators saying that the generators from [H]
    multiply as in [H], those from [K] as in [K], and that [f z] and
    [g z] are the same generator for each [z] in [G]. The two inclusions
    are homomorphisms agreeing on [G]. Two homomorphisms [a : H -> B],
    [b : K -> B] with [a ∘ f = b ∘ g] kill the relators, so they extend
    to a homomorphism out of the amalgamated free product restricting to
    [a] and [b]; a homomorphism restricting to them is equal to it, and
    under Funext this is an equivalence. The free product of [H] and [K]
    is the amalgamation over the trivial group; every pair of
    homomorphisms out of [H] and [K] extends to it.

    Re-proved from Coq-HoTT Algebra.Groups.FreeProduct
    ([AmalgamatedFreeProduct], [amal_inl], [amal_inr], [amal_glue],
    [AmalgamatedFreeProduct_rec], [amalgamatedfreeproduct_ind_homotopy],
    [equiv_amalgamatedfreeproduct_rec], [FreeProduct],
    [freeproduct_inl], [freeproduct_inr], [FreeProduct_rec],
    [freeproduct_rec_beta_inl], [freeproduct_rec_beta_inr],
    [freeproduct_ind_homotopy], [equiv_freeproduct_rec]) onto the
    Quince tower. Differences: the group is a presented group,
    Presentation's quotient of a free group by the normal closure of the
    relators, not a higher inductive type built from coequalisers on
    lists, so its group laws come from the free group's; upstream's
    relators for the units follow from the multiplication relators and
    are left out, as are the induction principles over words
    ([amal_type_ind_hprop], [freeproduct_ind_hprop]) and the
    wild-category coproduct instance.

    Contents:
    1. The amalgamated free product
    2. The universal property
    3. The free product

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, Subgroup, NormalSubgroup,
    QuotientGroup, FreeGroupWords, FreeGroup, NormalClosure,
    Presentation; Hierarchy Operations, Notations, Monoid, Group,
    AlgebraStructures; HoTT Basics, Types, Colimits.Quotient,
    Spaces.List.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom Subgroup NormalSubgroup QuotientGroup
  FreeGroupWords FreeGroup NormalClosure Presentation.

Local Open Scope list_scope.

Section Amalgamated.

  Context {G H K : Type} {opG : G -> G -> G} {eG : G} {invG : G -> G}
    {opH : H -> H -> H} {eH : H} {invH : H -> H}
    {opK : K -> K -> K} {eK : K} {invK : K -> K}
    `{!IsGroup opG eG invG} `{!IsGroup opH eH invH} `{!IsGroup opK eK invK}
    (f : G -> H) (g : G -> K) `{!IsGroupHom opG opH f} `{!IsGroupHom opG opK g}.

  (** * 1. The amalgamated free product *)

  (** The relators, as words: [h₁ h₂ (h₁ h₂)⁻¹], [k₁ k₂ (k₁ k₂)⁻¹] and
      [f z (g z)⁻¹]. *)
  Definition amal_relator (i : (H * H) + (K * K) + G) : fg_carrier (H + K)
    := match i with
       | inl (inl hh) => fg_class [inl (inl (fst hh)), inl (inl (snd hh)),
                                   inr (inl (opH (fst hh) (snd hh)))]
       | inl (inr kk) => fg_class [inl (inr (fst kk)), inl (inr (snd kk)),
                                   inr (inr (opK (fst kk) (snd kk)))]
       | inr z => fg_class [inl (inl (f z)), inr (inr (g z))]
       end.

  Example amal_relator_glue (z : G)
    : amal_relator (inr z) = fg_class [inl (inl (f z)), inr (inr (g z))] := idpath.

  Definition amal_presentation : Presentation
    := {| pres_gen := H + K ; pres_rel := (H * H) + (K * K) + G ; pres_relator := amal_relator |}.

  Definition amal_carrier : Type := presented_carrier amal_presentation.

  Definition amal_mul : amal_carrier -> amal_carrier -> amal_carrier
    := qmul (op := fg_mul) (e := fg_unit) (inv := fg_inv) _.

  Definition amal_one : amal_carrier := qone (op := fg_mul) (e := fg_unit) (inv := fg_inv) _.

  Definition amal_inv : amal_carrier -> amal_carrier
    := qinv (op := fg_mul) (e := fg_unit) (inv := fg_inv) _.

  Definition amalgamated_free_product : Group := presented_group amal_presentation.

  Example amalgamated_free_product_op : group_op amalgamated_free_product = amal_mul := idpath.

  Definition amal_inl (h : H) : amal_carrier := pres_in amal_presentation (inl h).

  Definition amal_inr (k : K) : amal_carrier := pres_in amal_presentation (inr k).

  Example amal_inl_unfold (h : H) : amal_inl h = pres_in amal_presentation (inl h) := idpath.

  Global Instance isgrouphom_amal_inl : IsGroupHom opH amal_mul amal_inl.
  Proof.
    constructor. intros h1 h2. symmetry.
    exact (group_eq_of_op_inv (op := amal_mul) (unit := amal_one) (inv := amal_inv)
             (amal_mul (amal_inl h1) (amal_inl h2)) (amal_inl (opH h1 h2))
             (pres_relator_unit amal_presentation (inl (inl (h1, h2))))).
  Qed.

  Global Instance isgrouphom_amal_inr : IsGroupHom opK amal_mul amal_inr.
  Proof.
    constructor. intros k1 k2. symmetry.
    exact (group_eq_of_op_inv (op := amal_mul) (unit := amal_one) (inv := amal_inv)
             (amal_mul (amal_inr k1) (amal_inr k2)) (amal_inr (opK k1 k2))
             (pres_relator_unit amal_presentation (inl (inr (k1, k2))))).
  Qed.

  Lemma amal_glue (z : G) : amal_inl (f z) = amal_inr (g z).
  Proof.
    exact (group_eq_of_op_inv (op := amal_mul) (unit := amal_one) (inv := amal_inv)
             (amal_inl (f z)) (amal_inr (g z)) (pres_relator_unit amal_presentation (inr z))).
  Qed.

  (** * 2. The universal property *)

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}.

  Section Rec.

    Context (a : H -> B) (b : K -> B) `{!IsGroupHom opH opB a} `{!IsGroupHom opK opB b}
      (p : forall z, a (f z) = b (g z)).

    Definition amal_gen_rec (x : H + K) : B := match x with inl h => a h | inr k => b k end.

    Example amal_gen_rec_inl (h : H) : amal_gen_rec (inl h) = a h := idpath.

    Lemma amal_rec_kill (i : pres_rel amal_presentation)
      : fg_rec (eB := eB) (invB := invB) amal_gen_rec (pres_relator amal_presentation i) = eB.
    Proof.
      destruct i as [[[h1 h2] | [k1 k2]] | z]; cbn.
      - exact (ap (opB (a h1)) (ap (opB (a h2)) (monoid_unit_r _)) @ sg_assoc _ _ _
               @ ap (fun w => opB w _) (grouphom_op a h1 h2)^ @ group_inv_r _).
      - exact (ap (opB (b k1)) (ap (opB (b k2)) (monoid_unit_r _)) @ sg_assoc _ _ _
               @ ap (fun w => opB w _) (grouphom_op b k1 k2)^ @ group_inv_r _).
      - exact (ap (opB _) (monoid_unit_r _) @ ap (fun w => opB w _) (p z) @ group_inv_r _).
    Qed.

    Definition amal_rec : amal_carrier -> B := pres_rec amal_presentation amal_gen_rec amal_rec_kill.

    Global Instance isgrouphom_amal_rec : IsGroupHom amal_mul opB amal_rec
      := isgrouphom_pres_rec amal_presentation amal_gen_rec amal_rec_kill.

    Lemma amal_rec_beta_inl (h : H) : amal_rec (amal_inl h) = a h.
    Proof. exact (pres_rec_in amal_presentation amal_gen_rec amal_rec_kill (inl h)). Qed.

    Lemma amal_rec_beta_inr (k : K) : amal_rec (amal_inr k) = b k.
    Proof. exact (pres_rec_in amal_presentation amal_gen_rec amal_rec_kill (inr k)). Qed.

    Theorem amal_rec_unique (c : amal_carrier -> B) `{!IsGroupHom amal_mul opB c}
      (qa : forall h, c (amal_inl h) = a h) (qb : forall k, c (amal_inr k) = b k)
      : forall z, c z = amal_rec z.
    Proof.
      apply (pres_rec_unique amal_presentation amal_gen_rec amal_rec_kill c).
      intros [h | k]; [exact (qa h) | exact (qb k)].
    Qed.

  End Rec.

  (** Two homomorphisms out of the amalgamated free product agreeing on
      both inclusions are equal. *)
  Corollary amal_ind_homotopy (c d : amal_carrier -> B)
    `{!IsGroupHom amal_mul opB c} `{!IsGroupHom amal_mul opB d}
    (qa : forall h, c (amal_inl h) = d (amal_inl h)) (qb : forall k, c (amal_inr k) = d (amal_inr k))
    : forall z, c z = d z.
  Proof.
    intro z.
    refine (amal_rec_unique (d o amal_inl) (d o amal_inr) (fun z => ap d (amal_glue z)) c qa qb z
            @ (amal_rec_unique (d o amal_inl) (d o amal_inr) (fun z => ap d (amal_glue z)) d
                 (fun _ => idpath) (fun _ => idpath) z)^).
  Qed.

  Definition amal_cocone : Type
    := {ab : hom_carrier (opA := opH) (opB := opB) * hom_carrier (opA := opK) (opB := opB) &
        forall z, (fst ab).1 (f z) = (snd ab).1 (g z)}.

  Definition amal_rec_hom (abp : amal_cocone) : hom_carrier (opA := amal_mul) (opB := opB)
    := (@amal_rec (fst abp.1).1 (snd abp.1).1 (fst abp.1).2 (snd abp.1).2 abp.2;
        @isgrouphom_amal_rec (fst abp.1).1 (snd abp.1).1 (fst abp.1).2 (snd abp.1).2 abp.2).

  Theorem isequiv_amal_rec `{Funext} : IsEquiv amal_rec_hom.
  Proof.
    srapply isequiv_adjointify.
    - intros [c hc].
      refine (((c o amal_inl; _), (c o amal_inr; _)); fun z => ap c (amal_glue z)); exact _.
    - intros [c hc]. apply path_sigma_hprop. apply path_forall. intro z. symmetry.
      apply (amal_rec_unique _ _ _ c); intro; reflexivity.
    - intros [[[a ha] [b hb]] p]. apply path_sigma_hprop. apply path_prod';
        apply path_sigma_hprop; apply path_forall; intro x.
      + exact (@amal_rec_beta_inl a b ha hb p x).
      + exact (@amal_rec_beta_inr a b ha hb p x).
  Qed.

End Amalgamated.

(** * 3. The free product *)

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
