(** The product [C × D] of two precategories: pairs of objects and
    pairs of morphisms. Its projections, the pairing [⟨F, G⟩] of two
    functors with its universal property as paths of functors, the
    product of two functors and of two natural transformations, and the
    functors of one variable a functor out of a product induces.

    Re-proved from Coq-HoTT Categories.Category.Prod ([prod]),
    Categories.Functor.Prod.Core ([fst], [snd], [prod], [pair],
    [induced_fst], [induced_snd]), Categories.Functor.Prod.Universal
    ([compose_fst_prod], [compose_snd_prod], [unique]) and
    Categories.NaturalTransformation.Prod ([prod], [induced_fst],
    [induced_snd]); Jason Gross. Composition is diagrammatic, and the
    universal property is stated by [FunctorPath.path_functor_refl].

    Contents:
    1. The product precategory
    2. Projections and pairing
    3. Products of functors and of natural transformations
    4. Functors of one variable

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Category.Prod,
    Functor.Prod.Core, Functor.Prod.Universal, NaturalTransformation.Prod;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 347 upstream lines;
    reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorPath.

(** * 1. The product precategory *)

Section Prod.

  Context (C D : PreCategory).

  Local Definition ProdOb : Type := C * D.

  #[local] Instance hom_prod : Hom ProdOb
    := fun a b => (hom (fst a) (fst b) * hom (snd a) (snd b))%type.
  #[local] Instance catid_prod : CatId ProdOb := fun a => (cat_id (fst a), cat_id (snd a)).
  #[local] Instance catcomp_prod : CatComp ProdOb
    := fun a b c f g => (cat_comp (fst f) (fst g), cat_comp (snd f) (snd g)).

  #[local] Instance isprecategory_prod : IsPreCategory ProdOb.
  Proof.
    snapply Build_IsPreCategory; intros; [exact _ |..]; apply path_prod'.
    - exact (id_left _).
    - exact (id_left _).
    - exact (id_right _).
    - exact (id_right _).
    - exact (assoc _ _ _).
    - exact (assoc _ _ _).
  Qed.

  Definition prod_precategory : PreCategory := Build_PreCategory ProdOb _ _ _ _.

  Example prod_precategory_comp (a b c : prod_precategory) (f : hom a b) (g : hom b c)
    : cat_comp f g = (cat_comp (fst f) (fst g), cat_comp (snd f) (snd g)) := idpath.

End Prod.

(** [idtomor] along a path of pairs is the pair of [idtomor]s. *)
Lemma idtomor_path_prod {C D : PreCategory} {a b : C} {c d : D} (p : a = b) (q : c = d)
  : idtomor (A := prod_precategory C D) (path_prod' p q) = (idtomor p, idtomor q).
Proof. destruct p, q. reflexivity. Qed.

(** * 2. Projections and pairing *)

Definition prod_fst (C D : PreCategory) : Functor (prod_precategory C D) C.
Proof.
  snapply (Build_Functor (prod_precategory C D) C fst (fun a b f => fst f)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

Definition prod_snd (C D : PreCategory) : Functor (prod_precategory C D) D.
Proof.
  snapply (Build_Functor (prod_precategory C D) D snd (fun a b f => snd f)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

Example prod_snd_fobj (C D : PreCategory) (a : C) (b : D) : prod_snd C D (a, b) = b := idpath.

(** The pairing [⟨F, G⟩ : X → C × D] of two functors. *)
Definition prod_pair {X C D : PreCategory} (F : Functor X C) (G : Functor X D)
  : Functor X (prod_precategory C D).
Proof.
  snapply (Build_Functor X (prod_precategory C D) (fun x => (F x, G x))
             (fun a b f => (fmor F f, fmor G f))).
  - intro a. exact (path_prod' (fmor_id F a) (fmor_id G a)).
  - intros a b c f g. exact (path_prod' (fmor_comp F f g) (fmor_comp G f g)).
Defined. (* data: its value is computed with *)

Example prod_pair_fmor {X C D : PreCategory} (F : Functor X C) (G : Functor X D)
  (a b : X) (f : hom a b) : fmor (prod_pair F G) f = (fmor F f, fmor G f) := idpath.

Section Universal.

  Context `{Funext} {X C D : PreCategory}.

  Lemma prod_pair_fst (F : Functor X C) (G : Functor X D)
    : functor_compose (prod_pair F G) (prod_fst C D) = F.
  Proof. path_functor_refl. reflexivity. Qed.

  Lemma prod_pair_snd (F : Functor X C) (G : Functor X D)
    : functor_compose (prod_pair F G) (prod_snd C D) = G.
  Proof. path_functor_refl. reflexivity. Qed.

  (** A functor into a product is the pairing of its two components. *)
  Lemma prod_pair_eta (K : Functor X (prod_precategory C D))
    : prod_pair (functor_compose K (prod_fst C D)) (functor_compose K (prod_snd C D)) = K.
  Proof. path_functor_refl. reflexivity. Qed.

End Universal.

(** * 3. Products of functors and of natural transformations *)

(** [F × G : C × D → C' × D'], the pairing of [F ∘ fst] and [G ∘ snd]. *)
Definition functor_product {C C' D D' : PreCategory} (F : Functor C C') (G : Functor D D')
  : Functor (prod_precategory C D) (prod_precategory C' D')
  := prod_pair (functor_compose (prod_fst C D) F) (functor_compose (prod_snd C D) G).

Example prod_functor_fobj {C C' D D' : PreCategory} (F : Functor C C') (G : Functor D D')
  (a : C) (b : D) : functor_product F G (a, b) = (F a, G b) := idpath.

(** The pairing of two natural transformations. *)
Definition nattrans_pair {X C D : PreCategory} {F F' : Functor X C} {G G' : Functor X D}
  (T : NatTrans F F') (U : NatTrans G G') : NatTrans (prod_pair F G) (prod_pair F' G').
Proof.
  snapply Build_NatTrans.
  - intro x. exact (T x, U x).
  - intros a b f. exact (path_prod' (nt_natural T f) (nt_natural U f)).
Defined. (* data: its value is computed with *)

Example nattrans_pair_component {X C D : PreCategory} {F F' : Functor X C}
  {G G' : Functor X D} (T : NatTrans F F') (U : NatTrans G G') (x : X)
  : nattrans_pair T U x = (T x, U x) := idpath.

(** * 4. Functors of one variable *)

Section Induced.

  Context {C D E : PreCategory} (F : Functor (prod_precategory C D) E).

  (** [F(-, d) : C → E] for an object [d] of [D]. *)
  Definition functor_fix_snd (d : D) : Functor C E.
  Proof.
    refine (Build_Functor C E (fun c => F (c, d))
              (fun a b f => @fmor _ _ F (a, d) (b, d) (f, cat_id d)) _ _).
    - intro a. exact (fmor_id F (a, d)).
    - intros a b c f g.
      refine (_ @ fmor_comp F (a := (a, d)) (b := (b, d)) (c := (c, d)) (f, cat_id d)
                (g, cat_id d)).
      apply (ap (@fmor _ _ F (a, d) (c, d))). exact (path_prod' idpath (id_left _)^).
  Defined. (* data: its value is computed with *)

  (** [F(c, -) : D → E] for an object [c] of [C]. *)
  Definition functor_fix_fst (c : C) : Functor D E.
  Proof.
    refine (Build_Functor D E (fun d => F (c, d))
              (fun a b g => @fmor _ _ F (c, a) (c, b) (cat_id c, g)) _ _).
    - intro a. exact (fmor_id F (c, a)).
    - intros a b d f g.
      refine (_ @ fmor_comp F (a := (c, a)) (b := (c, b)) (c := (c, d)) (cat_id c, f)
                (cat_id c, g)).
      apply (ap (@fmor _ _ F (c, a) (c, d))). exact (path_prod' (id_left _)^ idpath).
  Defined. (* data: its value is computed with *)

  Example functor_fix_snd_fobj (c : C) (d : D) : functor_fix_snd d c = F (c, d) := idpath.

  (** A morphism [g : d → d'] gives [F(-, g) : F(-, d) ⇒ F(-, d')]. *)
  Definition nattrans_fix_snd {d d' : D} (g : hom d d')
    : NatTrans (functor_fix_snd d) (functor_fix_snd d').
  Proof.
    snapply Build_NatTrans.
    - intro c. exact (@fmor _ _ F (c, d) (c, d') (cat_id c, g)).
    - intros a b f; cbn.
      refine ((fmor_comp F (a := (a, d)) (b := (b, d)) (c := (b, d')) _ _)^ @ _
              @ fmor_comp F (a := (a, d)) (b := (a, d')) (c := (b, d')) _ _).
      apply (ap (@fmor _ _ F (a, d) (b, d'))).
      exact (path_prod' (id_right _ @ (id_left _)^) (id_left _ @ (id_right _)^)).
  Defined. (* data: its value is computed with *)

  (** A morphism [f : c → c'] gives [F(f, -) : F(c, -) ⇒ F(c', -)]. *)
  Definition nattrans_fix_fst {c c' : C} (f : hom c c')
    : NatTrans (functor_fix_fst c) (functor_fix_fst c').
  Proof.
    snapply Build_NatTrans.
    - intro d. exact (@fmor _ _ F (c, d) (c', d) (f, cat_id d)).
    - intros a b g; cbn.
      refine ((fmor_comp F (a := (c, a)) (b := (c, b)) (c := (c', b)) _ _)^ @ _
              @ fmor_comp F (a := (c, a)) (b := (c', a)) (c := (c', b)) _ _).
      apply (ap (@fmor _ _ F (c, a) (c', b))).
      exact (path_prod' (id_left _ @ (id_right _)^) (id_right _ @ (id_left _)^)).
  Defined. (* data: its value is computed with *)

  Example nattrans_fix_fst_component {c c' : C} (f : hom c c') (d : D)
    : nattrans_fix_fst f d = @fmor _ _ F (c, d) (c', d) (f, cat_id d) := idpath.

End Induced.
