(** Pseudofunctors from a precategory into precategories. A
    pseudofunctor [F] on [C] sends each object to a precategory and
    each morphism to a functor, preserving composites and identities up
    to chosen natural isomorphisms [pf_comp] and [pf_id] that are
    coherent: the two ways of comparing [F (f ; (g ; h))] with
    [(F f ; F g) ; F h] agree, and so do the two ways of comparing
    [F (f ; 1)] and [F (1 ; f)] with [F f]. Composition is diagrammatic
    throughout. The coherence laws are solved for the image of the
    associativity and unit paths of [C], which is the form in which a
    later file rewrites with them. The unit precategory carries a
    constant pseudofunctor at each precategory, and the empty
    precategory one (its uniqueness is not proved here). Lemmas for
    chasing a law through components close the file.

    Re-proved from Coq-HoTT Categories.Pseudofunctor.Core
    ([Pseudofunctor]), Categories.Pseudofunctor.RewriteLaws
    ([p_composition_of_coherent_iso_for_rewrite],
    [p_left_identity_of_coherent_iso_for_rewrite],
    [p_right_identity_of_coherent_iso_for_rewrite]) and
    Categories.InitialTerminalCategory.Pseudofunctors ([from_terminal],
    [from_initial]); Jason Gross. Coq-HoTT's left and right identity
    laws are, read diagrammatically, [pf_id_right_coh] and
    [pf_id_left_coh]; the unitors and associator of functor
    composition are those of [FunctorUnitors]. The coherence laws are
    stated with [idtomor] of the image of a path of [C], where Coq-HoTT
    takes the morphism of its [idtoiso].

    Contents:
    1. Pseudofunctors
    2. The coherence laws solved for the paths of the base
    3. Pseudofunctors out of the unit and empty precategories
    4. Chasing components

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Pseudofunctor.Core,
    Pseudofunctor.RewriteLaws, InitialTerminalCategory.Pseudofunctors; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 448 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPath Iso CatPrecategory FunctorUnitors.

(** * 1. Pseudofunctors *)

Section Pseudofunctor.

  Context `{Funext} (C : PreCategory).

  Local Notation FC A B := (functor_precategory A B).

  (** A precategory over each object, a functor over each morphism,
      and coherent natural isomorphisms comparing the functor of a
      composite or an identity with the composite or the identity of
      the functors. *)
  Record Pseudofunctor := {
    pf_ob :> C -> PreCategory ;
    pf_mor : forall s d : C, hom s d -> Functor (pf_ob s) (pf_ob d) ;
    pf_comp : forall (s d e : C) (f : hom s d) (g : hom d e),
      @Iso (FC (pf_ob s) (pf_ob e)) (pf_mor s e (cat_comp f g))
        (functor_compose (pf_mor s d f) (pf_mor d e g)) ;
    pf_id : forall x : C,
      @Iso (FC (pf_ob x) (pf_ob x)) (pf_mor x x (cat_id x)) (functor_identity (pf_ob x)) ;
    pf_assoc_coh : forall (w x y z : C) (f : hom w x) (g : hom x y) (h : hom y z),
      nattrans_comp
        (nattrans_comp (iso_mor (pf_comp w x z f (cat_comp g h)))
           (pre_whisker (pf_mor w x f) (iso_mor (pf_comp x y z g h))))
        (nattrans_assoc (pf_mor w x f) (pf_mor x y g) (pf_mor y z h))
      = nattrans_comp
          (nattrans_comp (idtomor (A := FC (pf_ob w) (pf_ob z)) (ap (pf_mor w z) (assoc f g h)))
             (iso_mor (pf_comp w y z (cat_comp f g) h)))
          (post_whisker (iso_mor (pf_comp w x y f g)) (pf_mor y z h)) ;
    pf_id_right_coh : forall (x y : C) (f : hom x y),
      nattrans_comp (iso_mor (pf_comp x y y f (cat_id y)))
        (pre_whisker (pf_mor x y f) (iso_mor (pf_id y)))
      = nattrans_comp (idtomor (A := FC (pf_ob x) (pf_ob y)) (ap (pf_mor x y) (id_right f)))
          (nattrans_id_right_inv (pf_mor x y f)) ;
    pf_id_left_coh : forall (x y : C) (f : hom x y),
      nattrans_comp (iso_mor (pf_comp x x y (cat_id x) f))
        (post_whisker (iso_mor (pf_id x)) (pf_mor x y f))
      = nattrans_comp (idtomor (A := FC (pf_ob x) (pf_ob y)) (ap (pf_mor x y) (id_left f)))
          (nattrans_id_left_inv (pf_mor x y f)) }.

End Pseudofunctor.

Arguments pf_ob {_ C} _ _.
Arguments pf_mor {_ C} _ {s d} _.
Arguments pf_comp {_ C} _ {s d e} _ _.
Arguments pf_id {_ C} _ _.
Arguments pf_assoc_coh {_ C} _ {w x y z} _ _ _.
Arguments pf_id_right_coh {_ C} _ {x y} _.
Arguments pf_id_left_coh {_ C} _ {x y} _.

(** * 2. The coherence laws solved for the paths of the base *)

(** If [u = c ; e] with [e] an isomorphism, then [u ; e⁻¹ = c]. *)
Local Lemma comp_iso_inv_of {C : PreCategory} {x y z : C} (u : hom x z) (c : hom x y) (e : Iso y z)
  : u = cat_comp c e -> cat_comp u (iso_inv (iso_is_iso e)) = c.
Proof.
  intro p. refine (ap (fun w => cat_comp w _) p @ _).
  refine ((assoc _ _ _)^ @ _).
  refine (ap (cat_comp c) (iso_sect (iso_is_iso e)) @ _).
  exact (id_right c).
Qed.

Section Rewrite.

  Context `{Funext} {C : PreCategory} (F : Pseudofunctor C).

  Local Notation FC A B := (functor_precategory A B).

  (** The image of the associativity path of [C], in terms of the
      coherence isomorphisms. *)
  Lemma pf_idtomor_assoc {w x y z : C} (f : hom w x) (g : hom x y) (h : hom y z)
    : idtomor (A := FC (F w) (F z)) (ap (@pf_mor _ C F w z) (assoc f g h))
      = nattrans_comp
          (nattrans_comp
             (nattrans_comp
                (nattrans_comp (iso_mor (pf_comp F f (cat_comp g h)))
                   (pre_whisker (pf_mor F f) (iso_mor (pf_comp F g h))))
                (nattrans_assoc (pf_mor F f) (pf_mor F g) (pf_mor F h)))
             (post_whisker (iso_inv (iso_is_iso (pf_comp F f g))) (pf_mor F h)))
          (iso_inv (iso_is_iso (pf_comp F (cat_comp f g) h))).
  Proof.
    symmetry.
    apply (comp_iso_inv_of (C := FC (F w) (F z)) _ _ (pf_comp F (cat_comp f g) h)).
    exact (comp_iso_inv_of (C := FC (F w) (F z)) _ _
             (iso_post_whisker (pf_comp F f g) (pf_mor F h)) (pf_assoc_coh F f g h)).
  Qed.

  (** The image of the right unit path of [C]. *)
  Lemma pf_idtomor_id_right {x y : C} (f : hom x y)
    : idtomor (A := FC (F x) (F y)) (ap (@pf_mor _ C F x y) (id_right f))
      = nattrans_comp
          (nattrans_comp (iso_mor (pf_comp F f (cat_id y)))
             (pre_whisker (pf_mor F f) (iso_mor (pf_id F y))))
          (nattrans_id_right (pf_mor F f)).
  Proof.
    symmetry.
    exact (comp_iso_inv_of (C := FC (F x) (F y)) _ _
             (iso_inverse (iso_id_right (pf_mor F f))) (pf_id_right_coh F f)).
  Qed.

  (** The image of the left unit path of [C]. *)
  Lemma pf_idtomor_id_left {x y : C} (f : hom x y)
    : idtomor (A := FC (F x) (F y)) (ap (@pf_mor _ C F x y) (id_left f))
      = nattrans_comp
          (nattrans_comp (iso_mor (pf_comp F (cat_id x) f))
             (post_whisker (iso_mor (pf_id F x)) (pf_mor F f)))
          (nattrans_id_left (pf_mor F f)).
  Proof.
    symmetry.
    exact (comp_iso_inv_of (C := FC (F x) (F y)) _ _
             (iso_inverse (iso_id_left (pf_mor F f))) (pf_id_left_coh F f)).
  Qed.

End Rewrite.

(** * 3. Pseudofunctors out of the unit and empty precategories *)

Section Unit.

  Context `{Funext}.

  (** The constant pseudofunctor at [c] on the unit precategory: the
      identity functor on [c] over its one morphism. *)
  Definition pseudofunctor_const_unit (c : PreCategory) : Pseudofunctor unit_precategory.
  Proof.
    snrefine (@Build_Pseudofunctor _ unit_precategory (fun _ => c) (fun _ _ _ => functor_identity c)
                (fun _ _ _ _ _ => iso_inverse (C := functor_precategory c c)
                                    (iso_id_left (functor_identity c)))
                (fun _ => iso_id (C := functor_precategory c c) (functor_identity c)) _ _ _);
      intros; apply path_nattrans; intro a; cbn;
      rewrite idtomor_functor_component, ap_const; cbn;
      rewrite ?id_left, ?id_right; reflexivity.
  Defined. (* data: its value is computed with *)

  Example pseudofunctor_const_unit_ob (c : PreCategory)
    : pseudofunctor_const_unit c tt = c := idpath.

  Example pseudofunctor_const_unit_mor (c : PreCategory) (f : @hom unit_precategory _ tt tt)
    : pf_mor (pseudofunctor_const_unit c) f = functor_identity c := idpath.

  (** The pseudofunctor on the empty precategory. *)
  Definition pseudofunctor_empty : Pseudofunctor empty_precategory.
  Proof.
    snrefine (@Build_Pseudofunctor _ empty_precategory (fun x => match x with end)
                (fun x => match x with end) (fun x => match x with end)
                (fun x => match x with end) _ _ _); intros [].
  Defined. (* data: its value is computed with *)

  Example pseudofunctor_empty_ob (x : empty_precategory)
    : pseudofunctor_empty x = match x with end := idpath.

End Unit.

(** * 4. Chasing components *)

(** Cancelling and exchanging in a right-bracketed composite, and the
    inverse laws of a natural isomorphism on components, for laws
    checked on components. *)

Lemma comp_cancel {X : PreCategory} {a b c : X} (u : hom a b) (v : hom b a) (r : hom a c)
  : cat_comp u v = cat_id a -> cat_comp u (cat_comp v r) = r.
Proof. intro e. exact (assoc _ _ _ @ ap (fun t => cat_comp t r) e @ id_left r). Qed.

Lemma comp_swap {X : PreCategory} {a b b' c d : X} (u : hom a b) (v : hom b c)
  (u' : hom a b') (v' : hom b' c) (r : hom c d)
  : cat_comp u v = cat_comp u' v' -> cat_comp u (cat_comp v r) = cat_comp u' (cat_comp v' r).
Proof.
  intro e. exact (assoc _ _ _ @ ap (fun t => cat_comp t r) e @ (assoc _ _ _)^).
Qed.

Lemma fmor_cancel {X Y : PreCategory} (K : Functor X Y) {a b : X} (u : hom a b) (v : hom b a)
  : cat_comp u v = cat_id a -> cat_comp (fmor K u) (fmor K v) = cat_id (K a).
Proof. intro e. exact ((fmor_comp K u v)^ @ ap (fmor K) e @ fmor_id K a). Qed.

Section Components.

  Context `{Funext} {X Y : PreCategory} {F G : Functor X Y}.

  Lemma iso_retr_at (e : @Iso (functor_precategory X Y) F G) (a : X)
    : cat_comp (nt_component (iso_inv (iso_is_iso e)) a) (nt_component (iso_mor e) a)
      = cat_id (G a).
  Proof. exact (ap (fun t => nt_component t a) (iso_retr (iso_is_iso e))). Qed.

  Lemma iso_sect_at (e : @Iso (functor_precategory X Y) F G) (a : X)
    : cat_comp (nt_component (iso_mor e) a) (nt_component (iso_inv (iso_is_iso e)) a)
      = cat_id (F a).
  Proof. exact (ap (fun t => nt_component t a) (iso_sect (iso_is_iso e))). Qed.

End Components.

(** Split the morphisms of functors, drop identities, and bracket to
    the right, in the precategory [X]. *)
Ltac pf_normalise X :=
  repeat first [rewrite fmor_comp | rewrite fmor_id | rewrite (id_left (A := X))
               | rewrite (id_right (A := X)) | rewrite id_left | rewrite id_right];
  repeat rewrite (assoc' (A := X)).
