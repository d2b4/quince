(** The objects and morphisms of the Grothendieck construction of a
    pseudofunctor [F] on [C] into precategories, its category of
    elements. An object is an object [c] of [C] and an object [x] of
    the fibre [F c]; a morphism from [(c, x)] to [(d, y)] is a morphism
    [f : c -> d] and a morphism [F f x -> y] of the fibre over [d].
    Morphisms are equal when their morphisms of the base are, and their
    morphisms of the fibre agree after the morphism of the image of
    that path. Composition applies [F]'s comparison for the composite
    and then the image of the first morphism of the fibre under [F] of
    the second morphism of the base; the identity is [F]'s unit.
    Composition is diagrammatic throughout.

    Re-proved from Coq-HoTT Categories.Grothendieck.PseudofunctorToCat
    ([Pair], its morphisms, [compose], [identity]); Jason Gross. The
    morphisms are a dependent pair as in Coq-HoTT; the path lemma
    [path_grothmor], which Coq-HoTT leaves to its tactics, is added.

    Contents:
    1. Objects
    2. Morphisms and their paths
    3. Composition and identities

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.Grothendieck.PseudofunctorToCat (`Pair`, its morphisms,
    `compose`, `identity`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    46 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Iso Pseudofunctor.

Section Grothendieck.

  Context `{Funext} {C : PreCategory} (F : Pseudofunctor C).

  (** * 1. Objects *)

  (** An object of the base and an object of its fibre. *)
  Record GrothOb := {
    gr_c : C ;
    gr_x : F gr_c }.

  Definition issig_grothob : {c : C & F c} <~> GrothOb := ltac:(issig).

  Global Instance istrunc_grothob (n : trunc_index) `{IsTrunc n C} `{forall c, IsTrunc n (F c)}
    : IsTrunc n GrothOb.
  Proof. exact (istrunc_equiv_istrunc _ issig_grothob). Qed.

  (** * 2. Morphisms and their paths *)

  (** A morphism of the base and a morphism of the fibre over its
      target. *)
  Definition GrothMor (s d : GrothOb) : Type
    := {f : hom (gr_c s) (gr_c d) & hom (pf_mor F f (gr_x s)) (gr_x d)}.

  Global Instance ishset_grothmor (s d : GrothOb) : IsHSet (GrothMor s d).
  Proof. unfold GrothMor. exact _. Qed.

  (** Morphisms over equal morphisms of the base are equal when their
      morphisms of the fibre agree after the morphism of the image of
      the path. *)
  Lemma path_grothmor {s d : GrothOb} (m n : GrothMor s d) (p : m.1 = n.1)
    : m.2 = cat_comp
              (nt_component (idtomor (A := functor_precategory (F (gr_c s)) (F (gr_c d)))
                               (ap (@pf_mor _ C F _ _) p)) (gr_x s))
              n.2
      -> m = n.
  Proof.
    destruct m as [f u], n as [g v]; cbn in *. destruct p. intro q.
    exact (ap (exist _ f) (q @ id_left v)).
  Qed.

  (** * 3. Composition and identities *)

  (** [F]'s comparison, the first morphism of the fibre moved along
      the second morphism of the base, and the second morphism of the
      fibre. *)
  Definition gr_comp {s d e : GrothOb} (m : GrothMor s d) (n : GrothMor d e) : GrothMor s e
    := (cat_comp m.1 n.1 ;
        cat_comp (nt_component (iso_mor (pf_comp F m.1 n.1)) (gr_x s))
          (cat_comp (fmor (pf_mor F n.1) m.2) n.2)).

  (** [F]'s unit. *)
  Definition gr_id (s : GrothOb) : GrothMor s s
    := @exist _ (fun f => hom (pf_mor F f (gr_x s)) (gr_x s)) (cat_id (gr_c s))
         (nt_component (iso_mor (pf_id F (gr_c s))) (gr_x s)).

  Example gr_comp_base {s d e : GrothOb} (m : GrothMor s d) (n : GrothMor d e)
    : (gr_comp m n).1 = cat_comp m.1 n.1 := idpath.

  Example gr_id_fibre (s : GrothOb)
    : (gr_id s).2 = nt_component (iso_mor (pf_id F (gr_c s))) (gr_x s) := idpath.

End Grothendieck.

Arguments gr_c {_ C F} _.
Arguments gr_x {_ C F} _.
Arguments gr_comp {_ C F s d e} _ _.
Arguments gr_id {_ C F} _.
