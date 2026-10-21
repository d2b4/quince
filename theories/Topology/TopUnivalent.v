(** The precategory of topological spaces is univalent. Under
    Univalence a path between topological spaces on sets is given by a
    path between their carriers along which the opens agree; a
    homeomorphism [h] gives one, through the path of its equivalence,
    and transport along it is [h]. So [idtoiso] has a section on every
    pair of objects, the type of isomorphisms out of a space is a
    retract of the contractible type of paths out of it, and [idtoiso]
    is an equivalence: isomorphic topological spaces are equal, and
    paths between them are homeomorphisms.

    Original; the structure identity principle of the HoTT Book,
    section 9.8, for the structure of a topology, as UniMath proves it
    for other displayed categories over [hset_category]; UniMath
    Topology.CategoryTop does not show [disp_top] univalent.

    Contents:
    1. Paths between topological spaces on sets
    2. A homeomorphism gives a path
    3. Univalence

    Layer: Topology.
    Dependencies: Space, ContinuousMap, CategoryTop; Categories
    Category, Iso, Univalent; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso Univalent.
From Quince.Topology Require Import Space ContinuousMap CategoryTop.

Section Univalent.

  Context `{Univalence}.

  (** * 1. Paths between topological spaces on sets *)

  Definition path_setspace (X Y : SetSpace) (p : space_carrier X = space_carrier Y)
    (q : transport Open p (space_open X) = space_open Y)
    : {r : X = Y & forall x : X,
        transport (fun Z : SetSpace => space_carrier Z) r x = transport idmap p x}.
  Proof.
    destruct X as [[T O t] s], Y as [[T' O' t'] s']; cbn in *.
    destruct p; cbn in q; destruct q.
    destruct (path_ishprop t t'), (path_ishprop s s').
    exists idpath. intro x. reflexivity.
  Defined. (* data: its value is computed with *)

  Lemma transport_open_path_universe {A B : Type} (e : A <~> B) (O : Open A)
    : transport Open (path_universe e) O = fun V => O (fun a => V (e a)).
  Proof.
    revert B e. snapply equiv_induction. cbn.
    rewrite path_universe_1. reflexivity.
  Qed.

  (** * 2. A homeomorphism gives a path *)

  Definition path_of_homeo {X Y : SetSpace} (h : Homeomorphism X Y)
    : {r : X = Y & forall x : X, transport (fun Z : SetSpace => space_carrier Z) r x = h x}.
  Proof.
    srefine (let w := path_setspace X Y (path_universe (homeo_equiv h)) _ in (w.1; _)).
    - refine (transport_open_path_universe _ _ @ _).
      apply path_forall. intro V. apply path_universe_uncurried, equiv_iff_hprop.
      + intro oV. exact (homeo_open_preimage h V oV).
      + exact (cmap_continuous h V).
    - intro x. exact (w.2 x @ transport_path_universe _ x).
  Defined. (* data: its value is computed with *)

  Lemma idtoiso_top_apply {X Y : top_precategory} (r : X = Y) (x : X)
    : cmap (iso_mor (idtoiso (C := top_precategory) r)) x = transport (fun Z : SetSpace => space_carrier Z) r x.
  Proof. destruct r. reflexivity. Qed.

  Lemma idtoiso_path_of_homeo {X Y : top_precategory} (h : Homeomorphism X Y)
    : idtoiso (C := top_precategory) (path_of_homeo h).1 = iso_of_homeo h.
  Proof.
    apply path_iso. apply path_continuous_map_pointwise. intro x.
    exact (idtoiso_top_apply _ x @ (path_of_homeo h).2 x).
  Qed.

  (** * 3. Univalence *)

  Theorem isunivalent_top : IsUnivalent top_precategory.
  Proof.
    intro X.
    refine (@isequiv_from_functor_sigma top_precategory (fun Y => X = Y) (fun Y => Iso X Y)
              (fun Y => @idtoiso top_precategory X Y) _).
    snapply isequiv_contr_contr.
    - exact (contr_basedpaths X).
    - snapply (@contr_retract {Y : top_precategory & X = Y} _ (contr_basedpaths X)
        (functor_sigma idmap (fun Y => @idtoiso top_precategory X Y))
        (functor_sigma idmap (fun Y s => (path_of_homeo (homeo_of_iso s)).1))).
      intros [Y s]. apply (path_sigma' _ idpath).
      exact (idtoiso_path_of_homeo (homeo_of_iso s)
               @ path_iso (iso_of_homeo (homeo_of_iso s)) s idpath).
  Defined. (* data: the equivalence of paths and homeomorphisms, which the examples reduce *)

  (** Paths between topological spaces on sets are homeomorphisms. *)
  Definition equiv_path_homeo (X Y : top_precategory) : (X = Y) <~> Homeomorphism X Y
    := equiv_iso_homeo X Y oE Build_Equiv _ _ idtoiso (isunivalent_top X Y).

  Example equiv_path_homeo_idpath (X : top_precategory) (x : X)
    : equiv_path_homeo X X idpath x = x := idpath.

  Definition top_univalent_category : UnivalentCategory
    := Build_UnivalentCategory top_precategory isunivalent_top.

  Example top_univalent_category_ob : cat_ob top_univalent_category = SetSpace := idpath.

  Example isotoid_top_id (X : top_precategory)
    : isotoid isunivalent_top (iso_id X) = idpath X
    := @eissect _ _ _ (isunivalent_top X X) idpath.

End Univalent.
