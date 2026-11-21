(** Colimits of sets. A diagram [Dg] of sets of shape [G] has a
    colimit: the set quotient of its total type [{v : G & Dg v}] by the
    relation joining [(u, x)] to [(v, Dg e x)] along each edge
    [e : u -> v], with legs the classes [x ↦ [(v, x)]]. A cocone [K]
    factors through it by [[(v, x)] ↦ K_v x], well defined because [K]
    commutes with the edges, and uniquely by induction on the quotient.
    So the precategory of sets is cocomplete for shapes no larger than
    its universe, and every set-valued functor on a small precategory
    has a pointwise left Kan extension along any functor, the colimit
    one of Categories/LanColimit.
    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 3.1
    (page 12), whose condition for [Lan_J] to exist ([D] cocomplete)
    sets satisfy; the colimit is the usual quotient of the disjoint
    union, here Coq-HoTT's set quotient. UniMath's
    CategoryTheory.categories.HSET.Colimits ([ColimsHSET]) builds the
    same colimit and was read for the statement only.
    Contents:
    1. The colimit of a diagram of sets
    2. Sets are cocomplete
    Layer: Categories.
    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Functor PointwiseLan Diagram LanColimit.

(** * 1. The colimit of a diagram of sets *)

Section SetColimit.

  Context `{Funext} {G : PreGraph} (Dg : Diagram G hset_precategory).

  (** [(u, x) ~ (v, Dg e x)] for an edge [e : u -> v]. *)
  Definition set_colim_rel (p q : {v : G & dob Dg v}) : Type
    := {e : edge G p.1 q.1 & dmor Dg e p.2 = q.2}.

  Definition set_colim_ob : HSet := Build_HSet (Quotient set_colim_rel).

  Definition set_colim_cocone : Cocone Dg set_colim_ob.
  Proof.
    srefine (Build_Cocone G hset_precategory Dg set_colim_ob
               (fun v x => class_of set_colim_rel (v; x)) _).
    intros u v e. apply path_forall. intro x.
    exact (qglue (R := set_colim_rel) (a := (u; x)) (b := (v; dmor Dg e x)) (e; idpath))^.
  Defined. (* data: its legs are the classes *)

  Example set_colim_cocone_mor (v : G) (x : dob Dg v)
    : cocone_mor set_colim_cocone v x = class_of set_colim_rel (v; x) := idpath.

  (** The factorisation of a cocone, on classes. *)
  Definition set_colim_ext {c : HSet} (K : Cocone Dg c) : set_colim_ob -> c.
  Proof.
    srapply (Quotient_rec set_colim_rel c (fun p => cocone_mor K p.1 p.2)).
    intros [u x] [v y] [e p]. cbn in p |- *.
    exact ((ap10 (cocone_comm K e) x)^ @ ap (cocone_mor K v) p).
  Defined. (* data: the factorisation computes on classes *)

  Example set_colim_ext_class {c : HSet} (K : Cocone Dg c) (v : G) (x : dob Dg v)
    : set_colim_ext K (class_of set_colim_rel (v; x)) = cocone_mor K v x := idpath.

  Lemma iscolimcocone_set_colim : IsColimCocone set_colim_cocone.
  Proof.
    intros c K. srapply Build_Contr.
    - exact (set_colim_ext K; fun v => idpath).
    - intros [h e]. apply path_sigma_hprop. cbn.
      apply path_forall.
      srapply (Quotient_ind_hprop set_colim_rel). intros [v x].
      exact (ap10 (e v) x)^.
  Qed.

  Definition set_colimit : Colimit Dg
    := Build_Colimit G hset_precategory Dg set_colim_ob set_colim_cocone iscolimcocone_set_colim.

  Example set_colimit_ob : colim_ob set_colimit = set_colim_ob := idpath.

End SetColimit.

(** * 2. Sets are cocomplete *)

Definition cocomplete_hset `{Funext} : Cocomplete hset_precategory
  := fun G Dg => set_colimit Dg.

Example cocomplete_hset_ob `{Funext} (G : PreGraph) (Dg : Diagram G hset_precategory)
  : colim_ob (cocomplete_hset G Dg) = set_colim_ob Dg := idpath.

(** The colimit extension of a set-valued functor: its injection sends
    [u] to the class of [((a, g), u)]. *)
Example cocomplete_hset_lan_in `{Funext} {A C : PreCategory} (J : Functor A C)
  (F : Functor A hset_precategory) (a : A) (x : C) (g : hom (J a) x) (u : F a)
  : plan_in (cocomplete_pointwise_lan J cocomplete_hset F) g u
    = class_of (set_colim_rel (lan_diagram J F x)) ((a; g); u) := idpath.
