(** [O]-connected covers. For a reflective subuniverse [O], a type [X]
    and [x : O X], the [O]-connected cover of [X] at [x] is the fibre of
    [to O X] over [x]; at a point of [X] it is pointed. Covers commute
    with products and are functorial, as pointed types too. Path
    components are the covers for set truncation; a property that
    holds at a point holds on its whole component, so the component of
    an equivalence among equivalences is its component among maps.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Cover; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), so it is re-proved here.
    Upstream builds the pointed cover as [pfiber (pto O [X, x])] and its
    functoriality with [functor_pfiber] and [pto_O_natural], of
    Pointed.pFiber and Pointed.pModality (Hierarchy/PointedFiber and
    PointedModality); here the pointed fibre is written out, the same
    type and point by [O_pcover_pfiber], and one map
    [pfunctor_O_pcover_gen] gives both pointed functorialities.

    Contents:
    1. Covers and pointed covers
    2. Functoriality
    3. Components

    Layer: SyntheticHomotopy.
    Dependencies: HoTT Basics, Types, HFiber, Truncations.Core,
    Truncations.SeparatedTrunc, Pointed.Core, Pointed.pEquiv,
    Modalities.ReflectiveSubuniverse; Hierarchy PointedFiber,
    PointedModality.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Truncations.Core
  Truncations.SeparatedTrunc Pointed.Core Pointed.pEquiv
  Modalities.ReflectiveSubuniverse.
From Quince.Hierarchy Require Import PointedFiber PointedModality.

Local Open Scope pointed_scope.

(** * 1. Covers and pointed covers *)

(** The [O]-connected cover of [X] at [x : O X]. When [O] is a modality
    it is [O]-connected, by the kernel's [isconnected_hfiber_conn_map];
    its paths are [equiv_path_hfiber]. *)
Definition O_cover@{u} `{O : ReflectiveSubuniverse@{u}}
  (X : Type@{u}) (x : O X) : Type@{u}
  := hfiber (to O _) x.

(** At a point [x] of [X], the cover is pointed by [(x; 1)]. Upstream's
    [pfiber (pto O [X, x])], written out. *)
Definition O_pcover@{u} (O : ReflectiveSubuniverse@{u})
  (X : Type@{u}) (x : X) : pType@{u}
  := [hfiber (to O X) (to O X x), (x; idpath)].

Example O_pcover_point (O : ReflectiveSubuniverse) (X : Type) (x : X)
  : point (O_pcover O X x) = (x; idpath)
  := idpath.

(** It is upstream's pointed fibre of the pointed unit. *)
Example O_pcover_pfiber (O : ReflectiveSubuniverse) (X : Type) (x : X)
  : O_pcover O X x = pfiber (pto O [X, x])
  := idpath.

(** Covers commute with products. *)
Definition O_pcover_prod `{O : ReflectiveSubuniverse} {X Y : pType@{u}}
  : O_pcover O (X * Y) pt <~>* [(O_pcover O X pt) * (O_pcover O Y pt), _].
Proof.
  srapply Build_pEquiv'.
  { refine (_ oE equiv_functor_sigma_id _).
    2: intro; napply equiv_path_O_prod.
    napply equiv_sigma_prod_prod. }
  napply path_prod; cbn.
  all: snapply path_sigma'.
  1,3: exact idpath.
  all: cbn.
  all: by rewrite concat_p1, concat_Vp.
Defined. (* data: a pointed equivalence *)

(** * 2. Functoriality *)

(** A map [f : X -> Y] induces [O_cover X x -> O_cover Y (O_functor O f x)]. *)
Definition functor_O_cover@{u v} `{O : ReflectiveSubuniverse} {X Y : Type@{u}}
  (f : X -> Y) (x : O X) : O_cover@{u} X x -> O_cover@{u} Y (O_functor O f x)
  := functor_hfiber (f:=to O _) (g:=to O _)
       (h:=f) (k:=O_functor O f) (to_O_natural O f) x.

Example functor_O_cover_pr1 `{O : ReflectiveSubuniverse} {X Y : Type}
  (f : X -> Y) (x : O X) (c : O_cover X x)
  : (functor_O_cover f x c).1 = f c.1
  := idpath.

Definition equiv_functor_O_cover `{O : ReflectiveSubuniverse}
  {X Y : Type} (f : X -> Y) `{IsEquiv _ _ f} (x : O X)
  : O_cover X x <~> O_cover Y (O_functor O f x)
  := Build_Equiv _ _ (functor_O_cover f x) _.

(** Pointed functoriality, from any map [k] of reflections commuting
    with [f] up to [p]. Upstream's [functor_pfiber] at the square [p]. *)
Definition pfunctor_O_pcover_gen `{O : ReflectiveSubuniverse} {X Y : pType}
  (f : X ->* Y) (k : O X -> O Y) (p : k o to O X == to O Y o f)
  : O_pcover O X pt ->* O_pcover O Y pt.
Proof.
  srapply Build_pMap.
  - exact (functor_hfiber2 p (p pt @ ap (to O Y) (point_eq f))).
  - snapply path_sigma'.
    + exact (point_eq f).
    + lhs napply transport_paths_Fl.
      apply moveR_Vp.
      refine (_ @ (concat_p1 _)^).
      cbn.
      rewrite concat_p1.
      apply concat_V_pp.
Defined. (* data: a pointed map *)

Example pfunctor_O_pcover_gen_pr1 `{O : ReflectiveSubuniverse} {X Y : pType}
  (f : X ->* Y) (k : O X -> O Y) (p : k o to O X == to O Y o f)
  (c : O_pcover O X pt)
  : (pfunctor_O_pcover_gen f k p c).1 = f c.1
  := idpath.

Definition pfunctor_O_pcover `{O : ReflectiveSubuniverse} {X Y : pType}
  (f : X ->* Y) : O_pcover O X pt ->* O_pcover O Y pt
  := pfunctor_O_pcover_gen f (O_functor O f) (to_O_natural O f).

Definition pequiv_pfunctor_O_pcover `{O : ReflectiveSubuniverse} {X Y : pType}
  (f : X ->* Y) `{IsEquiv _ _ f} : O_pcover O X pt <~>* O_pcover O Y pt
  := Build_pEquiv (pfunctor_O_pcover f) _.

(** For truncations the square commutes by [idpath], which gives a
    simpler proof of pointedness (upstream's [ptr_natural]). *)
Definition pfunctor_pTr_pcover `{n : trunc_index} {X Y : pType}
  (f : X ->* Y) : O_pcover (Tr n) X pt ->* O_pcover (Tr n) Y pt
  := pfunctor_O_pcover_gen f (Trunc_functor n f) (fun _ => idpath).

Definition pequiv_pfunctor_pTr_pcover `{n : trunc_index}
  {X Y : pType} (f : X ->* Y) `{IsEquiv _ _ f}
  : O_pcover (Tr n) X pt <~>* O_pcover (Tr n) Y pt
  := Build_pEquiv (pfunctor_pTr_pcover f) _.

(** * 3. Components *)

(** Path components are the covers for set truncation. *)
Definition comp := O_cover (O:=Tr 0).
Definition pcomp := O_pcover (Tr 0).

Example comp_point {X : Type} (x : X) : comp X (tr x)
  := (x; idpath).

Definition pfunctor_pcomp {X Y : pType} := @pfunctor_pTr_pcover 0 X Y.
Definition pequiv_pfunctor_pcomp {X Y : pType}
  := @pequiv_pfunctor_pTr_pcover 0 X Y.

(** A property that holds at a point holds on its whole component. *)
Definition equiv_comp_property `{Univalence} {X : Type} (x : X)
  (P : X -> Type) `{forall x, IsHProp (P x)} (Px : P x)
  : comp (sig P) (tr (x; Px)) <~> comp X (tr x).
Proof.
  unfold comp, O_cover, hfiber. simpl.
  refine (_ oE (equiv_sigma_assoc _ _)^-1).
  apply equiv_functor_sigma_id; intro y.
  apply equiv_iff_hprop.
  - intros [py q].
    exact (ap (Trunc_functor _ pr1) q).
  - refine (equiv_ind (equiv_path_Tr _ _) _ _).
    apply Trunc_rec; intros p; induction p.
    exact (Px; idpath).
Defined. (* data: an equivalence *)

(** So the component of an equivalence among equivalences is its
    component among maps. *)
Definition equiv_comp_equiv_map `{Univalence} {A B : Type} (e : A <~> B)
  : comp (A <~> B) (tr e) <~> comp (A -> B) (tr (equiv_fun e)).
Proof.
  refine (_ oE equiv_functor_O_cover (issig_equiv _ _)^-1 _); cbn.
  rapply equiv_comp_property.
Defined. (* data: an equivalence *)
