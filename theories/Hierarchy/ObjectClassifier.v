(** The object classifier. Type families over [Y] are the maps into
    [Y] (the HoTT Book, first edition, Theorem 4.8.3, §4.8, p. 144:
    [equiv_sigma_fibration]), and the forgetful map from pointed types
    to types is an object classifier: the square from [sig P] to
    [pType] over [P : A -> Type] is a pullback (Theorem 4.8.4, p. 145:
    [ispullback_objectclassifier_square]). Pointed maps from a pointed
    type [Y] into the universe pointed at [F] are the bundles over [Y]
    with fibre [F] over the base point, and with [F] pointed, the
    pointed bundles with pointed fibre [F]; the same holds for a
    subuniverse [O] and bundles with [O]-local fibres, and when [Y] is
    connected the fibres away from the base point are [O]-local for
    free.

    Re-proved from Coq-HoTT (commit fd312335), module
    Universes.ObjectClassifier; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).
    Upstream's [pfiber] is in Pointed.pFiber, outside the core and of
    the later row "Pointed maps, ..." of section 32; here the pointed
    fibre of a pointed bundle is written out as [pslice_fiber].

    Contents:
    1. Bundles and type families
    2. The object classifier square
    3. Bundles with a given fibre
    4. The classifier for O-local types
    5. Examples

    Layer: Hierarchy.
    Dependencies: HoTT Basics, Types, HFiber, Limits.Pullback,
    Pointed (Core, pMap, pEquiv), Truncations (Core, Connectedness),
    Modalities.ReflectiveSubuniverse.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Limits.Pullback.
From HoTT Require Import Pointed.Core Pointed.pMap Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From HoTT Require Import Modalities.ReflectiveSubuniverse.

Local Open Scope pointed_scope.

(** * 1. Bundles and type families *)

(** The maps into [Y], "bundles over [Y]". *)
Definition Slice (Y : Type@{u}) := { X : Type@{u} & X -> Y }.
Definition pSlice (Y : pType@{u}) := { X : pType@{u} & X ->* Y }.

(** The pointed fibre of a pointed bundle over its base point
    (upstream's [pfiber p.2]). *)
Definition pslice_fiber {Y : pType} (p : pSlice Y) : pType
  := [hfiber p.2 (point Y), (point p.1; point_eq p.2)].

Definition sigma_fibration@{u v} {Y : Type@{u}} (P : Y -> Type@{u}) : Slice@{u v} Y
  := (sig@{u u} P; pr1).

Definition sigma_fibration_inverse {Y : Type@{u}} (p : Slice Y) : Y -> Type@{u}
  := hfiber p.2.

Theorem isequiv_sigma_fibration `{Univalence} {Y : Type}
  : IsEquiv (@sigma_fibration Y).
Proof.
  srapply isequiv_adjointify.
  - exact sigma_fibration_inverse.
  - intros [X p].
    srapply path_sigma; cbn.
    + exact (path_universe (equiv_fibration_replacement _)^-1%equiv).
    + apply transport_arrow_toconst_path_universe.
  - intro P.
    funext y; cbn.
    exact ((path_universe (@hfiber_fibration  _ y P))^).
Defined. (* data: the inverse of [sigma_fibration] *)

(** The HoTT Book's Theorem 4.8.3. *)
Definition equiv_sigma_fibration `{Univalence} {Y : Type@{u}}
  : (Y -> Type@{u}) <~> { X : Type@{u} & X -> Y }
  := Build_Equiv _ _ _ isequiv_sigma_fibration.

(** * 2. The object classifier square *)

(** The universal map is the forgetful map [pointed_type : pType -> Type]. *)
Local Definition topmap {A : Type} (P : A -> Type) (e : sig P) : pType
  := [P e.1, e.2].

(** The square commutes definitionally. *)
Definition objectclassifier_square {A : Type} (P : A -> Type)
  : P o pr1 == pointed_type o (topmap P)
  := fun e : sig P => idpath (P e.1).

(** The HoTT Book's Theorem 4.8.4. *)
Theorem ispullback_objectclassifier_square {A : Type} (P : A -> Type)
  : IsPullback (objectclassifier_square P).
Proof.
  srapply isequiv_adjointify.
  - intros [a [F p]].
    exact (a; transport idmap p^ (point F)).
  - intros [a [[T t] p]]; cbn in p.
    refine (path_sigma' _ (idpath a) _).
    by induction p.
  - reflexivity.
Defined. (* data: the inverse of the gap map *)

(** * 3. Bundles with a given fibre *)

(** Bundles over [Y] with fibre [F] are pointed maps into the universe
    pointed at [F]. *)
Proposition equiv_sigma_fibration_p@{u v +} `{Univalence} {Y : pType@{u}} {F : Type@{u}}
  : (Y ->* [Type@{u}, F]) <~> { p : Slice@{u v} Y & hfiber p.2 (point Y) <~> F }.
Proof.
  refine (_ oE (issig_pmap _ _)^-1).
  srapply (equiv_functor_sigma' equiv_sigma_fibration); intro P; cbn.
  refine (_ oE (equiv_path_universe@{u u v} _ _)^-1%equiv).
  refine (equiv_functor_equiv _ equiv_idmap).
  apply hfiber_fibration.
Defined. (* data: an equivalence *)

(** With [F] pointed, the right-hand side is the pointed bundles with
    pointed fibre [F]. *)
Lemma equiv_pfiber_fibration_pfibration@{u v} {Y F : pType@{u}}
  : { p : Slice@{u v} Y & hfiber p.2 (point Y) <~> F}
      <~> { p : pSlice@{u v} Y & pslice_fiber p <~>* F }.
Proof.
  equiv_via
    (sig@{v u} (fun X : Type@{u} =>
                  { x : X &
                        { p : X -> Y &
                                  { eq : p x = point Y &
                                         { e : hfiber p (point Y) <~> F
                                               & e^-1 (point F) = (x; eq) } } } })).
  - refine (_ oE _).
    + do 5 (rapply equiv_functor_sigma_id; intro).
      apply equiv_path_sigma.
    + cbn; make_equiv_contr_basedpaths.
  - refine (_ oE _).
    2: { do 5 (rapply equiv_functor_sigma_id; intro).
         exact (equiv_path_inverse _ _ oE equiv_moveL_equiv_M _ _). }
    make_equiv.
Defined. (* data: an equivalence *)

Definition equiv_sigma_pfibration@{u v +} `{Univalence} {Y F : pType@{u}}
  : (Y ->* [Type@{u}, F]) <~> { p : pSlice@{u v} Y & pslice_fiber p <~>* F}
  := equiv_pfiber_fibration_pfibration oE equiv_sigma_fibration_p.

(** * 4. The classifier for O-local types *)

(** Families of [O]-local types are bundles with [O]-local fibres. *)
Theorem equiv_sigma_fibration_O@{u v} `{Univalence} {O : Subuniverse} {Y : Type@{u}}
  : (Y -> Type_@{u v} O) <~> { p : { X : Type@{u} & X -> Y } & MapIn O p.2 }.
Proof.
  refine (_ oE (equiv_sig_coind@{u v u v v v u} _ _)^-1).
  apply (equiv_functor_sigma'@{v u v v v v} equiv_sigma_fibration@{u v}); intro P; cbn.
  rapply equiv_forall_inO_mapinO_pr1.
Defined. (* data: an equivalence *)

(** Pointed maps into [Type_ O] pointed at an [O]-local [F] are the
    [O]-local bundles with fibre [F] over the base point. *)
Proposition equiv_sigma_fibration_Op@{u v +} `{Univalence} {O : Subuniverse}
            {Y : pType@{u}} {F : Type@{u}} `{inO : In O F}
  : (Y ->* [Type_ O, (F; inO)])
      <~> { p : { q : Slice@{u v} Y & MapIn O q.2 } & hfiber p.1.2 (point Y) <~> F }.
Proof.
  refine (_ oE (issig_pmap _ _)^-1); cbn.
  srapply (equiv_functor_sigma' equiv_sigma_fibration_O); intro P; cbn.
  refine (_ oE (equiv_path_sigma_hprop _ _)^-1%equiv); cbn.
  refine (_ oE (equiv_path_universe _ _)^-1%equiv).
  refine (equiv_functor_equiv _ equiv_idmap).
  exact (hfiber_fibration (point Y) _).
Defined. (* data: an equivalence *)

(** Over a connected base the fibres are [O]-local because [F] is. *)
Proposition equiv_sigma_fibration_Op_connected@{u v +} `{Univalence} {O : Subuniverse}
            {Y : pType@{u}} `{IsConnected 0 Y} {F : Type@{u}} `{inO : In O F}
  : (Y ->* [Type_ O, (F; inO)])
       <~> { p : Slice@{u v} Y & hfiber p.2 (point Y) <~> F }.
Proof.
  refine (_ oE equiv_sigma_fibration_Op).
  refine (_ oE (equiv_sigma_assoc' _ (fun p _ => hfiber p.2 (point Y) <~> F))^-1%equiv).
  srapply equiv_functor_sigma_id; intro; cbn.
  refine (_ oE equiv_sigma_symm0 _ _).
  apply equiv_sigma_contr; intro e.
  rapply contr_inhabited_hprop.
  rapply conn_point_elim.
  exact (inO_equiv_inO F e^-1).
Defined. (* data: an equivalence *)

(** With [F] pointed: pointed bundles with [O]-local fibres and pointed
    fibre [F]. *)
Proposition equiv_sigma_pfibration_O `{Univalence} (O : Subuniverse)
            {Y F : pType} `{inO : In O F}
  : (Y ->* [Type_ O, (pointed_type F; inO)])
      <~> { p : { q : pSlice Y & MapIn O q.2 } & pslice_fiber p.1 <~>* F }.
Proof.
  refine (_ oE equiv_sigma_fibration_Op).
  refine (_ oE equiv_sigma_symm' _ (fun q => hfiber q.2 (point Y) <~> F)).
  refine (equiv_sigma_symm' (fun q => pslice_fiber q <~>* F) _ oE _).
  by rapply (equiv_functor_sigma' equiv_pfiber_fibration_pfibration).
Defined. (* data: an equivalence *)

(** Over a connected base: exactly the pointed bundles with pointed
    fibre [F]. *)
Definition equiv_sigma_pfibration_O_connected@{u v +} `{Univalence} (O : Subuniverse)
          {Y F : pType@{u}} `{IsConnected 0 Y} `{inO : In O F}
  : (Y ->* [Type_ O, (pointed_type F; inO)])
      <~> { p : pSlice@{u v} Y & pslice_fiber p <~>* F }
  := equiv_pfiber_fibration_pfibration oE equiv_sigma_fibration_Op_connected.

(** Over a connected base, pointed maps into [Type_ O] are pointed maps
    into the universe. *)
Definition equiv_pmap_typeO_type_connected `{Univalence} {O : Subuniverse}
      {Y : pType@{u}} `{IsConnected 0 Y} {F : Type@{u}} `{inO : In O F}
  : (Y ->* [Type_ O, (F; inO)]) <~> (Y ->* [Type@{u}, F])
  := equiv_sigma_fibration_p^-1 oE equiv_sigma_fibration_Op_connected.

(** * 5. Examples *)

(** The bundle of a family is its first projection. *)
Example sigma_fibration_bool (P : Bool -> Type)
  : (sigma_fibration P).2 = pr1 := idpath.

(** The fibres of a bundle form its family. *)
Example sigma_fibration_inverse_fiber {Y : Type} (p : Slice Y) (y : Y)
  : sigma_fibration_inverse p y = hfiber p.2 y := idpath.

(** The pointed fibre of the identity bundle on [Y] is pointed at
    [(point Y; 1)]. *)
Example pslice_fiber_point (Y : pType)
  : point (pslice_fiber (Y; pmap_idmap)) = (point Y; idpath) := idpath.
