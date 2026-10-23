(** Maps into [BAut F] classify bundles with fibres merely equivalent
    to [F]. Being merely equivalent to [F] is a subuniverse, whose
    universe of local types is [BAut F]; so maps [Y -> BAut F] are
    bundles over [Y] all of whose fibres are merely [F], and pointed
    maps [Y ->* pBAut F] such bundles with a pointed equivalence from
    the pointed fibre to [F]. When [Y] is connected, pointed maps into
    [pBAut F] are pointed maps into the universe pointed at [F], and so
    the fibre sequences [F -> X -> Y].

    Re-proved from Coq-HoTT (commit fd312335), module Universes.BAut,
    lines 229–end (section ClassifyingMaps); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Upstream's [pfiber] is
    Hierarchy/PointedFiber's.

    Contents:
    1. Maps into BAut F classify bundles with fibre F
    2. Examples

    Layer: Hierarchy.
    Dependencies: HoTT Basics, Types, Pointed (Core, pMap, pEquiv),
    Truncations (Core, Connectedness), Modalities.ReflectiveSubuniverse,
    Homotopy.ExactSequence; Hierarchy/PointedFiber, ObjectClassifier,
    BAut.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pMap Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From HoTT Require Import Modalities.ReflectiveSubuniverse Homotopy.ExactSequence.
From Quince.Hierarchy Require Import PointedFiber ObjectClassifier BAut.

Local Open Scope type_scope.
Local Open Scope path_scope.

(** * 1. Maps into BAut F classify bundles with fibre F *)

Section ClassifyingMaps.

  (** The property of being merely equivalent to a given type [F] defines a subuniverse. *)
  Definition subuniverse_merely_equiv (F : Type) : Subuniverse.
  Proof.
    rapply (Build_Subuniverse (fun E => merely (E <~> F))).
    intros T U mere_eq f iseq_f.
    strip_truncations.
    pose (feq:=Build_Equiv _ _ f iseq_f).
    exact (tr (mere_eq oE feq^-1)).
  Defined. (* data: a subuniverse *)

  (** The universe of O-local types for [subuniverse_merely_equiv F] is equivalent to [BAut F]. *)
  Proposition equiv_baut_typeO `{Univalence} {F : Type}
    :  BAut F <~> Type_ (subuniverse_merely_equiv F).
  Proof.
    srapply equiv_functor_sigma_id; intro X; cbn.
    rapply Trunc_functor_equiv.
    exact (equiv_path_universe _ _)^-1%equiv.
  Defined. (* data: an equivalence *)

  (** Consequently, maps into [BAut F] correspond to bundles with fibers merely equivalent to [F]. *)
  Corollary equiv_map_baut_fibration `{Univalence} {Y : pType} {F : Type}
    : (Y -> BAut F) <~> { p : Slice Y & forall y:Y, merely (hfiber p.2 y <~> F) }.
  Proof.
    refine (_ oE equiv_postcompose' equiv_baut_typeO).
    refine (_ oE equiv_sigma_fibration_O).
    snapply equiv_functor_sigma_id; intro p.
    rapply equiv_functor_forall_id; intro y.
    by apply Trunc_functor_equiv.
  Defined. (* data: an equivalence *)

  (** The pointed version of [equiv_baut_typeO] above. *)
  Proposition pequiv_pbaut_typeOp@{u v +} `{Univalence} {F : Type@{u}}
    : pBAut@{u v} F <~>* [Type_ (subuniverse_merely_equiv F), (F; tr equiv_idmap)].
  Proof.
    snapply Build_pEquiv'; cbn.
    1: exact equiv_baut_typeO.
    by apply path_sigma_hprop.
  Defined. (* data: a pointed equivalence *)

  Definition equiv_pmap_pbaut_pfibration `{Univalence} {Y F : pType@{u}}
    : (Y ->* pBAut@{u v} F) <~> { p : { q : pSlice Y & forall y:Y, merely (hfiber q.2 y <~> F) } &
                                      pfiber p.1.2 <~>* F }
    := (equiv_sigma_pfibration_O (subuniverse_merely_equiv F))
         oE pequiv_pequiv_postcompose pequiv_pbaut_typeOp.

  (** When [Y] is connected, pointed maps into [pBAut F] correspond to maps into the universe sending the base point to [F]. *)
  Proposition equiv_pmap_pbaut_type_p `{Univalence}
              {Y : pType@{u}} {F : Type@{u}} `{IsConnected 0 Y}
    : (Y ->* pBAut F) <~> (Y ->* [Type@{u}, F]).
  Proof.
    refine (_ oE pequiv_pequiv_postcompose pequiv_pbaut_typeOp).
    exact equiv_pmap_typeO_type_connected.
  Defined. (* data: an equivalence *)

  (** When [Y] is connected, [pBAut F] classifies fiber sequences over [Y] with fiber [F]. *)
  Definition equiv_pmap_pbaut_pfibration_connected `{Univalence} {Y F : pType} `{IsConnected 0 Y}
    : (Y ->* pBAut F) <~> { X : pType & FiberSeq F X Y }
    := classify_fiberseq oE equiv_pmap_pbaut_type_p.

End ClassifyingMaps.

(** * 2. Examples *)

(** Being merely equivalent to [Bool] holds of [Bool]. *)
Example merely_equiv_bool : In (subuniverse_merely_equiv Bool) Bool
  := tr (equiv_idmap Bool).

(** [equiv_baut_typeO] keeps the underlying type. *)
Example equiv_baut_typeO_pr1 `{Univalence} (F : Type) (Z : BAut F)
  : (equiv_baut_typeO Z).1 = Z.1 := idpath.
