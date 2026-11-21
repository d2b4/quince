(** Evaluation fibrations and self-maps. The self-maps of a type,
    pointed at the identity ([selfmaps]); evaluation at the base point
    ([ev]); the evaluation fibration of a map [f : X -> A], evaluation
    at the base point on the component of [f] in [X -> A] ([evfib]),
    pointed when [f] is ([pevfib]), and its instance at the identity
    ([ev1]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.EvaluationFibration (17 lines); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions, over SyntheticHomotopy's [Cover].

    Contents:
    1. Evaluation fibrations
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.EvaluationFibration; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 17 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core Pointed.Core.
From Quince.SyntheticHomotopy Require Import Cover.

Local Open Scope pointed_scope.
Local Open Scope trunc_scope.

(** * 1. Evaluation fibrations *)

(** The type of unpointed self-maps of [A], pointed at the identity. *)
Definition selfmaps (A : Type) : pType := [A -> A, idmap].

(** The unrestricted evaluation map. *)
Definition ev (A : pType) : selfmaps A ->* A
  := Build_pMap (fun f : selfmaps A => f pt) idpath.

(** The evaluation fibration of an unpointed map [X -> A]. *)
Definition evfib {X : pType} {A : Type} (f : X -> A) : comp (X -> A) (tr f) -> A
  := fun g => g.1 pt.

(** If [f] is pointed, then so is its evaluation fibration. *)
Definition pevfib {A X : pType} (f : X ->* A) : pcomp (X -> A) f ->* A
  := Build_pMap (fun g : pcomp (X -> A) f => g.1 pt) (point_eq f).

(** The evaluation map of the identity. *)
Definition ev1 (A : pType) := pevfib (A:=A) pmap_idmap.

(** * 2. Examples *)

Example ev_selfmaps_value (A : pType) (f : A -> A) : ev A f = f pt := idpath.

Example ev_basepoint (A : pType) : ev A pt = pt := idpath.

Example evfib_value {X : pType} {A : Type} (f : X -> A)
  : evfib f (f; idpath) = f pt := idpath.

Example pevfib_basepoint {A X : pType} (f : X ->* A)
  : pevfib f pt = f pt := idpath.

Example ev1_basepoint (A : pType) : ev1 A pt = pt := idpath.
