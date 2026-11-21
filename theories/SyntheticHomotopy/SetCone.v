(** Cones of sets: for a map [f : A -> B] of sets, [setcone f] is
    the 0-truncated pushout of [f] and [A -> Unit], the set [B] with
    the image of [f] collapsed to a point, [setcone_point f].
    SetEpi uses it to show that epimorphisms of sets are surjective.

    Re-proved from Coq-HoTT (commit fd312335), module HIT.SetCone; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Set cones
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.HIT.SetCone; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 10 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Truncations.Core.

Local Open Scope path_scope.

(** * 1. Set cones *)

Section SetCone.
  Context {A B : HSet} (f : A -> B).

  (** The cone of [f] in sets: [B] with the image of [f] collapsed to
      a point. *)
  Definition setcone := Trunc 0 (Pushout@{_ _ Set _} f (const_tt A)).

  #[export] Instance istrunc_setcone : IsHSet setcone := _.

  (** The cone point. *)
  Definition setcone_point : setcone := tr (push (inr tt)).
End SetCone.

(** * 2. Examples *)

(** The cone of the identity of [Bool] has its cone point. *)
Example setcone_point_bool
  : setcone (A := Build_HSet Bool) (B := Build_HSet Bool) idmap
  := setcone_point _.

(** A point of [B] gives a point of the cone, and so does the cone
    point; on the cone of the identity of [Unit] they are equal. *)
Example setcone_unit_path `{Funext}
  : tr (push (inl tt)) = setcone_point (A := Build_HSet Unit) (B := Build_HSet Unit) idmap
  := ap tr (pglue tt).
