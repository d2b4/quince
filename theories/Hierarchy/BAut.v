(** [BAut X], the type of types merely equal to [X]: the component of
    [X] in the universe, pointed at [X]. Its paths are equivalences
    ([path_baut], under univalence), with transport along them the
    equivalence itself; the tactic [baut_reduce] replaces each element
    of [BAut X] by [X] when proving a proposition. If [X] is an
    [(n+1)]-type, [BAut X] is an [(n+2)]-type, and each of its elements
    is as truncated as [X]; multiplying by a fixed type [A] is a map
    [BAut X -> BAut (X * A)], acting on paths by [equiv_functor_prod_r].

    Re-proved from Coq-HoTT (commit fd312335), module Universes.BAut,
    lines 1–97; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md). Its centers are
    Hierarchy/BAutCenter, its classifying maps Hierarchy/BAutClassifying.

    Contents:
    1. Basics
    2. Truncation
    3. Multiplying by a fixed type
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Universes.BAut (lines 1–97); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 78 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Truncations.Core Truncations.Connectedness.

Local Open Scope type_scope.
Local Open Scope path_scope.

(** * 1. Basics *)

(** [BAut X] is connected, by [is0connected_component], and any two
    points are merely equal, by [merely_path_component]. *)
Definition BAut (X : Type@{u}) := { Z : Type@{u} & merely (Z = X) }.

Coercion BAut_pr1 X : BAut X -> Type := pr1.

Instance ispointed_baut {X : Type} : IsPointed (BAut X) := (X; tr 1).

(** The pointed version; the coercion [BAut_pr1] does not apply when
    [BAut X] is a [pType]. *)
Definition pBAut (X : Type) : pType
  := Build_pType (BAut X) _.

Definition path_baut `{Univalence} {X} (Z Z' : BAut X)
: (Z <~> Z') <~> (Z = Z' :> BAut X)
  := equiv_path_sigma_hprop _ _ oE equiv_path_universe _ _.

Definition ap_pr1_path_baut `{Univalence} {X}
           {Z Z' : BAut X} (f : Z <~> Z')
: ap (BAut_pr1 X) (path_baut Z Z' f) = path_universe f.
Proof.
  unfold path_baut, BAut_pr1; simpl.
  apply ap_pr1_path_sigma_hprop.
Qed.

Definition transport_path_baut `{Univalence} {X}
           {Z Z' : BAut X} (f : Z <~> Z') (z : Z)
: transport (fun (W:BAut X) => W) (path_baut Z Z' f) z = f z.
Proof.
  refine (transport_compose idmap (BAut_pr1 X) _ _ @ _).
  refine (_ @ transport_path_universe f z).
  apply ap10, ap, ap_pr1_path_baut.
Qed.

(** When proving a proposition, replace every assumed element of
    [BAut X] by [X] itself. Through [merely_path_component] this needs
    no univalence. *)
Ltac baut_reduce :=
  progress repeat
    match goal with
      | [ Z : BAut ?X |- _ ]
        => let Zispoint := fresh "Zispoint" in
           assert (Zispoint := merely_path_component (point (BAut X)) Z);
           revert Zispoint;
           refine (@Trunc_ind _ _ _ _ _);
           intro Zispoint;
           destruct Zispoint
    end.

(** * 2. Truncation *)

(** If [X] is an [n.+1]-type, then [BAut X] is an [n.+2]-type. *)
Instance trunc_baut `{Univalence} {n X} `{IsTrunc n.+1 X}
: IsTrunc n.+2 (BAut X).
Proof.
  apply istrunc_S.
  intros Z W.
  baut_reduce.
  exact (@istrunc_equiv_istrunc _ _ (path_baut _ _) n.+1 _).
Qed.

(** If [X] is truncated, then so is every element of [BAut X]. *)
Instance trunc_el_baut {n X} `{Funext} `{IsTrunc n X} (Z : BAut X)
  : IsTrunc n Z
  := ltac:(by baut_reduce).

(** * 3. Multiplying by a fixed type *)

Definition baut_prod_r (X A : Type)
  : BAut X -> BAut (X * A)
  := fun Z:BAut X =>
       (Z * A ; Trunc_functor (-1) (ap (fun W => W * A)) (pr2 Z))
       : BAut (X * A).

Definition ap_baut_prod_r `{Univalence} (X A : Type)
           {Z W : BAut X} (e : Z <~> W)
  : ap (baut_prod_r X A) (path_baut Z W e)
    = path_baut (baut_prod_r X A Z) (baut_prod_r X A W) (equiv_functor_prod_r e).
Proof.
  cbn.
  apply moveL_equiv_M; cbn; unfold pr1_path.
  rewrite <- (ap_compose (baut_prod_r X A) pr1 (path_sigma_hprop Z W _)).
  rewrite <- ((ap_compose pr1 (fun Z => Z * A) (path_sigma_hprop Z W _))^).
  rewrite ap_pr1_path_sigma_hprop.
  apply moveL_equiv_M; cbn.
  apply ap_prod_r_path_universe.
Qed.

(** * 4. Examples *)

(** The base point of [BAut X] is [X]. *)
Example baut_point_bool : BAut_pr1 Bool (point (pBAut Bool)) = Bool := idpath.

(** Multiplying the base point by [A] gives [X * A]. *)
Example baut_prod_r_point (X A : Type)
  : BAut_pr1 _ (baut_prod_r X A (point (BAut X))) = X * A := idpath.

(** Transport along [path_baut] of the swap of [Bool] is negation. *)
Example transport_path_baut_negb `{Univalence}
  : transport (fun W : BAut Bool => W)
      (path_baut (point (BAut Bool)) (point (BAut Bool)) equiv_negb) true = false
  := @transport_path_baut _ Bool (point (BAut Bool)) (point (BAut Bool)) equiv_negb true.
