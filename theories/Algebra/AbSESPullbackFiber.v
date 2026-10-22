(** The fibres of pulling back short exact sequences, as path data.
    Under univalence a point of the fibre of a map into sequences is a
    sequence with path data to the target, and for pulling back along
    [f : B' -> B] the paths between two such points are path data
    between the sequences that carry the one point's path data to the
    other's.

    Re-proved from Coq-HoTT Algebra.AbSES.Pullback
    ([equiv_hfiber_abses] to [equiv_hfiber_abses_pullback]). Its four
    instances making [AbSES' B A] and [AbSES B A] functors of [B] on
    the opposite of the wild category of abelian groups wait for that
    wild category, which Quince does not define; [AbSESPullbackLaws]
    has their laws.

    Contents:
    1. Fibres as path data
    2. Paths in the fibres of pulling back

    Layer: Algebra.
    Dependencies: GroupHom, GroupPullback, AbPullback, AbGroupPath,
    AbSES, AbSESPath, AbSESWild, AbSESPathData, AbSESPullback,
    AbSESPullbackFunctor; Categories WildCore, WildStrong, WildGroupoid;
    Hierarchy Operations, Notations, Monoid, Group, AlgebraStructures;
    HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore WildStrong WildGroupoid.
From Quince.Algebra Require Import GroupHom GroupPullback AbPullback AbGroupPath AbSES AbSESPath
  AbSESWild AbSESPathData AbSESPullback AbSESPullbackFunctor.

Local Open Scope wild_scope.

(** * 1. Fibres as path data *)

Definition equiv_hfiber_abses `{Univalence} {X : Type} {A B : AbGroup}
  (f : X -> AbSES B A) (E : AbSES B A)
  : graph_hfiber f E <~> hfiber f E
  := equiv_functor_sigma_id (fun _ => equiv_path_abses_iso).

Example equiv_hfiber_abses_pr1 `{Univalence} {X : Type} {A B : AbGroup}
  (f : X -> AbSES B A) (E : AbSES B A) (x : graph_hfiber f E)
  : (equiv_hfiber_abses f E x).1 = x.1
  := idpath.

(** * 2. Paths in the fibres of pulling back *)

Section Fiber.

  Context {A B B' : AbGroup} {f : B' -> B} `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}.

  (** Path data [U.1 -> V.1] carrying [U.2] to [V.2]. *)
  Definition hfiber_abses_path {X : AbSES B' A} (U V : graph_hfiber (abses_pullback f) X)
    : Type
    := {p : U.1 $-> V.1 & (fmap (abses_pullback f) p)^$ $@ U.2 $-> V.2}.

  Definition transport_path_data_hfiber_abses_pullback_l `{Univalence}
    {Y : AbSES B' A} {X0 : graph_hfiber (abses_pullback f) Y} {X1 : AbSES B A} (p : X0.1 = X1)
    : transport (fun x : AbSES B A => abses_pullback f x $-> Y) p X0.2
      = fmap (abses_pullback f) (equiv_path_abses_iso^-1 p^) $@ X0.2.
  Proof.
    destruct p.
    apply path_mor; intro e; cbn.
    apply (ap (X0.2).1); apply path_sigma_hprop; reflexivity.
  Defined. (* data: a path of path data, read by equiv_hfiber_abses_pullback *)

  Definition equiv_hfiber_abses_pullback `{Univalence} (Y : AbSES B' A)
    (U V : graph_hfiber (abses_pullback f) Y)
    : hfiber_abses_path U V <~> U = V.
  Proof.
    refine (equiv_path_sigma _ _ _ oE _).
    snapply (equiv_functor_sigma' equiv_path_abses_iso); intro p; lazy beta.
    refine (equiv_concat_l _ _ oE _).
    { refine (transport_path_data_hfiber_abses_pullback_l _ @ _).
      refine (ap (fun x => fmap (abses_pullback f) x $@ _) _ @ _).
      { refine (ap _ (abses_path_data_V p) @ _). apply eissect. }
      exact (ap (fun x => x $@ _) (gpd_strong_1functor_V _ _)). }
    exact (Build_Equiv _ _ path_mor _).
  Defined. (* data: an equivalence, computed with *)

End Fiber.

Example hfiber_abses_path_unfold {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} {X : AbSES B' A}
  (U V : graph_hfiber (abses_pullback f) X)
  : hfiber_abses_path U V = {p : U.1 $-> V.1 & (fmap (abses_pullback f) p)^$ $@ U.2 $-> V.2}
  := idpath.
