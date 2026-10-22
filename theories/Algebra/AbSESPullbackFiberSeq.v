(** The fibre of pulling back along a sequence's projection. For
    [E : AbSES C B], pulling back along the projection [E -> C] and
    then along the inclusion [B -> E] is a complex, so each sequence on
    [C] gives a point of the fibre of pulling back along the inclusion
    over the split sequence. Here that map [cxfib'] is in terms of path
    data, agrees with the complex's own map into the fibre, and the
    paths between two points of its fibres are path data between their
    sequences.

    Re-proved from Coq-HoTT Algebra.AbSES.PullbackFiberSequence
    ([cxfib'] to [equiv_path_hfiber_cxfib']). Differences: the path
    data of [cxfib'] is the component of
    [AbSESPullbackComplex.iscomplex_abses_pullback'], so Coq-HoTT's
    [pr2_cxfib'] is not needed; Quince's [iscomplex_pullback_abses]
    wraps that transformation in two pointwise identities, which
    [eq_cxfib_cxfib'] removes.

    Contents:
    1. The map into the fibre
    2. Its fibres
    3. Paths in its fibres

    Layer: Algebra.
    Dependencies: GroupHom, AbGroupPath, AbSES, AbSESPath, AbSESWild,
    AbSESPathData, AbSESPullback, AbSESPullbackFunctor,
    AbSESPullbackLaws, AbSESPullbackComplex, AbSESPullbackFiber;
    Categories WildCore, WildStrong, WildGroupoid,
    WildBasepointFunctor, WildNatTrans, WildNatEquiv; Hierarchy
    Operations, Notations, Monoid, Group, AlgebraStructures; HoTT
    Basics, Types, Pointed.Core, Homotopy.ExactSequence.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Homotopy.ExactSequence.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore WildStrong WildGroupoid WildBasepointFunctor
  WildNatTrans WildNatEquiv.
From Quince.Algebra Require Import GroupHom AbGroupPath AbSES AbSESPath AbSESWild AbSESPathData
  AbSESPullback AbSESPullbackFunctor AbSESPullbackLaws AbSESPullbackComplex AbSESPullbackFiber.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

Section CxFib.

  Context {A B C : AbGroup} (E : AbSES C B).

  (** * 1. The map into the fibre *)

  Definition cxfib' (Y : AbSES C A)
    : graph_hfiber (abses_pullback (A := A) (abses_inclusion E)) (abses_split B A)
    := (abses_pullback (abses_projection E) Y;
        (iscomplex_abses_pullback' (abses_inclusion E) (abses_projection E)
           (iscomplex_abses E)).1 Y).

  (** The complex's map into the fibre, read through path data. *)
  Definition eq_cxfib_cxfib' `{Univalence} (U : AbSES C A)
    : cxfib (iscomplex_pullback_abses E) U = equiv_hfiber_abses _ _ (cxfib' U).
  Proof.
    srapply path_sigma; [reflexivity |].
    exact (concat_p1 _ @ concat_1p _).
  Defined. (* data: a path of fibre points, read by equiv_hfiber_cxfib' *)

  (** * 2. Its fibres *)

  Context (F : AbSES E A) (p : abses_pullback (abses_inclusion E) F $-> abses_split B A).

  (** The fibre of [cxfib'] over [(F; p)], as path data. *)
  Definition hfiber_cxfib' : Type
    := {Y : AbSES C A & hfiber_abses_path (cxfib' Y) (F; p)}.

  Definition equiv_hfiber_cxfib' `{Univalence}
    : hfiber_cxfib' <~> hfiber (cxfib (iscomplex_pullback_abses E))
                           (equiv_hfiber_abses _ (abses_split B A) (F; p)).
  Proof.
    srapply equiv_functor_sigma_id; intro U; lazy beta.
    refine (_ oE equiv_hfiber_abses_pullback _ _ _).
    refine (_ oE equiv_ap' (equiv_hfiber_abses _ (abses_split B A)) _ _).
    apply equiv_concat_l.
    apply eq_cxfib_cxfib'.
  Defined. (* data: an equivalence, read by AbSESPullbackExact *)

  (** * 3. Paths in its fibres *)

  (** Path data between the sequences, carrying the one point's path
      data to the other's. *)
  Definition path_hfiber_cxfib' (X Y : hfiber_cxfib') : Type
    := {q0 : X.1 $-> Y.1 & (fmap (abses_pullback (abses_projection E)) q0)^$ $@ X.2.1 $-> Y.2.1}.

  Definition transport_hfiber_abses_path_cxfib'_l `{Univalence} (U V : hfiber_cxfib')
    (q : U.1 = V.1)
    : (transport (fun Y : AbSES C A => hfiber_abses_path (cxfib' Y) (F; p)) q U.2).1
      = fmap (abses_pullback (abses_projection E)) (equiv_path_abses_iso^-1 q^) $@ U.2.1.
  Proof.
    destruct U as [U u], V as [V v]; cbn in q; destruct q.
    apply path_mor; intro e; simpl.
    apply (ap u.1.1); apply path_sigma_hprop; reflexivity.
  Defined. (* data: a path of path data, read by equiv_path_hfiber_cxfib' *)

  Definition equiv_path_hfiber_cxfib' `{Univalence} (U V : hfiber_cxfib')
    : path_hfiber_cxfib' U V <~> U = V.
  Proof.
    refine (equiv_path_sigma _ _ _ oE _).
    snapply (equiv_functor_sigma' equiv_path_abses_iso); intro q; lazy beta.
    refine (equiv_path_sigma_hprop _ _ oE _).
    refine (equiv_concat_l (transport_hfiber_abses_path_cxfib'_l U V _) _ oE _).
    refine (equiv_concat_l _ _ oE _).
    { refine (ap (fun x => fmap (abses_pullback (abses_projection E)) x $@ _) _ @ _).
      { refine (ap _ (abses_path_data_V q) @ _). apply eissect. }
      exact (ap (fun x => x $@ _) (gpd_strong_1functor_V _ _)). }
    exact (Build_Equiv _ _ path_mor _).
  Defined. (* data: an equivalence, read by AbSESPullbackExact *)

End CxFib.

Example cxfib'_pr1 {A B C : AbGroup} (E : AbSES C B) (Y : AbSES C A)
  : (cxfib' E Y).1 = abses_pullback (abses_projection E) Y
  := idpath.

Example hfiber_cxfib'_unfold {A B C : AbGroup} (E : AbSES C B) (F : AbSES E A)
  (p : abses_pullback (abses_inclusion E) F $-> abses_split B A)
  : hfiber_cxfib' E F p = {Y : AbSES C A & hfiber_abses_path (cxfib' E Y) (F; p)}
  := idpath.

