(** Pulling back along a short exact sequence is exact. For
    [E : AbSES C B], pulling back sequences along [E]'s projection and
    then along its inclusion is an exact sequence of pointed types
    [AbSES C A -> AbSES E A -> AbSES B A], exact in the strongest sense:
    each fibre of the map into the fibre is contractible. The centre is
    the descended sequence of [AbSESPullbackPreimage]; any other point
    of the fibre has path data to it.

    Re-proved from Coq-HoTT Algebra.AbSES.PullbackFiberSequence
    ([hfiber_cxfib'_inhabited] to [isexact_abses_pullback]).
    Differences: the 2-cells, homotopies of maps of middles, are
    checked at [p⁻¹ y] for [y] in the split sequence, which moves
    every inverse onto a point, where Coq-HoTT moves them with
    [gpd_moveR_Vh] and [gpd_moveL_hM] and splits [A × B] by
    [equiv_ab_biprod_ind_homotopy].

    Contents:
    1. The centre of the fibre
    2. Path data to any point
    3. Exactness

    Layer: Algebra.
    Dependencies: GroupHom, KernelImage, QuotientGroup, Biproduct,
    GroupPullback, AbGroupPath, AbSES, AbSESPath, AbSESWild, AbSESPathData,
    AbSESMorphism, AbSESKernel, AbSESPullback, AbSESPullbackFunctor,
    AbSESPullbackLaws, AbSESPullbackComplex, AbSESPullbackFiber,
    AbSESPullbackPreimage, AbSESPullbackFiberSeq; Categories WildCore,
    WildStrong, WildGroupoid; Hierarchy Operations, Notations, Monoid,
    Group, AlgebraStructures; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Pointed.Core, Homotopy.ExactSequence,
    Modalities.Identity.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Pointed.Core
  Homotopy.ExactSequence Modalities.Identity.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore WildStrong WildGroupoid.
From Quince.Algebra Require Import GroupHom KernelImage QuotientGroup Biproduct GroupPullback
  AbGroupPath AbSES AbSESPath AbSESWild AbSESPathData AbSESMorphism AbSESKernel AbSESPullback
  AbSESPullbackFunctor AbSESPullbackLaws AbSESPullbackComplex AbSESPullbackFiber
  AbSESPullbackPreimage AbSESPullbackFiberSeq.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

Section Exact.

  Context `{Univalence} {A B C : AbGroup} (E : AbSES C B) (F : AbSES E A)
    (p : abses_pullback (abses_inclusion E) F $-> abses_split B A).

  (** * 1. The centre of the fibre *)

  Definition hfiber_cxfib'_inhabited : hfiber_cxfib' E F p.
  Proof.
    exists (abses_pullback_trivial_preimage E F p).
    srefine ((abses_pullback_trivial_preimage_pullback' E F p)^$; _).
    intro x.
    set (s := abses_pullback_trivial_preimage_pullback' E F p).
    set (P := abses_pullback_trivial_preimage E F p) in *.
    pose (X := fmap (abses_pullback (A := A) (abses_inclusion E)) s).
    (** At [x = p⁻¹ y], every inverse is applied to a point. *)
    revert x; srefine (equiv_ind (abgroup_iso_inverse p.1) _ _); intro y.
    refine (_ @ (eisretr p.1 y)^).
    refine (moveR_equiv_V _ _ _).
    refine (ap (fun w => ((abses_pullback_phomotopic' _ _ (iscomplex_abses E)).1 P).1
                           (((abses_pullback_pcompose' (abses_inclusion E)
                                (abses_projection E)).1 P).1 w))
              (_ : _ = X.1 (abgroup_iso_inverse p.1 y)) @ _).
    { apply moveR_equiv_V.
      generalize (abgroup_iso_inverse p.1 y); intros [[f b] q].
      apply path_sigma_hprop. apply path_prod'; [| reflexivity].
      exact (eissect s.1 f)^. }
    destruct y as [a b]. apply path_sigma_hprop. simpl. apply path_prod'.
    2: exact (snd (p^$).2 (a, b))^.
    exact (abses_pullback_trivial_preimage_class E F p a b).
  Defined. (* data: the centre of the fibre, read by contr_hfiber_cxfib' *)

  (** * 2. Path data to any point *)

  (** For [(Y; Q)] in the fibre, [Q⁻¹] sends the [F]-part of
      [p⁻¹ (a, b)] to a point over [i a]. *)
  Lemma hfiber_cxfib'_pr1 (Y : hfiber_cxfib' E F p) (a : A) (b : B)
    : grp_pullback_pr1 _ _ ((Y.2.1.1)^-1 (grp_pullback_pr1 (abses_projection F)
                                            (abses_inclusion E) ((p.1)^-1 (a, b))))
      = abses_inclusion Y.1 a.
  Proof.
    destruct Y as [Y [r Q]]; simpl.
    pose proof (Q ((p.1)^-1 (a, b))) as e.
    set (x := (p.1)^-1 (a, b)) in *.
    pose (k := ((abses_pullback_pconst' (A := A) (B := C) (B' := B)).1 Y).1).
    (** Clear the inverse of the split sequence's path data. *)
    pose proof ((eisretr k _)^ @ ap k e) as e1; clear e.
    (** Name the inverse of [fmap r] applied to [x]. *)
    match type of e1 with context [ equiv_fun ?W x ] =>
      let T := type of (W x) in
      tryif (unify T (abgroup_carrier (abses_split B A))) then fail
      else pose proof (eissect W x) as ez end.
    refine (ap (fun w => grp_pullback_pr1 _ _ ((r.1)^-1 w))
              (ap (grp_pullback_pr1 (abses_projection F) (abses_inclusion E)) ez)^ @ _).
    refine (ap (grp_pullback_pr1 _ _) (eissect r.1 _) @ _).
    refine (ap (fun w => fst w.1) e1 @ _).
    exact (ap (fun w => fst (k w).1) (eisretr p.1 (a, b))).
  Qed.

  (** [[f] ↦ pr1 (Q⁻¹ f)], well defined by [hfiber_cxfib'_pr1]. *)
  Definition hfiber_cxfib'_induced_map (Y : hfiber_cxfib' E F p)
    : abses_pullback_trivial_preimage E F p -> Y.1.
  Proof.
    refine (quotient_rec (image (abses_pullback_inclusion_transpose_map E F p))
              (grp_pullback_pr1 _ _ o (Y.2.1.1)^-1)
              (IsGroupHom0 := isgrouphom_compose (abgroup_iso_inverse Y.2.1.1) _) _).
    intros f q; strip_truncations; destruct q as [b q]; destruct q.
    exact (hfiber_cxfib'_pr1 Y (abgroup_unit A) b @ grouphom_unit _).
  Defined. (* data: a map of middles, computed with *)

  Definition hfiber_cxfib'_induced_path'0 (Y : hfiber_cxfib' E F p)
    : abses_pullback_trivial_preimage E F p $-> Y.1.
  Proof.
    apply abses_path_data_to_iso.
    snrefine (hfiber_cxfib'_induced_map Y; (_, _, _)).
    - unfold hfiber_cxfib'_induced_map; exact _.
    - intro a. exact (ap (grp_pullback_pr1 _ _) (fst (Y.2.1^$).2 a)).
    - srapply Quotient_ind_hprop; intro f.
      exact (ap (abses_projection E) (snd (Y.2.1^$).2 f) @ (grp_pullback_commsq _ _ _)^).
  Defined. (* data: path data, read by hfiber_cxfib'_induced_path' *)

  Definition hfiber_cxfib'_induced_path' (Y : hfiber_cxfib' E F p)
    : path_hfiber_cxfib' E F p hfiber_cxfib'_inhabited Y.
  Proof.
    exists (hfiber_cxfib'_induced_path'0 Y).
    (** At [z = Q⁻¹ f], both inverses move to the right. *)
    intro z.
    revert z; srefine (equiv_ind (abgroup_iso_inverse Y.2.1.1) _ _); intro f.
    refine (_ @ (eisretr Y.2.1.1 f)^).
    refine (moveR_equiv_V _ _ _).
    refine (moveR_equiv_V _ _ _).
    apply path_sigma_hprop; snapply path_prod.
    1: reflexivity.
    exact (snd (Y.2.1^$).2 f)^.
  Defined. (* data: path data in the fibre, read by contr_hfiber_cxfib' *)

  (** * 3. Exactness *)

  Global Instance contr_hfiber_cxfib' : Contr (hfiber_cxfib' E F p)
    := Build_Contr _ hfiber_cxfib'_inhabited
         (fun Y => equiv_path_hfiber_cxfib' E F p _ Y (hfiber_cxfib'_induced_path' Y)).

End Exact.

Example hfiber_cxfib'_inhabited_pr1 `{Univalence} {A B C : AbGroup} (E : AbSES C B)
  (F : AbSES E A) (p : abses_pullback (abses_inclusion E) F $-> abses_split B A)
  : (hfiber_cxfib'_inhabited E F p).1 = abses_pullback_trivial_preimage E F p
  := idpath.

Example hfiber_cxfib'_induced_map_class `{Univalence} {A B C : AbGroup} (E : AbSES C B)
  (F : AbSES E A) (p : abses_pullback (abses_inclusion E) F $-> abses_split B A)
  (Y : hfiber_cxfib' E F p) (f : F)
  : hfiber_cxfib'_induced_map E F p Y (ab_cokernel_map _ f)
    = grp_pullback_pr1 _ _ ((Y.2.1.1)^-1 f)
  := idpath.

(** [AbSES C A -> AbSES E A -> AbSES B A] is exact: the fibres of the
    map into the fibre are contractible. *)
Global Instance isexact_abses_pullback `{Univalence} {A B C : AbGroup} {E : AbSES C B}
  : IsExact purely (abses_pullback_pmap (A := A) (abses_projection E))
      (abses_pullback_pmap (abses_inclusion E)).
Proof.
  srapply Build_IsExact.
  1: apply iscomplex_pullback_abses.
  srapply (equiv_ind (equiv_hfiber_abses (abses_pullback (abses_inclusion E)) (abses_split B A))).
  intros [F p].
  rapply contr_equiv'.
  1: apply equiv_hfiber_cxfib'.
  apply contr_hfiber_cxfib'.
Defined. (* data: an exactness witness, computed with *)
