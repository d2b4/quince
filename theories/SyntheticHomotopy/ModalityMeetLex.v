(** The plus construction for two lex modalities [L] and [O]: it
    preserves path types, fibers, pullbacks and diagonals.  Assuming it
    inverts plus-connected embeddings (for stacks, roughly the local
    character of a Grothendieck topology), it lowers the separation
    level of [n]-separated types, so [n+2] applications reach the meet
    of [L] and [O], and such a type has a reflection into the meet.

    Re-proved from Coq-HoTT Modalities.Meet (lines 149-341), with
    upstream's definitions and proofs, [Plus] being [PlusRSU]
    (ModalityMeet).

    Contents:
    1. The plus construction of lex modalities

    Layer: SyntheticHomotopy.
    Dependencies: ModalityMeet, LexModality, LexReflective,
    SeparatedTypes; HoTT Basics, Types, Extensions, HFiber, Truncations,
    Homotopy.NullHomotopy, Limits.Pullback, Modalities.Descent.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Extensions HFiber Truncations.Core
  Truncations.SeparatedTrunc Truncations.Connectedness NullHomotopy
  Limits.Pullback.
From HoTT Require Import Modalities.Descent.
From Quince.SyntheticHomotopy Require Import SeparatedTypes LexModality
  LexReflective ModalityMeet.

Section LexMeet.
  Context (L O : Modality) `{Lex L} `{Lex O}.

  (** The plus construction, being a composite of two lex functors, is also
      lex.  Thus, it preserves path-types. *)
  Definition plus_path {X : Type} (x y : X)
    : PlusRSU L O (x = y) <~> (to_plus L O X x = to_plus L O X y).
  Proof.
    refine (equiv_path_O L (to O X x) (to O X y) oE _).
    apply equiv_O_functor.
    rapply equiv_path_O.
  Defined. (* data: the equivalence *)

  Definition plus_path_to_plus {X : Type} (x y : X)
    : plus_path x y o to_plus L O (x = y) == @ap _ _ (to_plus L O X) x y.
  Proof.
    intros p; unfold plus_path, to_plus, equiv_path_O, equiv_path_OO, path_OO.
    cbn.
    rewrite to_O_natural.
    rewrite O_rec_beta.
    rewrite (ap_compose (to O X) (to L (O X))).
    apply ap.
    apply O_rec_beta.
  Defined. (* data: the homotopy *)

  (** This implies that plus-connected types are closed under path-spaces. *)
  Definition plusconnected_path {X : Type} (x y : X)
             (pc : PlusConnected L O X) : PlusConnected L O (x = y).
  Proof.
    unfold PlusConnected in *.
    apply (cancelL_nullhomotopy_equiv _ (plus_path x y)).
    apply (nullhomotopy_homotopic (fun u => (plus_path_to_plus x y u)^)).
    apply nullhomotopy_ap; assumption.
  Qed.

  (** And hence plus-connected maps are closed under diagonals. *)
  Definition plusconnmap_diagonal {X Y : Type} (f : X -> Y)
    : PlusConnMap L O f -> PlusConnMap L O (diagonal f).
  Proof.
    intros pc p.
    refine (plusconnected_equiv L O (hfiber_diagonal f p)^-1 _).
    apply plusconnected_path, pc.
  Qed.

  (** The plus-construction also preserves fibers. *)
  Definition plus_hfiber {X Y : Type} (f : X -> Y) (y : Y)
    : PlusRSU L O (hfiber f y) <~> hfiber (plus_functor L O f) (to_plus L O Y y).
  Proof.
    refine (equiv_O_functor_hfiber L (O_functor O f) (to O Y y) oE _).
    apply equiv_O_functor.
    rapply equiv_O_functor_hfiber.
  Defined. (* data: the equivalence *)

  Definition plus_hfiber_to_plus {X Y : Type} (f : X -> Y) (y : Y)
    : plus_hfiber f y o to_plus L O (hfiber f y)
      == functor_hfiber (fun u => (to_plus_natural L O f u)^) y.
  Proof.
    intros [x q]; unfold plus_hfiber, to_plus.
    cbn.
    rewrite to_O_natural.
    rewrite O_functor_hfiber_natural.
    unfold O_functor_hfiber, functor_hfiber, functor_sigma; cbn.
    rewrite O_rec_beta; cbn.
    apply ap.
    unfold to_plus_natural.
    rewrite !inv_V, ap_pp, concat_p_pp.
    apply whiskerL.
    rewrite <- ap_compose.
    reflexivity.
  Defined. (* data: the homotopy *)

  (** And pullbacks. *)
  Definition equiv_plus_pullback {A B C : Type} (f : B -> A) (g : C -> A)
    : PlusRSU L O (Pullback f g) <~> Pullback (plus_functor L O f) (plus_functor L O g).
  Proof.
    refine (equiv_O_pullback L (O_functor O f) (O_functor O g) oE _).
    apply equiv_O_functor.
    rapply equiv_O_pullback.
  Defined. (* data: the equivalence *)

  (** And diagonals. *)
  Definition diagonal_plus_functor {A B : Type} (f : A -> B)
    : diagonal (plus_functor L O f) == equiv_plus_pullback f f o plus_functor L O (diagonal f).
  Proof.
    intros x.
    refine (diagonal_O_functor L (O_functor O f) x @ _).
    apply (ap (equiv_O_pullback L (O_functor O f) (O_functor O f))).
    refine (O_functor_homotopy L _ _ (diagonal_O_functor O f) x @ _).
    unfold plus_functor.
    exact (O_functor_compose L _ _ x).
  Defined. (* data: the homotopy *)

  (** Recall that a modality is characterized by connectedness of the units.
      Analogously, we can now prove that the plus-units are all
      plus-connected.  This is equivalently a sort of coherence axiom for
      the homotopy [wellpointed_plus], that when precomposed with [to_plus]
      it becomes [to_plus_natural]. *)
  Definition plusconnmap_to_plus (X : Type) : PlusConnMap L O (to_plus L O X).
  Proof.
    intros y; unfold PlusConnected.
    apply (cancelL_nullhomotopy_equiv _ (plus_hfiber (to_plus L O X) y)).
    apply (nullhomotopy_homotopic (fun u => (plus_hfiber_to_plus (to_plus L O X) y u)^)).
    unfold NullHomotopy, hfiber.
    unshelve refine ((y ; _) ; _).
    { symmetry; apply wellpointed_plus. }
    intros [x p]; destruct p.
    unfold functor_hfiber, functor_sigma; cbn.
    apply ap.
    rewrite inv_V, concat_p1.
    unfold wellpointed_plus.
    rewrite !O_indpaths_beta.
    rewrite inv_pp, ap_V, !inv_V.
    reflexivity.
  Qed.

  (** Recall also (from [nsep_iff_trunc_to_O]) that a type is n-separated
      for a lex modality [O] if and only if its [O]-unit is an n-truncated
      map.  We can now prove the analogous fact for the plus-construction.
      We state this using [MapIn (Tr n)] instead of [IsTrunc n] because we
      have more useful lemmas for [MapIn]. *)
  Definition nsep_iff_trunc_plus (n : trunc_index) (X : Type)
    : In (nSep n (MeetRSU L O)) X <-> MapIn (Tr n) (to_plus L O X).
  Proof.
    revert X; induction n as [|n IHn]; intros X; split; intros H.
    - apply contr_map_isequiv.
      rapply isequiv_plus_inmeet.
    - apply inmeet_isequiv_plus.
      rapply isequiv_contr_map.
    - apply istruncmap_from_ap; intros x y.
      apply istruncmap_mapinO_tr.
      pose (i := fst (IHn _) (H x y)).
      exact (mapinO_homotopic _ _ (plus_path_to_plus x y)).
    - intros x y.
      apply (snd (IHn (x = y))).
      pose (i := istruncmap_ap n (to_plus L O X) x y).
      apply mapinO_tr_istruncmap in i.
      apply (mapinO_homotopic _ ((plus_path x y)^-1 o (@ap _ _ (to_plus L O X) x y))).
      { intros p; apply moveR_equiv_V; symmetry; apply plus_path_to_plus. }
      rapply mapinO_compose.
  Qed.

  (** We now make one more assumption, that the plus-construction inverts
      plus-connected embeddings.  In the case of the plus-construction for
      stacks, this corresponds roughly to the "local character" condition on
      a Grothendieck topology. *)
  Context (composing : forall (X Y : Type) (f : X -> Y)
                              (fe : IsEmbedding f) (fc : PlusConnMap L O f),
              IsEquiv (plus_functor L O f)).

  (** This implies, by induction, that the plus-construction decreases the
      truncation-level of any finitely truncated plus-connected map. *)
  Definition istruncmap_plus_functor {n : trunc_index} {X Y : Type} (f : X -> Y)
             `{MapIn (Tr n.+1) _ _ f} (pc : PlusConnMap L O f)
    : MapIn (Tr n) (plus_functor L O f).
  Proof.
    generalize dependent f; revert X Y; induction n as [|n IHn]; intros X Y f ? pc.
    { apply mapinO_tr_istruncmap, contr_map_isequiv, composing; assumption. }
    pose (O_eq_Tr n).
    apply (mapinO_O_leq (Sep (Tr n)) _), mapinO_from_diagonal.
    napply (mapinO_homotopic (Tr n) _ (fun u => (diagonal_plus_functor f u)^)).
    apply mapinO_compose.
    2:rapply mapinO_isequiv.
    apply IHn.
    - apply mapinO_diagonal.
      pose (O_eq_Tr n.+1).
      rapply (mapinO_O_leq _ (Sep (Tr n.+1))).
    - apply plusconnmap_diagonal; assumption.
  Qed.

  (** It follows, by applying this to the plus-unit and using
      well-pointedness, that the plus-construction on *types* decreases
      their plus-separatedness. *)
  Definition nsep_plus (n : trunc_index) (X : Type) `{In (nSep n.+1 (MeetRSU L O)) X}
    : In (nSep n (MeetRSU L O)) (PlusRSU L O X).
  Proof.
    apply nsep_iff_trunc_plus.
    nrefine (mapinO_homotopic _ _ (fun u => (wellpointed_plus L O X u)^)).
    apply mapinO_tr_istruncmap, istruncmap_plus_functor.
    - apply istruncmap_mapinO_tr, nsep_iff_trunc_plus; assumption.
    - apply plusconnmap_to_plus.
  Qed.

  (** Therefore, if a type starts out as n-plus-separated, then n+2
      applications of the plus-construction suffice to make it
      (-2)-plus-separated, i.e. in the meet subuniverse.  Hence it has a
      reflection. *)
  #[export] Instance prereflects_plus_nsep (n : trunc_index) (X : Type) `{In (nSep n (MeetRSU L O)) X}
    : PreReflects (MeetRSU L O) X.
  Proof.
    generalize dependent X; induction n as [|n IHn]; intros X ?.
    { rapply prereflects_in. }
    specialize (IHn (PlusRSU L O X) (nsep_plus n X)).
    unshelve econstructor.
    - exact (O_reflector (MeetRSU L O) (PlusRSU L O X)).
    - exact _.
    - exact (to (MeetRSU L O) (PlusRSU L O X) o to_plus L O X).
  Defined. (* data: the reflection *)

  #[export] Instance reflects_plus_nsep (n : trunc_index) (X : Type) `{In (nSep n (MeetRSU L O)) X}
    : Reflects (MeetRSU L O) X.
  Proof.
    generalize dependent X; induction n as [|n IHn]; intros X ?.
    { rapply reflects_in. }
    specialize (IHn (PlusRSU L O X) (nsep_plus n X)).
    constructor; intros.
    apply (ooextendable_compose _ (to_plus L O X) (to (MeetRSU L O) (PlusRSU L O X))).
    - apply (@extendable_to_O (MeetRSU L O) (PlusRSU L O X)); assumption.
    - rapply ooextendable_plus.
  Defined. (* data: the extensions *)

End LexMeet.

(** [plus_path] sends the plus-unit of the constant path to the
    constant path. *)
Example plus_path_idpath (L O : Modality) `{Lex L} `{Lex O} {X : Type} (x : X)
  : plus_path L O x x (to_plus L O (x = x) idpath) = idpath
  := plus_path_to_plus L O x x idpath.
