(** The canonical binary meet of two reflective subuniverses [L] and
    [O], their intersection, without accessibility: the plus
    construction [L (O X)] is a reflection into the meet whenever it is
    [O]-modal, in particular when [L] preserves [O]-modal types. This is
    the first sentence of Theorem 3.30 of Rijke, Shulman and Spitters
    (RSS), "Modalities in homotopy type theory", arXiv:1706.07526v6,
    p. 55, read in that version (rendered 2026-11-13); its second, that
    the meet is a modality, accessible, lex or topological when [L] and
    [O] are, is not proved here. Upstream's comment below names a second
    result, the lex case; it is in SyntheticHomotopy/ModalityMeetLex.

    Re-proved from Coq-HoTT Modalities.Meet (lines 1-148), with
    upstream's definitions and proofs.  Upstream's [Meet] and [Plus]
    are [MeetRSU] and [PlusRSU], since Hierarchy/Operations has
    classes [Meet] and [Plus].

    Contents:
    1. The meet and the plus construction

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Modalities.Meet (lines 1–148); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 112 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Extensions
  Truncations.Connectedness NullHomotopy.

(** We construct "canonical" binary meets of reflective subuniverses (that
    is, whose underlying subuniverse is an intersection), without assuming
    accessibility.  In particular, we will show:

    1. Given two reflective subuniverses L and O, if [L O X] is
    [O]-modal, then it is a reflection into the canonical meet.  In
    particular, this is always the case if [L] preserves [O]-modal
    types; this is Theorem 3.30 of RSS.

    1. If L and O are lex modalities satisfying an additional
    "composability" condition, then the composite functor [L o O]
    converges to a reflection into the canonical meet after n+2
    applications when applied to an n-type for some finite n.

    The latter gives in particular a synthetic approach to higher
    sheafification (stack completion).  As described at
    https://ncatlab.org/nlab/show/plus+construction+on+presheaves, for
    any site C the topos of presheaves on its Grothendieck topology is
    cohesive and even totally connected, so that its shape and sharp
    modalities are both lex.  Their canonical meet is the topos of
    sheaves for the given topology, and the composite functor [shape o
    sharp] is the usual "plus construction" on (higher) presheaves.
    Thus, we recover synthetically the result that an n-truncated type
    can be stackified by (n+2) applications of the plus construction.
    We also refer to [L o O] as a "plus construction" in the general
    case of reflective subuniverses. *)

Section RSUMeet.
  Context (L O : ReflectiveSubuniverse).

  (** The canonical meet of two subuniverses is their intersection. *)

  Definition MeetRSU : Subuniverse.
  Proof.
    unshelve econstructor.
    - intros X; exact (In L X * In O X).
    - intros ? X; exact _.
    - intros T U [? ?] f feq; split; exact (inO_equiv_inO _ f).
  Defined. (* data: the subuniverse *)

  #[export] Instance inO_inmeet_l (X : Type) `{im : In MeetRSU X} : In L X := fst im.
  #[export] Instance inO_inmeet_r (X : Type) `{im : In MeetRSU X} : In O X := snd im.

  (** The basic tool in studying its reflectivity is the "plus construction"
      that applies the two reflectors in sequence. *)

  Definition PlusRSU (X : Type) := L (O X).

  #[export] Instance inO_plus_l (X : Type) : In L (PlusRSU X) := _.

  (** This is not necessarily a reflector, but it is a well-pointed
      endofunctor. *)

  Definition to_plus (X : Type) : X -> PlusRSU X
    := to L (O X) o to O X.

  Definition plus_functor {X Y : Type} (f : X -> Y) : PlusRSU X -> PlusRSU Y
    := O_functor L (O_functor O f).

  Definition to_plus_natural {X Y : Type} (f : X -> Y)
    : plus_functor f o to_plus X == to_plus Y o f.
  Proof.
    intros x.
    unfold plus_functor, to_plus.
    refine (to_O_natural L (O_functor O f) (to O X x) @ _).
    apply ap.
    apply to_O_natural.
  Defined. (* data: the homotopy *)

  Definition wellpointed_plus (X : Type)
    : to_plus (PlusRSU X) == plus_functor (to_plus X).
  Proof.
    rapply (@O_indpaths L).
    intros ox.
    unfold to_plus, plus_functor; cbn.
    refine (_ @ (to_O_natural L _ ox)^).
    apply ap.
    revert ox; apply O_indpaths; intros x.
    exact ((to_O_natural O _ x)^).
  Defined. (* data: the homotopy *)

  (** Moreover, it has the desired factorization property of a reflector
      (though it may not belong to the meet subuniverse itself). *)

  Definition ooextendable_plus {X Y : Type} `{In MeetRSU Y}
    : ooExtendableAlong (to_plus X) (fun _  => Y).
  Proof.
    apply (ooextendable_compose _ (to O X) (to L (O X)));
      rapply extendable_to_O.
  Defined. (* data: the extensions *)

  Definition plus_rec {P Q : Type} `{In MeetRSU Q} (f : P -> Q)
    : PlusRSU P -> Q
    := (fst (ooextendable_plus 1%nat) f).1.

  Definition plus_rec_beta {P Q : Type} `{In MeetRSU Q} (f : P -> Q) (x : P)
    : plus_rec f (to_plus P x) = f x
    := (fst (ooextendable_plus 1%nat) f).2 x.

  Definition plus_indpaths {P Q : Type} `{In MeetRSU Q} (g h : PlusRSU P -> Q)
             (p : g o to_plus P == h o to_plus P)
    : g == h
    := (fst (snd (ooextendable_plus 2%nat) g h) p).1.

  Definition plus_indpaths_beta {P Q : Type} `{In MeetRSU Q} (g h : PlusRSU P -> Q)
             (p : g o (to_plus P) == h o (to_plus P)) (x : P)
    : plus_indpaths g h p (to_plus P x) = p x
    := (fst (snd (ooextendable_plus 2%nat) g h) p).2 x.

  (** Moreover, its fixed points, as a pointed endofunctor, are the types in
      the meet. *)

  Definition isequiv_plus_inmeet (X : Type) `{In MeetRSU X} : IsEquiv (to_plus X).
  Proof.
    rapply (isequiv_compose (to O X) (to L (O X))).
    apply isequiv_to_O_inO.
    exact (inO_equiv_inO X (to O X)).
  Qed.

  Definition inmeet_isequiv_plus (X : Type) `{IsEquiv _ _ (to_plus X)} : In MeetRSU X.
  Proof.
    split.
    - exact (inO_equiv_inO (PlusRSU X) (to_plus X)^-1).
    - srapply inO_to_O_retract.
      + exact ((to_plus X)^-1 o (to L (O X))).
      + intros x; apply (eissect (to_plus X)).
  Qed.

  (** It follows that if [PlusRSU X] ever *does* lie in the meet, then it is a
      reflection. *)

  #[export] Instance prereflects_plus_inO (X : Type) `{In O (PlusRSU X)}
    : PreReflects MeetRSU X.
  Proof.
    unshelve econstructor.
    - exact (PlusRSU X).
    - split; exact _.
    - apply to_plus.
  Defined. (* data: the reflection *)

  #[export] Instance reflects_plus_inO (X : Type) `{In O (PlusRSU X)}
    : Reflects MeetRSU X.
  Proof.
    constructor; intros; exact ooextendable_plus.
  Defined. (* data: the extensions *)

  (** Recalling that a type is connected for a reflective subuniverse if and
      only if its reflector is nullhomotopic, we define a type to be
      "plus-connected" if its map to plus is nullhomotopic.  If the meet is
      reflective, this coincides with connectedness for that reflective
      subuniverse. *)

  Definition PlusConnected (X : Type) := NullHomotopy (to_plus X).

  Definition plusconnected_equiv {X Y : Type} (f : X <~> Y)
    : PlusConnected X -> PlusConnected Y.
  Proof.
    intros [px e].
    exists (plus_functor f px); intros y.
    refine (_ @ ap (plus_functor f) (e (f^-1 y))).
    rewrite to_plus_natural.
    symmetry; apply ap, eisretr.
  Qed.

  (** Similarly, we say a map is plus-connected if all of its fibers are. *)

  Definition PlusConnMap {X Y : Type} (f : X -> Y) := forall y, PlusConnected (hfiber f y).

End RSUMeet.

(** Let's now assume we are trying to intersect two lex modalities. *)

(** The plus construction applies [O] and then [L]; a type is in the
    meet when it is in both. *)
Example PlusRSU_def (L O : ReflectiveSubuniverse) (X : Type)
  : PlusRSU L O X = L (O X)
  := idpath.

Example In_MeetRSU (L O : ReflectiveSubuniverse) (X : Type)
  : In (MeetRSU L O) X = (In L X * In O X)
  := idpath.
