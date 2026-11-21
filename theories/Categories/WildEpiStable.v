(** Epi-stable wild categories: those with pullbacks in which the
    pullback of an epimorphism is an epimorphism. Ordinary epimorphisms
    are used rather than effective ones, and kernel pairs need not have
    coequalisers, so this is weaker than a regular category. Diagram
    chasing with generalized elements: a morphism is epic exactly when
    every generalized element of its target lifts after an epimorphism
    onto its domain; lifts can be pulled back along epimorphisms; and
    in an epi-stable category a morphism that is both mono and epi
    cancels like an isomorphism: [g] is monic when [f] then [g] is
    monic and [f] epic, and [f] is epic when [f] then [g] is epic and
    [g] monic.

    Composition is diagrammatic, as in [WildCore]: a lift of [c] through
    [f] is [b] with [cat_comp b f $== cat_comp e c], where Coq-HoTT
    writes [f $o b $== c $o e].

    Re-proved from Coq-HoTT WildCat.EpiStable ([IsEpiStable], [elt],
    [Lift], [epic_elt_lift], [cat_pb_pr2_epi], [elt_lift_epic],
    [monic_via_elt], [lift_helper], [monic_cancel_epic],
    [epic_cancel_monic]; the module names no author). The last two are
    proved by hand, where Coq-HoTT uses its [fix_lift] tactic, which
    rewrites with [WildCat.SetoidRewrite]. The epi-stable categories
    enriched in abelian groups are in [WildAbEpiStable]; the tactics
    are not ported.

    Contents:
    1. Epi-stable categories
    2. Generalized elements and lifts
    3. Mono-epi cancellation

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.EpiStable (epi-stable
    categories, lifts, mono-epi cancellation); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 324 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildGroupoid WildPullbacks.

Local Open Scope wild_scope.

(** * 1. Epi-stable categories *)

Class IsEpiStable (A : Type) `{Is1Cat A} := {
  haspullbacks_epistable : HasPullbacks A ;
  stable_epic : forall {a b c : A} (f : hom a c) (g : hom b c) `{!Epic f},
    Epic (@cat_pb_pr2 A _ _ _ _ _ a b c f g (has_pullbacks f g)) }.
Existing Instance haspullbacks_epistable.
Existing Instance stable_epic.

(** * 2. Generalized elements and lifts *)

Section EpiStable.

  Context {A : Type} `{IsEpiStable A}.

  (** A generalized element of [B] with domain [P]: a notation for
      [hom P B], since a definition hides the hom-type from instance
      search in the statements below. *)
  Local Notation elt P B := (hom (A := A) P B) (only parsing).

  (** A lift of [c] through [f], after an epimorphism onto [P]. *)
  Definition Lift {B C P : A} (c : elt P C) (f : hom B C) : Type
    := {P' : A & {e : Epi P' P & {b : elt P' B &
         cat_comp b f $== cat_comp (hom_epi e) c}}}.

  (** A morphism through which every generalized element lifts is
      epic. *)
  Definition epic_elt_lift {B C : A} (f : hom B C)
    (lift : forall P (c : elt P C), Lift c f)
    : Epic f.
  Proof.
    destruct (lift C (cat_id C)) as [P' [[e ep] [b h]]].
    snapply (epic_cancel b f).
    exact (epic_homotopic e _ (h $@ cat_idr e)^$).
  Defined. (* data: a cancellation map, computed with *)

  Definition cat_pb_pr2_epi {a b c : A} (f : Epi a c) (g : hom b c)
    : Epi (cat_pb (hom_epi f) g) b
    := (cat_pb_pr2; stable_epic (hom_epi f) g).

  (** Conversely, every generalized element lifts through an epic
      morphism, along the pullback. *)
  Definition elt_lift_epic {B C : A} (f : hom B C) {ef : Epic f} {P : A} (c : elt P C)
    : Lift c f
    := (cat_pb f c; (cat_pb_pr2_epi (f; ef) c; (cat_pb_pr1 (f := f) (g := c);
         cat_pb_glue (f := f) (g := c)))).

  Definition monic_via_elt {B C : A} (f : hom B C)
    (m : forall P (b b' : elt P B),
      cat_comp b f $== cat_comp b' f -> b $== b')
    : Monic f
    := m.

  (** To lift [b] through [f], it is enough to lift [b] after an
      epimorphism [e]. *)
  Definition lift_helper {B C P P' : A} {b : elt P C} {f : hom B C}
    (e : Epi P' P) (l : Lift (cat_comp (hom_epi e) b) f)
    : Lift b f
    := let '(P''; ((e'; ep); (b'; h))) := l in
       (P''; ((cat_comp e' (hom_epi e); epic_compose _ _); (b'; h $@ cat_assoc _ _ _))).

End EpiStable.

Example elt_lift_epic_domain {A : Type} `{IsEpiStable A} {B C P : A} (f : hom B C)
  `{!Epic f} (c : hom P C)
  : (elt_lift_epic f c).1 = cat_pb f c
  := idpath.

(** * 3. Mono-epi cancellation *)

Section EpiStableLemmas.

  Context {A : Type} `{IsEpiStable A} {X Y Z : A} (f : hom X Y) (g : hom Y Z).

  Definition monic_cancel_epic `{!Monic (cat_comp f g)} `{!Epic f} : Monic g.
  Proof.
    snapply monic_via_elt; intros P y y' p.
    destruct (elt_lift_epic f y) as [P1 [[e1 ep1] [x lx]]].
    destruct (elt_lift_epic f (cat_comp e1 y')) as [P2 [[e2 ep2] [x' lx']]].
    cbn in lx, lx'.
    (** [e2] then [x] and [x'] agree after [f] then [g], so they agree. *)
    assert (q : cat_comp (cat_comp e2 x) (cat_comp f g) $== cat_comp x' (cat_comp f g)).
    { refine (cat_assoc _ _ _ $@ (cat_assoc_opp _ _ _ $@R g) $@ ((e2 $@L lx) $@R g) $@ _).
      refine (cat_assoc_opp _ _ _ $@ (e2 $@L cat_assoc_opp _ _ _) $@ (e2 $@L (e1 $@L p))
                $@ _).
      refine ((e2 $@L cat_assoc _ _ _) $@ cat_assoc _ _ _ $@ (lx'^$ $@R g) $@ _).
      exact (cat_assoc_opp _ _ _). }
    pose (r := ismonic (cat_comp f g) _ _ q).
    apply (isepic e1 y y'), (isepic e2).
    exact ((e2 $@L lx)^$ $@ cat_assoc _ _ _ $@ (r $@R f) $@ lx').
  Defined. (* data: a monomorphism's cancellation, computed with *)

  Definition epic_cancel_monic `{!Epic (cat_comp f g)} `{!Monic g} : Epic f.
  Proof.
    snapply epic_elt_lift; intros P y.
    destruct (elt_lift_epic (cat_comp f g) (cat_comp y g)) as [P' [e [x lx]]].
    exact (P'; (e; (x; ismonic g (cat_comp x f) (cat_comp (hom_epi e) y)
                         (cat_assoc_opp _ _ _ $@ lx $@ cat_assoc _ _ _)))).
  Defined. (* data: an epimorphism's cancellation, computed with *)

End EpiStableLemmas.
