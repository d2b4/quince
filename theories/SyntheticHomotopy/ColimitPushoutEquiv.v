(** The kernel's pushout is a pushout as a colimit. The higher
    inductive [Pushout f g] of the kernel, with its cocone [push o inl],
    [push o inr], [pglue], is a colimit of the span of [f] and [g]
    ([is_PO_pushout]), so it is equivalent to SyntheticHomotopy/
    ColimitPushout's [PO f g] ([equiv_pushout_PO]), with [pglue a]
    going to [popp a]; the kernel's recursion is [PO_rec] through the
    equivalence ([Pushout_rec_PO_rec]).

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Colimit_Pushout (lines 152–234); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Diagram, Cocone, DiagramShapes,
    Colimit, ColimitFunctor, ColimitPushout; Combinatorics Graph; HoTT
    Basics, Types, Colimits.Pushout.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram Cocone DiagramShapes Colimit
  ColimitFunctor ColimitPushout.

(* We require this now, but will import later. *)
From HoTT Require Colimits.Pushout.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** ** Equivalence with [pushout] *)

Section is_PO_pushout.

  Import Colimits.Pushout.

  Context `{Funext} {A B C : Type} {f : A -> B} {g : A -> C}.

  Definition is_PO_pushout : is_PO f g (Pushout f g).
  Proof.
    srapply Build_IsColimit.
    - srapply Build_span_cocone.
      + exact (push o inl).
      + exact (push o inr).
      + exact pglue.
    - srapply Build_UniversalCocone.
      intro Y; srapply isequiv_adjointify.
      + intro Co.
        srapply Pushout_rec.
        * exact (pol' Co).
        * exact (por' Co).
        * exact (popp' Co).
      + intros [Co Co'].
        srapply path_cocone.
        * intros [[]|[]] x; simpl.
          1: apply (Co' (inl tt) (inr false) tt).
          all: reflexivity.
        * cbn beta.
          intros [u|b] [u'|b'] [] x.
          destruct u, b'; cbn.
          2: reflexivity.
          rhs napply concat_1p.
          lhs refine (_ @@ 1).
          1: napply Pushout_rec_beta_pglue.
          unfold popp', legs_comm.
          apply concat_pV_p.
      + intro h.
        apply path_forall.
        srapply Pushout_ind; cbn.
        1,2: reflexivity.
        intro a; cbn beta.
        transport_paths FlFr; apply equiv_p1_1q.
        unfold popp'; cbn.
        rhs_V napply concat_p1.
        napply Pushout_rec_beta_pglue.
  Defined. (* data: a colimit, whose inverse map is [Pushout_rec] *)

  Definition equiv_pushout_PO : Pushout f g <~> PO f g.
  Proof.
    srapply colimit_unicity.
    3: eapply is_PO_pushout.
    eapply iscolimit_colimit.
  Defined. (* data: an equivalence; its map is computed with *)

  Definition equiv_pushout_PO_beta_pglue (a : A)
    : ap equiv_pushout_PO (pglue a) = popp a.
  Proof.
    cbn.
    refine (_ @ _).
    1: napply Pushout_rec_beta_pglue.
    unfold popp'; cbn.
    rewrite 2 concat_1p.
    reflexivity.
  Qed.

  Definition Pushout_rec_PO_rec (P : Type) (pushb : B -> P) (pushc : C -> P)
    (pusha : forall a : A, pushb (f a) = pushc (g a))
    : Pushout_rec P pushb pushc pusha == PO_rec P pushb pushc pusha o equiv_pushout_PO.
  Proof.
    snapply Pushout_ind.
    1, 2: reflexivity.
    intro a; cbn beta.
    transport_paths FlFr; apply equiv_p1_1q.
    lhs exact (Pushout_rec_beta_pglue P pushb pushc pusha a).
    symmetry.
    lhs napply (ap_compose equiv_pushout_PO _ (pglue a)).
    lhs napply (ap _ (equiv_pushout_PO_beta_pglue a)).
    napply PO_rec_beta_pp.
  Qed.

End is_PO_pushout.

(** The equivalence sends [pushl b] to [pol b]. *)
Example equiv_pushout_PO_pushl `{Funext} {A B C : Type} {f : A -> B} {g : A -> C} (b : B)
  : equiv_pushout_PO (Colimits.Pushout.pushl b) = pol (f:=f) (g:=g) b
  := idpath.
