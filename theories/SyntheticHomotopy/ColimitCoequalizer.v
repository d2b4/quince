(** Coequalizers as colimits. The coequalizer of two maps [f g : B -> A]
    is the colimit of their parallel pair, [Coequalizer f g]; the
    kernel's higher inductive [Coeq f g] is a colimit of the pair
    ([iscoequalizer_Coeq]), so the two are equivalent
    ([equiv_Coeq_Coequalizer]).

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Colimit_Coequalizer; the Coq-HoTT contributors. The module
    is outside the closed core of Coq-HoTT (docs/standards/kernel.md),
    so it is re-proved here, over SyntheticHomotopy/DiagramShapes's
    [parallel_pair].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit_Coequalizer; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 72 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Coeq.
From Quince.SyntheticHomotopy Require Import Cocone DiagramShapes Colimit ColimitFunctor.

Local Open Scope path_scope.

(** * Coequalizer as a colimit *)

(** In this file, we define [Coequalizer] the coequalizer of two maps as the colimit of a particular diagram, and then show that it is equivalent to [Coeq] the primitive coequalizer defined as an HIT. *)

(** ** [Coequalizer] *)

Section Coequalizer.

  Context {A B : Type}.

  Definition IsCoequalizer (f g : B -> A)
    := IsColimit (parallel_pair f g).

  Definition Coequalizer (f g : B -> A)
    := Colimit (parallel_pair f g).

  (** ** Equivalence with [Coeq] *)

  Context {f g : B -> A}.

  Definition cocone_Coeq : Cocone (parallel_pair f g) (Coeq f g).
  Proof.
    srapply Build_Cocone.
    + intros []; [exact (coeq o g)| exact coeq].
    + intros i j phi x; destruct i, j, phi; simpl;
      [ exact (cglue x) | reflexivity ].
  Defined. (* data: a cocone; its legs are computed with *)

  Definition iscoequalizer_Coeq `{Funext}
    : IsColimit (parallel_pair f g) (Coeq f g).
  Proof.
    srapply (Build_IsColimit cocone_Coeq).
    srapply Build_UniversalCocone.
    intros X.
    srapply isequiv_adjointify.
    - intros C.
      srapply Coeq_rec.
      + exact (legs C false).
      + intros b.
        etransitivity.
        * exact (legs_comm C true false true b).
        * exact (legs_comm C true false false b)^.
    - intros C.
      srapply path_cocone.
      + intros i x; destruct i; simpl.
        * exact (legs_comm C true false false x).
        * reflexivity.
      + intros i j phi x; destruct i, j, phi; simpl.
        * hott_simpl.
          match goal with
          | [|- ap (Coeq_rec ?a ?b ?c) _ @ _ = _ ]
            => rewrite (Coeq_rec_beta_cglue a b c)
          end.
          hott_simpl.
        * reflexivity.
    - intros F.
      apply path_forall.
      match goal with
        | [|- ?G == _ ] => simple refine (Coeq_ind (fun w => G w = F w) _ _)
      end.
      + reflexivity.
      + intros b.
        transport_paths FlFr; simpl.
        apply equiv_p1_1q.
        refine (Coeq_rec_beta_cglue _ _ _ _ @ _).
        apply concat_p1.
  Defined. (* data: a colimit, whose inverse map is [Coeq_rec] *)

  Definition equiv_Coeq_Coequalizer `{Funext}
    : Coeq f g <~> Coequalizer f g.
  Proof.
    srapply colimit_unicity.
    3: eapply iscoequalizer_Coeq.
    eapply iscolimit_colimit.
  Defined. (* data: an equivalence; its map is computed with *)

End Coequalizer.

(** The cocone of [Coeq] is [coeq] at the target. *)
Example cocone_Coeq_false {A B : Type} {f g : B -> A} (a : A)
  : @cocone_Coeq A B f g false a = coeq a
  := idpath.

(** The equivalence sends [coeq a] to the colimit's point at [a]. *)
Example equiv_Coeq_Coequalizer_coeq `{Funext} {A B : Type} {f g : B -> A} (a : A)
  : @equiv_Coeq_Coequalizer A B f g _ (coeq a) = Colimit.colim (D:=parallel_pair f g) false a
  := idpath.
