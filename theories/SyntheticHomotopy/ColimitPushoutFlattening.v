(** The flattening lemma for pushouts as colimits. Families [A0], [B0],
    [C0] over [A], [B], [C] with fibrewise equivalences [f0] over [f]
    and [g0] over [g] glue, by univalence, to a family [POCase_P] over
    [PO f g]; its total space is the pushout of the total maps
    [functor_sigma f f0] and [functor_sigma g g0] ([PO_flattening]),
    deduced from the flattening lemma for colimits. This is the pushout
    of SyntheticHomotopy/ColimitPushout; the kernel's [Pushout] has its
    own flattening lemma, and SyntheticHomotopy/PushoutDescent its
    descent data.

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Colimit_Pushout_Flattening; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Diagram, DDiagram, Cocone,
    DiagramShapes, Colimit, ColimitPushout, ColimitFlatteningFamily,
    ColimitFlattening; Combinatorics Graph; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DDiagram Cocone DiagramShapes
  Colimit ColimitPushout ColimitFlatteningFamily ColimitFlattening.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Pushout case *)

(** We deduce the flattening lemma for pushouts from the flattening lemma for general colimits. This pushout is defined as the colimit of a span and is not the pushout that appears elsewhere in the library. The flattening lemma for the kernel's pushout is in its Colimits/Pushout. *)

Section POCase.
  Context `{Univalence} {A B C} {f: A -> B} {g: A -> C}.

  Context (A0 : A -> Type) (B0 : B -> Type) (C0 : C -> Type)
          (f0 : forall x, A0 x <~> B0 (f x)) (g0 : forall x, A0 x <~> C0 (g x)).

  Definition POCase_P : PO f g -> Type.
  Proof.
    simple refine (PO_rec Type B0 C0 _).
    cbn; intro x. eapply path_universe_uncurried.
    etransitivity.
    - symmetry. apply f0.
    - apply g0.
  Defined. (* data: a type family; its fibres are computed with *)

  Definition POCase_E : DDiagram (span f g).
  Proof.
    simple refine (Build_Diagram _ _ _); cbn.
    - intros [[] x]; revert x.
      + exact A0.
      + destruct b; assumption.
    - intros [[[]|[]] x] [[[]|[]] y]; cbn; intros [[] p].
      + exact (fun y => p # (f0 x y)).
      + exact (fun y => p # (g0 x y)).
  Defined. (* data: a dependent diagram; its types and maps are computed with *)

  #[export] Instance POCase_HE : Equifibered POCase_E.
  Proof.
    apply Build_Equifibered.
    intros [[]|[]] [[]|[]] [] x; compute.
    - exact (equiv_isequiv (f0 x)).
    - exact (equiv_isequiv (g0 x)).
  Defined. (* data: an instance of IsEquiv on each edge *)

  Definition PO_flattening
    : PO (functor_sigma f f0) (functor_sigma g g0) <~> exists x, POCase_P x.
  Proof.
    transitivity (Colimit (diagram_sigma POCase_E)).
    { apply equiv_path.
      unfold PO; apply ap.
      srapply path_diagram; cbn.
      - intros [|[]]; cbn. all: reflexivity.
      - intros [[]|[]] [[]|[]] [] x; cbn in *.
        all: reflexivity. }
    transitivity (exists x, E' (span f g) POCase_E POCase_HE x).
    - apply flattening_lemma.
    - apply equiv_functor_sigma_id.
      intro x.
      apply equiv_path.
      unfold E', POCase_P, PO_rec.
      f_ap. srapply path_cocone.
      + intros [[]|[]] y; cbn.
        1: apply path_universe_uncurried; apply g0.
        all: reflexivity.
      + intros [[]|[]] [[]|[]] []; cbn.
        * intro y. simpl.
          rhs napply concat_1p.
          unfold path_universe.
          lhs napply (ap (fun x => x @ _) _^).
          1: napply path_universe_V_uncurried.
          exact (path_universe_compose (f0 y)^-1 (g0 y))^.
        * intros; apply concat_Vp.
  Defined. (* data: an equivalence; its map is computed with *)

End POCase.

(** The family over [PO f g] is [B0] over [pol b]. *)
Example POCase_P_pol `{Univalence} {A B C : Type} {f : A -> B} {g : A -> C}
  (A0 : A -> Type) (B0 : B -> Type) (C0 : C -> Type)
  (f0 : forall x, A0 x <~> B0 (f x)) (g0 : forall x, A0 x <~> C0 (g x)) (b : B)
  : POCase_P A0 B0 C0 f0 g0 (pol b) = B0 b
  := idpath.

(** The dependent diagram is [A0] over the apex of the span. *)
Example POCase_E_apex `{Univalence} {A B C : Type} {f : A -> B} {g : A -> C}
  (A0 : A -> Type) (B0 : B -> Type) (C0 : C -> Type)
  (f0 : forall x, A0 x <~> B0 (f x)) (g0 : forall x, A0 x <~> C0 (g x)) (a : A)
  : POCase_E A0 B0 C0 f0 g0 (inl tt; a) = A0 a
  := idpath.
