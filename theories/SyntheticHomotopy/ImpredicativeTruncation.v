(** Impredicative propositional truncation. With function
    extensionality alone, [Trm A], the type of maps sending every
    proposition [P] of a universe [j] and map [A -> P] to [P], is a
    proposition eliminating into the propositions of [j], with a
    judgmental computation rule; it lives one universe above [j].
    Propositional resizing removes the constraint: [imp_Trm] eliminates
    into propositions of any universe, and [resized_Trm] lands in any
    universe, their computation rules holding up to a path.

    Adapted from Coq-HoTT (commit fd312335), module
    Metatheory.ImpredicativeTruncation; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. The truncation under funext
    2. Under propositional resizing
    3. Resized into any universe

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.ImpredicativeTruncation;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 101 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Smallness.

Local Open Scope path_scope.

(** * 1. The truncation under funext *)

(** [Trm A] for [A] in [i] eliminates into the propositions of [j] and
    lands in [max(i, j+1)]. *)
Definition Trm@{i j | } (A : Type@{i})
  := forall P : Type@{j}, IsHProp P -> (A -> P) -> P.

Definition trm@{i j | } {A : Type@{i}} : A -> Trm@{i j} A
  := fun a P HP f => f a.

(** [k] stands for [max(i, j+1)]. *)
Instance ishprop_Trm@{i j k | i <= k, j < k} `{Funext} (A : Type@{i})
  : IsHProp (Trm@{i j} A).
Proof.
  napply istrunc_forall@{k k k}; intro B.
  napply istrunc_forall@{j k k}; intro ishp.
  apply istrunc_forall@{k j k}.
Defined. (* data: an instance of IsHProp, whose paths are computed with *)

Definition Trm_rec@{i j | } {A : Type@{i}}
  {P : Type@{j}} {p : IsHProp@{j} P} (f : A -> P)
  : Trm@{i j} A -> P
  := fun ma => ma P p f.

(** The computation rule holds judgmentally. *)
Definition Trm_rec_beta@{i j | } {A : Type@{i}}
  {P : Type@{j}} `{IsHProp P} (f : A -> P)
  : Trm_rec@{i j} f o trm == f
  := fun _ => idpath.

Example Trm_rec_trm {A P : Type} `{IsHProp P} (f : A -> P) (a : A)
  : Trm_rec f (trm a) = f a
  := idpath.

(** Not a functor on one universe: [i' <= j], and [Trm@{i j} A] is
    strictly above [j]. *)
Definition functor_Trm@{i j i' j' | i' <= j, j' < j} `{Funext}
  {A : Type@{i}} {A' : Type@{i'}} (f : A -> A')
  : Trm@{i j} A -> Trm@{i' j'} A'
  := Trm_rec (trm o f).

(** The dependent eliminator, computing only up to a path. *)
Definition Trm_ind@{i j k | i <= k, j < k} {A : Type@{i}} `{Funext}
  {P : Trm@{i j} A -> Type@{j}} {p : forall x, IsHProp@{j} (P x)}
  (f : forall a, P (trm a))
  : forall x, P x.
Proof.
  unfold Trm.
  intro x.
  rapply x.
  intro a.
  refine (transport P _ (f a)).
  rapply path_ishprop@{k}.
Defined. (* data: a section of the family, computed with *)

(** * 2. Under propositional resizing *)

Section AssumePropResizing.
  Context `{PropResizing}.

  (** Quantifying over the propositions of [Set] suffices, and with
      [Set < i] the truncation lands in [i]. *)
  Definition imp_Trm@{i | Set < i} (A : Type@{i}) : Type@{i}
    := Trm@{i Set} A.

  (** A proposition of any universe [j] is resized into [Set]; with
      [j = i] this makes [imp_Trm] a reflective subuniverse of
      [Type@{i}]. *)
  Definition imp_Trm_rec@{i j | Set < i} {A : Type@{i}}
    {P : Type@{j}} `{IsHProp P} (f : A -> P)
    : imp_Trm@{i} A -> P
    := fun ma => (equiv_smalltype@{Set j} P)
                 (ma (smalltype@{Set j} P) _ ((equiv_smalltype@{Set j} P)^-1 o f)).

  Definition functor_imp_Trm@{i i' | Set < i, Set < i'} `{Funext}
    {A : Type@{i}} {A' : Type@{i'}} (f : A -> A')
    : imp_Trm@{i} A -> imp_Trm@{i'} A'
    := imp_Trm_rec (trm o f).

  (** The computation rule holds up to a path. *)
  Definition imp_Trm_rec_beta@{i j | Set < i} {A : Type@{i}}
    {P : Type@{j}} `{IsHProp P} (f : A -> P)
    : imp_Trm_rec@{i j} f o trm == f.
  Proof.
    intro a.
    unfold imp_Trm_rec, trm; cbn beta.
    apply eisretr@{Set j}.
  Qed.
End AssumePropResizing.

(** * 3. Resized into any universe *)

(** With funext [Trm A] is a proposition, so resizing puts it in any
    universe [u]; [k] stands for [max(i, Set+1)]. *)
Section TruncationWithFunext.
  Context `{PropResizing} `{Funext}.

  Definition resized_Trm@{i k u | i <= k, Set < k} (A : Type@{i})
    : Type@{u}
    := smalltype@{u k} (Trm@{i Set} A).

  Definition resized_trm@{i k u | i <= k, Set < k} {A : Type@{i}}
    : A -> resized_Trm@{i k u} A
    := (equiv_smalltype _)^-1 o trm.

  Definition resized_Trm_rec@{i j k u | i <= k, Set < k} {A : Type@{i}}
    {P : Type@{j}} `{IsHProp P} (f : A -> P)
    : resized_Trm@{i k u} A -> P.
  Proof.
    refine (_ o (equiv_smalltype@{u k} _)).
    exact (fun ma => (equiv_smalltype@{Set j} P)
                 (ma (smalltype@{Set j} P) _ ((equiv_smalltype@{Set j} P)^-1 o f))).
  Defined. (* data: the eliminator, computed with *)

  (** The computation rule holds up to a path. *)
  Definition resized_Trm_rec_beta@{i j k u | i <= k, Set < k} {A : Type@{i}}
    {P : Type@{j}} `{IsHProp P} (f : A -> P)
    : resized_Trm_rec@{i j k u} f o resized_trm == f.
  Proof.
    intro a.
    unfold resized_Trm_rec, resized_trm, Trm, trm; cbn beta.
    rewrite eisretr@{u k}.
    apply eisretr@{Set j}.
  Qed.
End TruncationWithFunext.
