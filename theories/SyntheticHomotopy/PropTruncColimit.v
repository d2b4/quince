(** Propositional truncation as a colimit. The sequential colimit
    [PropTrunc A] of the joins [A], [A * A], [A * A * A], ... (the
    iterated joins, each included in the next by [joinr]) is a
    proposition with the universal property of the propositional
    truncation: a map from it into a proposition is a map from [A]
    ([equiv_PropTrunc_rec]). This justifies, metatheoretically, that
    propositional truncations exist given sequential colimits and
    pushouts.

    Adapted from Coq-HoTT (commit fd312335), module
    Metatheory.PropTrunc; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md), so
    it is re-proved here, over SyntheticHomotopy/JoinEmpty's
    [iterated_join] and SequentialColimit's maps into propositions.
    Section 4, the equivalence with the kernel's [merely], is original.

    Contents:
    1. The sequence of joins
    2. The universal property
    3. The colimit is a proposition
    4. Agreement with the kernel's truncation

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy JoinCore, JoinEmpty, Diagram,
    DiagramShapes, Colimit, SequentialColimit; HoTT Basics, Types,
    Truncations.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.SyntheticHomotopy Require Import JoinCore JoinEmpty Diagram
  DiagramShapes Colimit SequentialColimit.

Local Open Scope nat_scope.

(** * 1. The sequence of joins *)

(** The sequence of increasing joins. *)
Definition Join_seq (A : Type) : Sequence.
Proof.
  srapply Build_Sequence.
  1: exact (iterated_join A).
  intros n.
  exact joinr.
Defined. (* data: the sequence; [Join_seq_1] computes its types *)

Example Join_seq_1 (A : Type) : Join_seq A 1 = JoinT A A
  := idpath.

(** Propositional truncation is the colimit of this sequence. *)
Definition PropTrunc A : Type := Colimit (Join_seq A).

(** The constructor is the colimit's inclusion of the first type. *)
Definition ptr_in {A} : A -> PropTrunc A := colim (D:=Join_seq A) 0.

Example ptr_in_colim (A : Type) (a : A)
  : ptr_in a = colim (D:=Join_seq A) 0 a
  := idpath.

(** * 2. The universal property *)

Lemma equiv_PropTrunc_rec `{Funext} (A P : Type) `{IsHProp P}
  : (PropTrunc A -> P) <~> (A -> P).
Proof.
  refine (_ oE equiv_colim_seq_rec _ P).
  srapply equiv_iff_hprop.
  { intros h.
    exact (h 0). }
  intros f.
  induction n.
  - exact f.
  - cbn.
    srapply Join_rec.
    1,2: assumption.
    intros a b.
    rapply path_ishprop.
Defined. (* data: an equivalence; its maps are computed with *)

(** The equivalence restricts a map along [ptr_in]. *)
Example equiv_PropTrunc_rec_apply `{Funext} (A P : Type) `{IsHProp P}
  (g : PropTrunc A -> P) (a : A)
  : equiv_PropTrunc_rec A P g a = g (ptr_in a)
  := idpath.

(** * 3. The colimit is a proposition *)

#[export] Instance ishprop_proptrunc `{Funext} (A : Type)
  : IsHProp (PropTrunc A).
Proof.
  rapply hprop_inhabited_contr.
  rapply (equiv_PropTrunc_rec _ _)^-1.
  intros x.
  srapply contr_colim_seq_into_prop.
  - intros n.
    destruct n.
    1: exact x.
    exact (joinl x).
  - intros n.
    rapply jglue.
Defined. (* data: an instance whose proof is the contraction *)

(** An inhabited truncation is contractible: that of [Unit]. *)
Example contr_proptrunc_unit `{Funext} : Contr (PropTrunc Unit)
  := contr_inhabited_hprop _ (ptr_in tt).

(** * 4. Agreement with the kernel's truncation *)

(** The colimit is the kernel's [merely A], by the universal
    properties of the two. Not upstream. *)
Definition equiv_proptrunc_merely `{Funext} (A : Type)
  : PropTrunc A <~> merely A
  := equiv_iff_hprop ((equiv_PropTrunc_rec A (merely A))^-1 tr)
       (Trunc_rec ptr_in).

Example equiv_proptrunc_merely_tr `{Funext} (A : Type) (a : A)
  : (equiv_proptrunc_merely A)^-1 (tr a) = ptr_in a
  := idpath.
