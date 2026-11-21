(** The flattening lemma for sequential colimits. The sigma sequence of
    descent data [B] over [A] has the types [{a : A n & sd_fam B n a}]
    ([seq_sigma]); its colimit is the total space of the family of [B]
    over [Colimit A] ([equiv_seq_flattening]). For a family [P] over
    [Colimit A], with its descent data, this reads
    [colim_n {a : A n & P (inj A n a)} <~> {x : Colimit A & P x}]
    ([equiv_seq_flattening_family]): sequential colimits commute with
    sigma types. Both are instances of the flattening lemma for colimits
    (ColimitFlattening); SequentialSigma proves the commutation for
    fibered sequences whose maps need not be equivalences.

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.flattening-lemma-sequential-colimits
    ([flattening-lemma-sequential-colimit],
    [flattening-lemma-descent-data-sequential-colimit]); Vojtěch
    Štěpančík, Fredrik Bakke, Egbert Rijke and the agda-unimath
    contributors. Upstream deduces it from the flattening lemma for
    coequalizers; here it is the general flattening lemma over
    Categories/Chain's [nat_graph]. Restated: for [Colimit A], not any
    cocone with the universal property, and as an equivalence out of the
    colimit of the sequence of total spaces, not as the universal
    property of the total cocone.

    Contents:
    1. The sigma sequence of descent data
    2. Flattening

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.flattening-lemma-sequential-colimits
    (`flattening-lemma-sequential-colimit`,
    `flattening-lemma-descent-data-sequential-colimit`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 218 upstream lines; reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DDiagram DiagramShapes
  Colimit ColimitFlattening SequentialColimit SequentialDescent.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * 1. The sigma sequence of descent data *)

(** The sequence of the total spaces [{a : A n & sd_fam B n a}]. *)
Definition seq_sigma {A : Sequence} (B : SeqDescent A) : Sequence
  := diagram_sigma (seq_descent_ddiagram B).

Example seq_sigma_arr {A : Sequence} (B : SeqDescent A) (n : nat) (a : A n)
  (b : sd_fam B n a)
  : seq_sigma B _f (idpath (S n)) (a; b) = (a^+; sd_equiv B n a b)
  := idpath.

(** * 2. Flattening *)

(** The colimit of the sigma sequence of descent data is the total
    space of its family. *)
Definition equiv_seq_flattening `{Univalence} {A : Sequence} (B : SeqDescent A)
  : Colimit (seq_sigma B) <~> sig (seq_descent_fam B)
  := flattening_lemma A (seq_descent_ddiagram B) _.

Example equiv_seq_flattening_inj `{Univalence} {A : Sequence}
  (B : SeqDescent A) (n : nat) (a : A n) (b : sd_fam B n a)
  : equiv_seq_flattening B (inj (seq_sigma B) n (a; b)) = (inj A n a; b)
  := idpath.

(** Sequential colimits commute with sigma types: for a family [P] over
    [Colimit A], the colimit of [{a : A n & P (inj A n a)}] is
    [{x : Colimit A & P x}]. *)
Definition equiv_seq_flattening_family `{Univalence} {A : Sequence}
  (P : Colimit A -> Type)
  : Colimit (seq_sigma (seq_descent_colimit P)) <~> sig P.
Proof.
  refine (_ oE equiv_seq_flattening (seq_descent_colimit P)).
  apply equiv_functor_sigma_id; intro x.
  exact (equiv_path _ _ (ap10 (seq_descent_sect P) x)).
Defined. (* data: an equivalence; its values are computed with *)

Example equiv_seq_flattening_family_inj `{Univalence} {A : Sequence}
  (P : Colimit A -> Type) (n : nat) (a : A n) (b : P (inj A n a))
  : equiv_seq_flattening_family P (inj (seq_sigma (seq_descent_colimit P)) n (a; b))
    = (inj A n a; b).
Proof.
  cbn; apply (ap (exist P (inj A n a))).
  unfold seq_descent_sect; rewrite ap10_path_forall; reflexivity.
Qed.
