(** Descent for sequential colimits. Descent data over a sequence [A]
    ([SeqDescent A]) is a family [sd_fam n] over each [A n] with
    equivalences [sd_equiv n a : sd_fam n a <~> sd_fam (S n) a^+]: an
    equifibered sequence over [A]. A family over the vertex of a cocone
    gives descent data by transport along the cocone's paths
    ([seq_descent_cocone]); descent data gives an equifibered dependent
    diagram ([seq_descent_ddiagram]) and so, by univalence, a family over
    [Colimit A] ([seq_descent_fam], ColimitFlatteningFamily's [E']).
    The two are inverse ([seq_descent_retr], [seq_descent_sect]), so
    families over [Colimit A] are descent data over [A]
    ([equiv_seq_descent]).

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.descent-sequential-colimits
    ([equiv-descent-data-family-cocone-sequential-diagram]) and
    descent-data-sequential-colimits; Fredrik Bakke, Vojtěch Štěpančík
    and the agda-unimath contributors. Here they are stated for
    SyntheticHomotopy/Colimit's colimit of a [Sequence], and the
    inverse is the family of the general flattening lemma, so that
    SequentialFlattening reuses it.

    Contents:
    1. Descent data
    2. Descent data of a family over a cocone
    3. The family of descent data
    4. Families over the colimit are descent data

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.descent-sequential-colimits
    (`equiv-descent-data-family-cocone-sequential-diagram`),
    synthetic-homotopy-theory.descent-data-sequential-colimits
    (`descent-data-sequential-colimit`,
    `descent-data-family-cocone-sequential-diagram`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 141, 200 upstream lines;
    reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DDiagram Cocone
  DiagramShapes Colimit ColimitFlatteningFamily SequentialColimit.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * 1. Descent data *)

(** Descent data over a sequence: a family over each type, with an
    equivalence from the fibre at [a] to the fibre at [a^+]. *)
Record SeqDescent (A : Sequence) := {
  sd_fam : forall n, A n -> Type;
  sd_equiv : forall n (a : A n), sd_fam n a <~> sd_fam (S n) a^+
}.

Arguments Build_SeqDescent {A} sd_fam sd_equiv.
Arguments sd_fam {A} _ n a.
Arguments sd_equiv {A} _ n a.

(** Descent data with the same families are equal when their
    equivalences are homotopic. *)
Definition path_seq_descent `{Funext} {A : Sequence}
  (F : forall n, A n -> Type)
  (e1 e2 : forall n (a : A n), F n a <~> F (S n) a^+)
  (h : forall n a, e1 n a == e2 n a)
  : Build_SeqDescent F e1 = Build_SeqDescent F e2.
Proof.
  apply (ap (Build_SeqDescent F)).
  funext n a; apply path_equiv; funext x; apply h.
Defined. (* computes: equiv_seq_descent's retraction is built from it *)

Example path_seq_descent_refl `{Funext} {A : Sequence}
  (F : forall n, A n -> Type) (e : forall n (a : A n), F n a <~> F (S n) a^+)
  : sd_equiv (Build_SeqDescent F e) = e
  := idpath.

(** * 2. Descent data of a family over a cocone *)

(** A family over the vertex of a cocone restricts to each [A n], and
    transport along the cocone's paths relates the restrictions. *)
Definition seq_descent_cocone {A : Sequence} {X : Type} (c : Cocone A X)
  (P : X -> Type)
  : SeqDescent A.
Proof.
  snapply Build_SeqDescent.
  - exact (fun n a => P (c n a)).
  - intros n a; exact (equiv_transport P (legs_comm c n (S n) idpath a)^).
Defined. (* data: descent data; its families are computed with *)

Example seq_descent_cocone_fam {A : Sequence} {X : Type} (c : Cocone A X)
  (P : X -> Type) (n : nat) (a : A n)
  : sd_fam (seq_descent_cocone c P) n a = P (c n a)
  := idpath.

(** The descent data of a family over the colimit. *)
Definition seq_descent_colimit {A : Sequence} (P : Colimit A -> Type)
  : SeqDescent A
  := seq_descent_cocone (cocone_colimit A) P.

(** * 3. The family of descent data *)

(** Descent data as an equifibered dependent diagram over [A]. *)
Definition seq_descent_ddiagram {A : Sequence} (B : SeqDescent A)
  : DDiagram A.
Proof.
  snapply Build_Diagram.
  - intros [n a]; exact (sd_fam B n a).
  - intros [n a] [m b] [g p]; cbn in *; destruct g, p; exact (sd_equiv B n a).
Defined. (* data: a dependent diagram; its maps are computed with *)

Example seq_descent_ddiagram_arr {A : Sequence} (B : SeqDescent A) (n : nat)
  (a : A n) (b : sd_fam B n a)
  : @arr _ (seq_descent_ddiagram B) (n; a) (S n; a^+) (idpath; idpath) b
    = sd_equiv B n a b
  := idpath.

#[export] Instance equifibered_seq_descent_ddiagram {A : Sequence}
  (B : SeqDescent A)
  : Equifibered (seq_descent_ddiagram B).
Proof.
  constructor; intros n m g a; destruct g; exact _.
Qed.

(** The family over [Colimit A] glued, by univalence, from descent
    data. *)
Definition seq_descent_fam `{Univalence} {A : Sequence} (B : SeqDescent A)
  : Colimit A -> Type
  := E' A (seq_descent_ddiagram B) _.

Example seq_descent_fam_inj `{Univalence} {A : Sequence} (B : SeqDescent A)
  (n : nat) (a : A n)
  : seq_descent_fam B (inj A n a) = sd_fam B n a
  := idpath.

(** * 4. Families over the colimit are descent data *)

(** The descent data of the family of [B] is [B]. *)
Definition seq_descent_retr `{Univalence} {A : Sequence} (B : SeqDescent A)
  : seq_descent_colimit (seq_descent_fam B) = B.
Proof.
  destruct B as [F e].
  snapply path_seq_descent.
  intros n a; unfold pointwise_paths; intro y.
  exact (transport_E'_V _ _ _ (idpath (S n)) a y).
Defined. (* data: a path of descent data, an inverse law of equiv_seq_descent *)

(** The path in the universe of transport along [p] is [ap P p]. *)
Definition path_universe_transport `{Univalence} {X : Type} (P : X -> Type)
  {x y : X} (p : x = y) `{feq : IsEquiv _ _ (transport P p)}
  : @path_universe _ _ _ (transport P p) feq = ap P p.
Proof.
  destruct p.
  refine (_ @ eta_path_universe_uncurried 1).
  exact (ap path_universe_uncurried
           (path_equiv (e1:=Build_Equiv _ _ _ feq) (e2:=equiv_path _ _ 1) idpath)).
Defined. (* computes: a path of paths rewritten with below *)

(** The family of the descent data of [P] is [P]. *)
Definition seq_descent_sect `{Univalence} {A : Sequence} (P : Colimit A -> Type)
  : seq_descent_fam (seq_descent_colimit P) = P.
Proof.
  apply path_forall.
  snapply Colimit_ind.
  - intros n a; reflexivity.
  - intros n m g a; destruct g.
    rewrite transport_paths_FlFr, concat_p1.
    unfold seq_descent_fam, E'.
    rewrite Colimit_rec_beta_colimp; cbn.
    rewrite inv_V, (path_universe_transport P (colimp n (S n) 1 a)^), ap_V.
    apply concat_Vp.
Defined. (* data: a path of families; SequentialFlattening transports along it *)

(** The descent property of sequential colimits: families over
    [Colimit A] are descent data over [A]. *)
Definition equiv_seq_descent `{Univalence} {A : Sequence}
  : (Colimit A -> Type) <~> SeqDescent A
  := equiv_adjointify seq_descent_colimit seq_descent_fam
       seq_descent_retr seq_descent_sect.

Example equiv_seq_descent_fam `{Univalence} {A : Sequence}
  (P : Colimit A -> Type) (n : nat) (a : A n)
  : sd_fam (equiv_seq_descent P) n a = P (inj A n a)
  := idpath.

Example equiv_seq_descent_inv `{Univalence} {A : Sequence} (B : SeqDescent A)
  (n : nat) (a : A n)
  : equiv_seq_descent^-1 B (inj A n a) = sd_fam B n a
  := idpath.
