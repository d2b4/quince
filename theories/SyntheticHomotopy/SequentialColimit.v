(** Sequential colimits. A map from the colimit of a sequence into a
    proposition is a family of maps out of its types
    ([equiv_colim_seq_rec]); a sequence whose maps are homotopic to
    constant maps, or whose types are contractible, has a contractible
    colimit ([contr_colim_seq_into_prop], [contr_colim_contr_seq]). Two
    maps out of the colimit agree when they agree on each [inj A n]
    coherently with the gluing paths ([seq_colimit_uniq]); dropping the
    first types of a sequence is SequentialShift. The numbers are those of
    Sojakova, van Doorn and Rijke, "Sequential Colimits in Homotopy Type
    Theory", LICS '20, which upstream cites (the authors' PDF: Lemma
    3.3 on page 4, Corollary 7.7 on page 12). Lemma 3.3 concludes that
    the two maps are equal; [seq_colimit_uniq] gives a homotopy.

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Sequential
    (lines 1–123 and 247–264); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, over SyntheticHomotopy/DiagramShapes' [Sequence],
    whose graph is Categories/Chain's [nat_graph].

    Contents:
    1. Maps into propositions and constant sequences
    2. Shifting points of a sequence
    3. Uniqueness
    4. Contractible sequences

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Sequential (lines 1–123,
    247–264: equiv_colim_seq_rec, contr_colim_seq_into_prop, shifts of points,
    seq_colimit_uniq, contr_colim_contr_seq); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 124 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone
  DiagramShapes Colimit ColimitFunctor.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** [coe] is [transport idmap : (A = B) -> (A -> B)], written as the
    underlying map of an equivalence so that it is seen to be one. *)
Notation coe := (fun p => equiv_fun (equiv_path _ _ p)).
Notation "a ^+" := (@arr nat_graph _ _ _ idpath a).

Notation inj A := (@colim nat_graph A).
Notation glue A := (fun n => @colimp nat_graph A n (S n) idpath).

(** * 1. Maps into propositions and constant sequences *)

(** A map from a sequential colimit into a proposition is a family of
    maps out of the types of the sequence. *)
Lemma equiv_colim_seq_rec `{Funext} (A : Sequence) (P : Type) `{IsHProp P}
  : (Colimit A -> P) <~> (forall n, A n -> P).
Proof.
  symmetry.
  refine (equiv_colimit_rec P oE _).
  refine (issig_Cocone _ _ oE _).
  symmetry.
  srapply Build_Equiv.
  1: exact pr1.
  exact _.
Defined. (* data: an equivalence; its maps are computed with *)

Example equiv_colim_seq_rec_apply `{Funext} (A : Sequence) (P : Type)
  `{IsHProp P} (F : Colimit A -> P) (n : nat) (a : A n)
  : equiv_colim_seq_rec A P F n a = F (inj A n a)
  := idpath.

(** A sequence whose maps are homotopic to constant maps has a
    contractible colimit. *)
#[export] Instance contr_colim_seq_into_prop {funext : Funext} (A : Sequence)
  (a : forall n, A n) (H : forall n, const (a (S n)) == A _f idpath)
  : Contr (Colimit A).
Proof.
  transparent assert (B : Sequence).
  { srapply Build_Sequence.
    1: exact A.
    intros n.
    exact (const (a (S n))). }
  rapply contr_equiv'.
  1: rapply equiv_functor_colimit.
  1: rapply (equiv_sequence B A).
  1: reflexivity.
  { intros n e.
    exists equiv_idmap.
    intros x.
    symmetry.
    exact (H _ (e x)). }
  srapply Build_Contr.
  1: exact (colim (D:=B) 1%nat (a 1%nat)).
  srapply Colimit_ind.
  { intros i x.
    induction i.
    1: exact (colimp (D:=B) _ _ idpath x).
    refine (IHi (a i) @ _).
    refine ((colimp (D:=B) _ _ idpath (a i))^ @ _).
    refine ((colimp (D:=B) _ _ idpath (a (S i)))^ @ _).
    exact (colimp (D:=B) _ _ idpath x). }
  intros n m [] x.
  rewrite transport_paths_FlFr.
  rewrite ap_const.
  rewrite ap_idmap.
  destruct n; simpl; hott_simpl.
Qed.

(** * 2. Shifting points of a sequence *)

(** A point of [A 0] carried [k] steps along the sequence. *)
Definition seq_shift_from_zero_by {A : Sequence} (a : A 0) k : A k.
Proof.
  induction k as [ | k q].
  - exact a.
  - exact q^+.
Defined. (* data: a point of [A k]; computed with below *)

Notation "a ^+ k" := (seq_shift_from_zero_by a k).

Example seq_shift_from_zero_by_two {A : Sequence} (a : A 0)
  : a ^+ 2 = (a^+)^+
  := idpath.

(** Shifting a point of [sig A] one step, and [k] steps; the paragraph
    after Lemma 3.7. *)
Definition seq_pair_shift {A : Sequence} (x : sig A) : sig A.
Proof.
  destruct x as [n a]; exact (S n; a^+).
Defined. (* data: a point of [sig A]; computed with below *)

Definition seq_pair_shift_by {A : Sequence} (x : sig A) (k : nat) : sig A.
Proof.
  induction k as [ | k y].
  - exact x.
  - exact (seq_pair_shift y).
Defined. (* data: a point of [sig A]; computed with below *)

Notation "x ^++" := (seq_pair_shift x).
Notation "x ^++ k" := (seq_pair_shift_by x k).

Example seq_pair_shift_by_one {A : Sequence} (n : nat) (a : A n)
  : (n; a) ^++ 1 = (S n; a^+)
  := idpath.

Definition seq_pair_shift_assoc {A : Sequence} (x : sig A) (k : nat)
  : (x^++)^++k = x^++(S k).
Proof.
  induction k as [ | k q].
  - reflexivity.
  - exact (ap seq_pair_shift q).
Defined. (* computes: FibSequence's equiv_fib_seq_to_seq transports along it *)

Definition seq_shift_pair_from_zero {A : Sequence} (a : A 0) k
  : (0; a)^++k = (k; a^+k).
Proof.
  induction k as [ | k q].
  - reflexivity.
  - exact (ap seq_pair_shift q).
Defined. (* computes: SequentialPaths' equiv_path_colim_zero transports along it *)

(** * 3. Uniqueness *)

(** The uniqueness principle for sequential colimits; Lemma 3.3, whose
    conclusion [F = G] is here the homotopy [F == G], with no [Funext]
    (under [Funext] it gives the path). *)
Definition seq_colimit_uniq {A : Sequence} E (F G : Colimit A -> E)
  (h : forall n, F o inj A n == G o inj A n)
  (H : forall n a, ap F (glue A n a) @ h n a = h (S n) a^+ @ ap G (glue A n a))
  : F == G.
Proof.
  srapply (Colimit_ind _ h); intros n m p a; destruct p.
  generalize (H n a); generalize (h n a); destruct (glue A n a).
  intros p q; srefine ((concat_p1 _)^ @ _); srefine (_ @ (concat_1p _)); exact q^.
Defined. (* data: a homotopy, the colimit's induction on [h] *)

Example seq_colimit_uniq_inj {A : Sequence} E (F G : Colimit A -> E)
  (h : forall n, F o inj A n == G o inj A n) H (n : nat) (a : A n)
  : seq_colimit_uniq E F G h H (inj A n a) = h n a
  := idpath.

(** * 4. Contractible sequences *)

(** A sequence of contractible types has a contractible colimit;
    Corollary 7.7, item 1, for [k = -2]. *)
Definition contr_colim_contr_seq `{Funext} (A : Sequence)
  : (forall k, Contr (A k)) -> Contr (Colimit A).
Proof.
  intro h_seqcontr; pose (unit_seq := Build_Sequence (fun _ => Unit) (fun _ _ => tt)).
  srapply (contr_equiv' (Colimit unit_seq)).
  - symmetry; srapply equiv_functor_colimit.
    srapply Build_diagram_equiv; srapply Build_DiagramMap.
    * exact (fun _ _ => tt).
    * intros n m p a; destruct p; reflexivity.
  - srapply (Build_Contr _ (inj unit_seq 0 tt)); intro y; symmetry; revert y.
    srapply seq_colimit_uniq.
    * intros n a; destruct a; induction n as [ | n r].
      + reflexivity.
      + exact (glue unit_seq n tt @ r).
    * intro n; destruct a; rewrite ap_idmap, ap_const, concat_p1; reflexivity.
Defined. (* computes: SequentialPaths' trunc_seq_colim is by induction through it *)
