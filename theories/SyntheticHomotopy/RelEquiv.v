(** Relational equivalences, after Peter LeFanu Lumsdaine: a relation
    [R : A -> B -> Type] whose fibres over each point of either side are
    contractible. Every equivalence gives one, by its graph, and every
    relational equivalence gives an equivalence. The inverse of a
    relational equivalence is its converse relation, so inverting twice
    is the identity judgmentally, which [Equiv] does not give; the price
    is a universe level higher.

    Adapted from Coq-HoTT (commit fd312335), module Equiv.Relational
    (lines 1–64); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Equiv.Relational; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 64 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.

Local Open Scope path_scope.

(** * Relational equivalences *)

(** This definition is due to Peter LeFanu Lumsdaine on the HoTT mailing list.  This definition gives more judgmental properties, though has the downside of jumping universe levels. *)

Record RelEquiv A B :=
  { equiv_rel : A -> B -> Type;
    relequiv_contr_f :: forall a, Contr { b : B & equiv_rel a b };
    relequiv_contr_g :: forall b, Contr { a : A & equiv_rel a b } }.

Arguments equiv_rel {A B} _ _ _.

Definition issig_relequiv {A B}
  : { equiv_rel : A -> B -> Type
    | { f : forall a, Contr { b : B & equiv_rel a b }
      | forall b, Contr { a : A & equiv_rel a b } } }
      <~> RelEquiv A B.
Proof.
  issig.
Defined. (* data: an equivalence; its map is computed with *)

Definition relequiv_of_equiv {A B} (e : A <~> B) : RelEquiv A B.
Proof.
  exact {| equiv_rel a b := e a = b |}.
  (** The rest is found by typeclass inference! *)
Defined. (* data: a relational equivalence; its relation is computed with *)

Definition equiv_of_relequiv {A B} (e : RelEquiv A B) : A <~> B.
Proof.
  refine (equiv_adjointify
            (fun a => (center { b : B & equiv_rel e a b}).1)
            (fun b => (center { a : A & equiv_rel e a b}).1)
            _ _);
    intro x; cbn.
  { refine (ap pr1 (contr _) : _.1 = (x; _).1).
    exact (center {a : A & equiv_rel e a x}).2. }
  { refine (ap pr1 (contr _) : _.1 = (x; _).1).
    exact (center {b : B & equiv_rel e x b}).2. }
Defined. (* data: an equivalence; its map is computed with *)

Definition RelIsEquiv {A B} (f : A -> B)
  := { r : RelEquiv A B | forall x, (center { b : B & equiv_rel r x b }).1 = f x }.

(** * Judgmental property *)

Definition inverse_relequiv {A B} (e : RelEquiv A B) : RelEquiv B A
  := {| equiv_rel a b := equiv_rel e b a |}.

Definition reinv_V {A B} (e : RelEquiv A B)
  : inverse_relequiv (inverse_relequiv e) = e
  := 1.

Definition relequiv_idmap A : RelEquiv A A
  := {| equiv_rel a b := a = b |}.

(** The relational equivalence of an equivalence takes each point to its image. *)
Example equiv_of_relequiv_of_equiv {A B} (e : A <~> B) (a : A)
  : equiv_of_relequiv (relequiv_of_equiv e) a = e a
  := idpath.

(** The relation of the identity is the path type. *)
Example relequiv_idmap_rel A (a b : A)
  : equiv_rel (relequiv_idmap A) a b = (a = b)
  := idpath.

(** An equivalence is a relational one through its graph. *)
Example relisequiv_equiv {A B} (e : A <~> B) : RelIsEquiv e
  := (relequiv_of_equiv e; fun _ => idpath).
