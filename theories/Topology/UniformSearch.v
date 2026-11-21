(** Uniform search on sequences: for a searchable type [A], every
    decidable family over [nat -> A] with a modulus of uniform
    continuity has a universal witness, built by searching [A] one term
    at a time down to the modulus.

    Re-proved from Coq-HoTT Misc.CompactTypes, section [Uniform_Search]
    ([uniformly_searchable], [uniformsearch_witness],
    [uniformsearch_witness_spec],
    [has_uniformly_searchable_seq_issearchable]), which follows Martín
    Escardó's TypeTopology.UniformSearch; contributors thchatzidiamantis
    and Dan Christensen. Differences: uniform searchability asks for a
    modulus [IsUModulus n P] into paths rather than uniform continuity
    into [Type] with its trivial structure, which Coq-HoTT's proof reads
    at level [0] only and which is logically equivalent to it;
    [uniformly_searchable] and [has_uniformly_searchable_seq_issearchable]
    are [IsUniformlySearchable] and [isuniformlysearchable_seq].

    Contents:
    1. Uniformly searchable types
    2. The witness on sequences

    Layer: Topology.

    Provenance: Coq-HoTT; module HoTT.Misc.CompactTypes (section
    Uniform_Search); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 434
    upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import NatSeq.
From Quince Require Import Topology.UStructure Combinatorics.CompactTypes
  Combinatorics.CompactClosure.

Local Open Scope nat_scope.

(** * 1. Uniformly searchable types *)

(** Every decidable family with a modulus has a universal witness. *)
Definition IsUniformlySearchable (A : Type) `{UCloseness A} : Type
  := forall (P : A -> Type) (dP : forall a, Decidable (P a)) (n : nat),
       IsUModulus n P -> {w : A & P w -> forall u : A, P u}.

Definition isuniformlysearchable_issearchable {A : Type} `{UCloseness A}
  (s : IsSearchable A)
  : IsUniformlySearchable A
  := fun P dP _ _ => s P dP.

(** * 2. The witness on sequences *)

Section UniformSearch.

  Context {A : Type} (sA : IsSearchable A).

  (** The witness for a modulus [n]; the property of [n] is not used
      here. At [n.+1], the head is a universal witness of the families
      [x ↦ P (seq_cons x w)], [w] the witness at [n] for [x] fixed. *)
  Definition uniformsearch_witness (n : nat) (P : (nat -> A) -> Type)
    (dP : forall f, Decidable (P f))
    : nat -> A.
  Proof.
    induction n in P, dP |- *.
    - exact (fun _ => inhabited_issearchable sA).
    - pose (g Q dQ := Q (IHn Q dQ)).
      pose (wA := (sA (fun x => g (P o seq_cons x) _) _).1).
      exact (seq_cons wA (IHn (P o seq_cons wA) _)).
  Defined. (* data: the witness is computed *)

  Definition uniformsearch_witness_spec {n : nat} (P : (nat -> A) -> Type)
    (dP : forall f, Decidable (P f)) (is_mod : IsUModulus n P)
    (h : P (uniformsearch_witness n P dP))
    : forall u : nat -> A, P u.
  Proof.
    induction n in P, dP, is_mod, h |- *.
    - intro u.
      refine (transport idmap _ h).
      apply is_mod, seq_us_zero.
    - intro u.
      refine (transport idmap
                (is_mod _ _ (fun k _ => seq_cons_head_tail u k)) _).
      refine (IHn (P o seq_cons (u 0)) _ (isumodulus_seq_cons P n _ is_mod) _ _).
      exact ((sA (fun y => P (seq_cons y
                             (uniformsearch_witness n (P o seq_cons y) _))) _).2
               h (u 0)).
  Defined. (* data: the transports are computed with *)

  Definition isuniformlysearchable_seq : IsUniformlySearchable (nat -> A)
    := fun P dP n c => (uniformsearch_witness n P dP; uniformsearch_witness_spec P dP c).

End UniformSearch.

(** [nat -> Bool] is uniformly searchable; a family depending on the
    first term only is searched at modulus [1]. *)
Example uniformsearch_witness_head
  : uniformsearch_witness issearchable_bool 1 (fun s => s 0 = true) _ 0 = false
  := idpath.
