(** The ordinal of ordinals: [A < B] when [A] is an initial segment of
    [B], a mere relation under Univalence; [a < b] in an ordinal
    exactly when the initial segment at [a] is below the one at [b];
    under Univalence [Ordinal] is itself an ordinal; every ordinal is
    isomorphic to its own initial segment in [Ordinal], and to no
    initial segment of itself.

    Re-proved from Coq-HoTT Sets.Ordinals (lt_Ordinal,
    is_mere_relation_lt_on_Ordinal, bound, bound_property,
    isembedding_initial_segment, Ordinal_is_ordinal,
    isomorphism_to_initial_segment, ordinal_initial), which is above
    the kernel line of docs/standards/kernel.md. Upstream assumes
    [PropResizing]; here the definition of [<] forces the relation of
    an ordinal into its carrier's universe (the inferred constraint on
    [Ordinal]'s universes), and nothing else is assumed. Statements
    follow HoTT Book definition 10.3.19 ([A < B] stated as [A = ↓b] for
    some [b]) and theorem 10.3.20;
    [orderiso_initial_segment_self] is the isomorphism [A ≅ Ord/A] of
    the second proof of lemma 10.3.21.

    Contents:
    1. The order on [Ordinal]; the bound of a segment
    2. Initial segments embed the order
    3. [Ordinal] is an ordinal
    4. An ordinal and its initial segment in [Ordinal]

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (lt_Ordinal,
    is_mere_relation_lt_on_Ordinal, bound, bound_property,
    isembedding_initial_segment, Ordinal_is_ordinal,
    isomorphism_to_initial_segment, ordinal_initial); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 840 upstream lines; reproved.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.OrderTheory Require Import WellFounded Ordinal Simulation InitialSegment.
Local Open Scope hierarchy_scope.

(** * 1. The order on [Ordinal]; the bound of a segment *)

(** [A < B] when [A] is the initial segment of [B] at some element. *)
Global Instance lt_Ordinal : Lt Ordinal
  := fun A B => {b : B & A = initial_segment b}.

Global Instance ishprop_lt_Ordinal `{Univalence} (A B : Ordinal)
  : IsHProp (A < B).
Proof.
  apply ishprop_sigma_disjoint.
  intros b b' p p'. apply (injective initial_segment). exact (p^ @ p').
Qed.

Definition bound {A B : Ordinal} (h : A < B) : B := h.1.

Definition bound_property {A B : Ordinal} (h : A < B)
  : A = initial_segment (bound h)
  := h.2.

(** * 2. Initial segments embed the order *)

Section Embedding.
  Context `{Univalence}.

  Lemma isembedding_initial_segment {A : Ordinal} (a b : A)
    : a < b <-> initial_segment a < initial_segment b.
  Proof.
    split.
    - intros r. exists (seg_in a r).
      exact (path_initial_segment_simulation seg_out (seg_in a r)).
    - intros [x p].
      assert (e : a = seg_out x).
      { apply (injective initial_segment).
        exact (p @ (path_initial_segment_simulation seg_out x)^). }
      exact (transport (fun z => z < b) e^ (seg_property x)).
  Qed.

  Definition path_initial_segment_bound {A B : Ordinal} (h : A < B)
    : initial_segment (bound h) = A
    := (bound_property h)^.
End Embedding.

(** * 3. [Ordinal] is an ordinal *)

Section OrdinalOfOrdinals.
  Context `{Univalence}.

  Global Instance isordinal_Ordinal : IsOrdinal Ordinal.
  Proof.
    constructor.
    - exact _.
    - exact _.
    - intros A B h.
      pose (toB := fun a : A => bound (fst (h (initial_segment a)) (a; idpath))).
      pose (toA := fun b : B => bound (snd (h (initial_segment b)) (b; idpath))).
      assert (eB : forall a, initial_segment (toB a) = initial_segment a)
        by (intros a; exact (path_initial_segment_bound _)).
      assert (eA : forall b, initial_segment (toA b) = initial_segment b)
        by (intros b; exact (path_initial_segment_bound _)).
      srapply path_ordinal.
      + srapply equiv_adjointify.
        * exact toB.
        * exact toA.
        * intros b. apply (injective initial_segment). exact (eB _ @ eA b).
        * intros a. apply (injective initial_segment). exact (eA _ @ eB a).
      + intros a a'. cbn.
        split.
        * intros r. apply isembedding_initial_segment.
          rewrite (eB a), (eB a'). apply isembedding_initial_segment. exact r.
        * intros r. apply isembedding_initial_segment in r.
          rewrite (eB a), (eB a') in r. apply isembedding_initial_segment. exact r.
    - intros A. constructor. intros C [a p]. destruct p^. clear p.
      induction (well_founded a) as [a _ IH].
      constructor. intros D [x q]. destruct q^. clear q.
      rewrite <- (path_initial_segment_simulation seg_out x).
      exact (IH (seg_out x) (seg_property x)).
    - intros C B A [x p] [a q]. destruct q^. destruct p^.
      exists (seg_out x).
      exact (path_initial_segment_simulation seg_out x)^.
  Qed.

  Definition ordinal_of_ordinals : Ordinal := Build_Ordinal Ordinal _ _.
End OrdinalOfOrdinals.

(** * 4. An ordinal and its initial segment in [Ordinal] *)

Section SelfSegment.
  Context `{Univalence}.

  (** An ordinal is the ordinal of the ordinals below it. *)
  Definition orderiso_initial_segment_self (B : Ordinal)
    : OrderIso B (initial_segment (A := Ordinal) B).
  Proof.
    srapply exist.
    - srapply equiv_adjointify.
      + intros b. exact (seg_in (initial_segment b) (b; idpath)).
      + intros x. exact (bound (seg_property x)).
      + intros x. apply path_sigma_hprop. cbn.
        exact (path_initial_segment_bound (seg_property x)).
      + intros b. reflexivity.
    - intros b b'. cbn. apply isembedding_initial_segment.
  Defined. (* data: its value is computed with *)

  (** No ordinal is isomorphic to an initial segment of itself. *)
  Lemma ordinal_initial (O : Ordinal) (a : O)
    : OrderIso O (initial_segment a) -> Empty.
  Proof.
    intros f.
    pose (h := exist (fun b : O => O = initial_segment b) a (path_ordinal f.1 f.2) : O < O).
    exact (irreflexivity (A := Ordinal) O h).
  Qed.

  (** The bound of a proof computes to the element it names. *)
  Example bound_unit (p : ordinal_empty = initial_segment (A := ordinal_unit) tt)
    : bound (A := ordinal_empty) (B := ordinal_unit)
        (exist (fun b : ordinal_unit => ordinal_empty = initial_segment b) tt p)
      = tt
    := idpath.
End SelfSegment.
