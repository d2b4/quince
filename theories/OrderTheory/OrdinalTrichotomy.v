(** Trichotomy for ordinals under excluded middle: two elements of an
    ordinal are merely related one way, equal, or related the other
    way. By well-founded induction on both, if neither has a
    predecessor at or above the other, they have the same predecessors
    and are equal by extensionality. A predicate with a solution then
    merely has a least one, below or equal to every other solution.

    Re-proved from Coq-HoTT Sets.Ordinals ([trichotomy_ordinal],
    [ordinal_has_minimal_hsolutions]); Dominik Kirst. Coq-HoTT's
    [a < b \/ a = b \/ b < a] is written out as
    [merely (a < b + (a = b + b < a))], and its [a < b \/ a = b] as
    [merely (a < b + (a = b))].

    Contents:
    1. Trichotomy
    2. Least solutions of a predicate

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (trichotomy_ordinal,
    ordinal_has_minimal_hsolutions); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 840 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.OrderTheory Require Import WellFounded Ordinal.
Local Open Scope hierarchy_scope.

Section Trichotomy.
  Context `{ExcludedMiddle} {A : Type} `{IsOrdinal A}.

  (** * 1. Trichotomy *)

  Theorem trichotomy_ordinal (a b : A) : merely ((a < b) + ((a = b) + (b < a)))%type.
  Proof.
    revert b. induction (well_founded a) as [a _ IHa]. intros b.
    induction (well_founded b) as [b _ IHb].
    destruct (LEM (merely {b' : A & ((b' < b) * merely ((a = b') + (a < b')))%type}) _)
      as [h1 | h1].
    - revert h1. apply Trunc_rec. intros [b' [b'_b Hb']].
      revert Hb'. apply Trunc_rec. intros [a_b' | a_b'].
      + apply tr. left. destruct a_b'^. exact b'_b.
      + apply tr. left. exact (transitivity a_b' b'_b).
    - destruct (LEM (merely {a' : A & ((a' < a) * merely ((a' = b) + (b < a')))%type}) _)
        as [h2 | h2].
      + revert h2. apply Trunc_rec. intros [a' [a'_a Ha']].
        revert Ha'. apply Trunc_rec. intros [a'_b | b_a'].
        * apply tr. right. right. destruct a'_b. exact a'_a.
        * apply tr. right. right. exact (transitivity b_a' a'_a).
      + (* Neither has a predecessor at or above the other, so they
           have the same predecessors. *)
        apply tr. right. left.
        apply extensional. intros c. split.
        * intros c_a. apply (LEM_to_DNE _ _ (ordinal_mere c b)). intros not_c_b.
          apply h2. apply tr. exists c. split.
          -- exact c_a.
          -- refine (Trunc_rec _ (IHa c c_a b)). intros [c_b | [e | b_c]].
             ++ destruct (not_c_b c_b).
             ++ exact (tr (inl e)).
             ++ exact (tr (inr b_c)).
        * intros c_b. apply (LEM_to_DNE _ _ (ordinal_mere c a)). intros not_c_a.
          apply h1. apply tr. exists c. split.
          -- exact c_b.
          -- refine (Trunc_rec _ (IHb c c_b)). intros [a_c | [e | c_a]].
             ++ exact (tr (inr a_c)).
             ++ exact (tr (inl e)).
             ++ destruct (not_c_a c_a).
  Qed.

  (** * 2. Least solutions of a predicate *)

  (** A predicate with a solution merely has one below or equal to
      every solution. *)
  Theorem ordinal_has_minimal_solutions (P : A -> HProp)
    : merely {a : A & P a} ->
      merely {a : A & (P a * forall b, P b -> merely ((a < b) + (a = b)))%type}.
  Proof.
    apply Trunc_rec. intros [a Ha]. induction (well_founded a) as [a _ IH].
    destruct (LEM (merely {b : A & (P b * (b < a))%type}) _) as [h | h].
    - revert h. apply Trunc_rec. intros [b [Pb ba]]. exact (IH b ba Pb).
    - apply tr. exists a. split; [exact Ha|]. intros b Pb.
      refine (Trunc_rec _ (trichotomy_ordinal a b)). intros [ab | [e | ba]].
      + exact (tr (inl ab)).
      + exact (tr (inr e)).
      + destruct (h (tr (b; (Pb, ba)))).
  Qed.
End Trichotomy.
