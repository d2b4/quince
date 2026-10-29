(** Infinitely many indices: [infinitely T] says that beyond every
    index there is an index in [T]. What does not hold eventually fails
    infinitely often ([infinitely_of_not_eventually]). The infinite
    pigeonhole [first_infinite]: if infinitely many indices are each
    covered by an entry of a list, some entry, the first, covers
    infinitely many of them; [ExcludedMiddle] says which entry is first.
    Topology/CompleteTotallyBounded's stages, Probability/Oscillation's
    crossings and Analysis/MonotoneSubsequence's peaks are stated with
    it.

    Original.

    Contents:
    1. Infinitely many indices
    2. The infinite pigeonhole

    Layer: Combinatorics.
    Dependencies: Hierarchy List; HoTT Basics, Types, Truncations,
    Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List.

(** * 1. Infinitely many indices *)

(** Beyond every index there is an index in [T]. *)
Definition infinitely (T : nat -> Type) : Type
  := forall M : nat, merely {n : nat & ((M <= n)%nat * T n)%type}.

Example infinitely_at (T : nat -> Type)
  : infinitely T = forall M : nat, merely {n : nat & ((M <= n)%nat * T n)%type} := idpath.

Example infinitely_true : infinitely (fun _ => Unit) := fun M => tr (M; (leq_refl M, tt)).

(** What does not hold eventually fails infinitely often. *)
Lemma infinitely_of_not_eventually `{ExcludedMiddle} (P Q : nat -> Type)
  (hPQ : forall n, ~ Q n -> P n) (ne : ~ merely {N : nat & forall n : nat, (N <= n)%nat -> P n})
  : infinitely Q.
Proof.
  intros N. destruct (LEM (merely {n : nat & ((N <= n)%nat * Q n)%type}) _) as [t | f];
    [exact t |].
  apply Empty_rec, ne, tr. exists N. intros n hn. apply hPQ. intros q. exact (f (tr (n; (hn, q)))).
Qed.

(** * 2. The infinite pigeonhole *)

Section Pigeonhole.

  Context `{Funext} `{ExcludedMiddle}.

  (** If infinitely many indices of [T] are each covered by an entry of
      [l], the first entry of [l] that covers infinitely many of them.
      Past an entry that covers only finitely many, the indices of [T]
      it does not cover are still infinitely many. *)
  Definition first_infinite {A : Type} (P : A -> nat -> Type) (l : list A)
    : forall (T : nat -> Type), infinitely T
      -> (forall n, T n -> merely {a : A & (InList a l * P a n)%type})
      -> {a : A & (InList a l * infinitely (fun n => (T n * P a n)%type))%type}.
  Proof.
    induction l as [| a l IH]; intros T hT cov.
    - apply Empty_rec. pose proof (hT 0%nat) as h. strip_truncations. destruct h as [n [_ t]].
      pose proof (cov n t) as c. strip_truncations. exact (fst c.2).
    - destruct (LEM (infinitely (fun n => (T n * P a n)%type)) _) as [i | ni].
      + exact (a; (inl idpath, i)).
      + assert (hT' : infinitely (fun n => (T n * ~ P a n)%type)).
        { assert (b : merely {M0 : nat & forall n, (M0 <= n)%nat -> T n -> ~ P a n}).
          { destruct (LEM (merely {M0 : nat & forall n, (M0 <= n)%nat -> T n -> ~ P a n}) _)
              as [b | nb]; [exact b |].
            elim ni. intros M.
            destruct (LEM (merely {n : nat & ((M <= n)%nat * (T n * P a n))%type}) _)
              as [c | nc]; [exact c |].
            elim nb. exact (tr (M; fun n hn t q => nc (tr (n; (hn, (t, q)))))). }
          intros M. strip_truncations. destruct b as [M0 b].
          refine (Trunc_functor (-1) _ (hT (nat_max M M0))). intros [n [hn t]].
          exact (n; (leq_trans (leq_nat_max_l M M0) hn,
                     (t, b n (leq_trans (leq_nat_max_r M M0) hn) t))). }
        assert (cov' : forall n, (T n * ~ P a n)%type
                                 -> merely {a' : A & (InList a' l * P a' n)%type}).
        { intros n [t np]. refine (Trunc_functor (-1) _ (cov n t)).
          intros [a' [[q | h] p]].
          - destruct q. exact (Empty_rec (np p)).
          - exact (a'; (h, p)). }
        destruct (IH _ hT' cov') as [a' [h i]].
        refine (a'; (inr h, fun M => Trunc_functor (-1) _ (i M))).
        intros [n [hn [[t _] p]]]. exact (n; (hn, (t, p))).
  Defined. (* computes: a search along the list, each test decided by [LEM] *)

End Pigeonhole.
