(** Bounded search on the natural numbers: a decidable predicate that
    is merely satisfied somewhere is satisfied at a computable least
    witness.

    Translated from UniMath.Combinatorics.BoundedSearch
    (Auke Booij, November 2017) into the Coq-HoTT foundation.  Coq-HoTT
    carries its own port of the same argument as HoTT.Misc.BoundedSearch;
    this file re-proves it inside Quince.  Unlike upstream, the
    minimality predicate is propositionally truncated so no function
    extensionality is needed.

    Contents:
    1. Minimal witnesses [is_minimal], [min_n]
    2. Search below a bound [bounded_search]
    3. From mere existence to a witness [minimal_n]

    Layer: Combinatorics.

    Provenance: UniMath; module UniMath.Combinatorics.BoundedSearch; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 124 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.

Local Open Scope nat_scope.
Local Open Scope type_scope.

Section BoundedSearch.

  Context (P : nat -> Type) `{forall n, IsHProp (P n)}
          (P_dec : forall n, Decidable (P n)).

  (** * 1. Minimal witnesses *)

  Definition is_minimal (n : nat) : Type := forall m : nat, P m -> n <= m.

  (** A least witness.  Minimality is truncated so that the type is a
      proposition without function extensionality. *)
  Definition min_n : Type := { n : nat & P n * merely (is_minimal n) }.

  Global Instance ishprop_min_n : IsHProp min_n.
  Proof.
    apply ishprop_sigma_disjoint.
    intros n n' [p m] [p' m'].
    strip_truncations.
    apply leq_antisym.
    - exact (m n' p').
    - exact (m' n p).
  Qed.

  (** * 2. Search below a bound *)

  (** A least witness at or below n. *)
  Definition smaller (n : nat) : Type :=
    { l : nat & P l * is_minimal l * (l <= n) }.

  Definition smaller_succ (n : nat) : smaller n -> smaller n.+1.
  Proof.
    intros [l [[p m] z]].
    exact (l; (p, m, leq_succ_r z)).
  Defined. (* data: its value is computed with *)

  Definition bounded_search (n : nat)
    : smaller n + (forall l : nat, l <= n -> ~ P l).
  Proof.
    induction n as [| n IHn].
    - destruct (P_dec 0) as [h | nh].
      + left. exact (0; (h, fun m _ => leq_zero_l m, leq_refl 0)).
      + right. intros l Hl p. apply nh.
        exact (transport P (leq_antisym Hl (leq_zero_l l)) p).
    - destruct IHn as [s | none].
      + left. exact (smaller_succ n s).
      + destruct (P_dec n.+1) as [h | nh].
        * left. refine (n.+1; (h, _, leq_refl _)).
          intros m pm.
          destruct (leq_dichotomy n.+1 m) as [Hle | Hgt].
          -- exact Hle.
          -- destruct (none m (leq_pred' Hgt) pm).
        * right. intros l Hl pl.
          destruct (leq_succ_dichotomy Hl) as [e | Hle].
          -- apply nh. exact (transport P e pl).
          -- exact (none l Hle pl).
  Defined. (* data: its value is computed with *)

  (** * 3. From mere existence to a witness *)

  Definition n_to_min_n (n : nat) (p : P n) : min_n.
  Proof.
    destruct (bounded_search n) as [[l [[pl ml] _]] | none].
    - exact (l; (pl, tr ml)).
    - destruct (none n (leq_refl n) p).
  Defined. (* data: its value is computed with *)

  Definition prop_n_to_min_n (P_inhab : hexists P) : min_n :=
    Trunc_rec (fun np => n_to_min_n np.1 np.2) P_inhab.

  Definition minimal_n (P_inhab : hexists P) : { n : nat & P n } :=
    ((prop_n_to_min_n P_inhab).1; fst (prop_n_to_min_n P_inhab).2).

  Definition minimal_n_is_minimal (P_inhab : hexists P)
    : merely (is_minimal (minimal_n P_inhab).1) :=
    snd (prop_n_to_min_n P_inhab).2.

End BoundedSearch.

(** The least n with n = 3 is 3, by computation. *)
Example minimal_n_three
  : (minimal_n (fun n => n = 3) _ (tr (3; idpath))).1 = 3 := idpath.
