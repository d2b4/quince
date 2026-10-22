(** Countable types. A type is countable when there merely is a
    surjection from [nat] onto [maybe X], so that the empty type is
    countable too; an inhabited countable type is the image of [nat]
    itself. Countable types pass along surjections and equivalences, and
    [nat], [Empty], [Unit], the standard finite types, binary sums,
    binary products (by the Cantor pairing [diag_pair] of
    Hierarchy/DiagonalSum) and decidable subtypes of countable types are
    countable; in particular [nat + nat] and [nat × nat]. Uncountable
    types are Uncountable.v.

    Adapted from agda-unimath (commit 75518656), modules
    set-theory.countable-sets ([is-countable], the first definition;
    [is-directly-countable-is-countable],
    [is-countable-is-countably-indexed], [is-countable-equiv],
    [is-countable-ℕ], [is-countable-empty], [is-countable-unit],
    [is-countable-coproduct], [is-countable-product],
    [is-countable-Fin-Set],
    [is-countable-decidable-subset-is-countable]); Egbert Rijke, Fredrik Bakke and the agda-unimath
    contributors. Upstream's [map-ℕ-to-ℕ×ℕ] is an equivalence; here the
    pairing is the surjection [diag_pair], and [nat + nat] is the image
    of [nat] under [nat_split], even numbers left and odd right.

    Contents:
    1. Countable types
    2. Closure under images and equivalences
    3. [nat], [Empty], [Unit] and the finite types
    4. Sums and products
    5. Decidable subtypes

    Layer: Combinatorics.
    Dependencies: Maybe, KFiniteTypes; Hierarchy DiagonalSum;
    HoTT Basics, Types, Truncations.Core, Truncations.Connectedness,
    Spaces.Nat.Core, Spaces.Finite.Fin.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import DiagonalSum.
From Quince.Combinatorics Require Import Maybe KFiniteTypes.
Local Open Scope nat_scope.

(** * 1. Countable types *)

Definition IsCountable (X : Type) : Type
  := merely {f : nat -> maybe X & IsSurjection f}.

Definition countable_maybe_surjection {X : Type} (f : nat -> maybe X)
  `{s : IsSurjection f}
  : IsCountable X
  := tr (f; s).

(** [nat] onto [X] gives [nat] onto [maybe X], with [0] for [nothing]. *)
Definition maybe_shift {X : Type} (g : nat -> X) (n : nat) : maybe X
  := match n with O => nothing | S n => just (g n) end.

Example maybe_shift_example : maybe_shift (fun n : nat => S n) 3 = just 3
  := idpath.

Lemma countable_surjection {X : Type} (g : nat -> X) `{IsSurjection g}
  : IsCountable X.
Proof.
  refine (@countable_maybe_surjection _ (maybe_shift g) _). apply BuildIsSurjection.
  intros [x | []].
  - exact (Trunc_functor (-1) (fun h => (S h.1; ap just h.2)) (surj_hfiber g x)).
  - exact (tr (O; idpath)).
Qed.

(** The map back, sending [nothing] to a chosen point. *)
Definition maybe_default {X : Type} (x0 : X) (f : nat -> maybe X) (n : nat) : X
  := match f n with inl x => x | inr _ => x0 end.

Example maybe_default_example
  : maybe_default 7 (maybe_shift (fun n : nat => S n)) 0 = 7
  := idpath.

Lemma surjection_countable {X : Type} (x0 : X) (c : IsCountable X)
  : merely {g : nat -> X & IsSurjection g}.
Proof.
  strip_truncations. destruct c as [f s]. apply tr.
  exists (maybe_default x0 f). apply BuildIsSurjection. intro x.
  pose proof (surj_hfiber f (just x)) as h. strip_truncations. apply tr.
  exists h.1. unfold maybe_default. rewrite h.2. reflexivity.
Qed.

(** * 2. Closure under images and equivalences *)

Lemma countable_image {X Y : Type} (h : X -> Y) `{IsSurjection h}
  (c : IsCountable X)
  : IsCountable Y.
Proof.
  strip_truncations. destruct c as [f s].
  refine (@countable_maybe_surjection _ (functor_sum h idmap o f) _).
  srapply issurj_compose. exact (issurj_functor_sum h idmap).
Qed.

Definition countable_equiv {X Y : Type} (e : X <~> Y)
  : IsCountable X -> IsCountable Y
  := countable_image e.

(** * 3. [nat], [Empty], [Unit] and the finite types *)

Lemma countable_nat : IsCountable nat.
Proof.
  exact (countable_surjection idmap).
Qed.

Lemma countable_empty : IsCountable Empty.
Proof.
  refine (@countable_maybe_surjection _ (fun _ => nothing) _).
  apply BuildIsSurjection.
  intros [[] | []]. exact (tr (O; idpath)).
Qed.

Lemma countable_unit : IsCountable Unit.
Proof.
  refine (@countable_surjection _ (fun _ : nat => tt) _). apply BuildIsSurjection.
  intros []. exact (tr (O; idpath)).
Qed.

(** * 4. Sums and products *)

(** Even numbers to the left, odd numbers to the right. *)
Fixpoint nat_split (n : nat) : nat + nat
  := match n with
     | O => inl O
     | S O => inr O
     | S (S n) => functor_sum S S (nat_split n)
     end.

Example nat_split_example : (nat_split 4, nat_split 7) = (inl 2, inr 3)
  := idpath.

Lemma nat_split_double (k : nat)
  : nat_split (k + k) = inl k /\ nat_split (S (k + k)) = inr k.
Proof.
  induction k as [|k [IHl IHr]]; [exact (idpath, idpath) |].
  rewrite nat_add_succ_r. exact (ap (functor_sum S S) IHl, ap (functor_sum S S) IHr).
Qed.

Global Instance issurj_nat_split : IsSurjection nat_split.
Proof.
  apply BuildIsSurjection. intros [k | k].
  - exact (tr (k + k; fst (nat_split_double k))).
  - exact (tr (S (k + k); snd (nat_split_double k))).
Qed.

Global Instance issurj_diag_pair : IsSurjection diag_pair.
Proof.
  apply BuildIsSurjection. intros [k j].
  exact (tr (k + tri (k + j); diag_pair_surjective k j)).
Qed.

(** A pair of [maybe]s gives a [maybe] of the sum. *)
Definition maybe_sum {X Y : Type} (z : maybe X + maybe Y) : maybe (X + Y)
  := match z with
     | inl (inl x) => just (inl x)
     | inr (inl y) => just (inr y)
     | _ => nothing
     end.

Example maybe_sum_example
  : maybe_sum (X := nat) (Y := Bool) (inr (just true)) = just (inr true)
  := idpath.

Lemma countable_sum {X Y : Type} (cx : IsCountable X) (cy : IsCountable Y)
  : IsCountable (X + Y).
Proof.
  strip_truncations. destruct cx as [f sf], cy as [g sg].
  refine (@countable_maybe_surjection _ (maybe_sum o functor_sum f g o nat_split) _).
  srapply issurj_compose.
  - srapply issurj_compose. exact (issurj_functor_sum f g).
  - apply BuildIsSurjection. intros [[x | y] | []].
    + exact (tr (inl (inl x); idpath)).
    + exact (tr (inr (inl y); idpath)).
    + exact (tr (inl (inr tt); idpath)).
Qed.

(** A pair of [maybe]s gives a [maybe] of the product. *)
Definition maybe_prod {X Y : Type} (z : maybe X * maybe Y) : maybe (X * Y)
  := match z with
     | (inl x, inl y) => just (x, y)
     | _ => nothing
     end.

Example maybe_prod_example
  : maybe_prod (X := nat) (Y := Bool) (just 2, just false) = just (2, false)
  := idpath.

Lemma countable_prod {X Y : Type} (cx : IsCountable X) (cy : IsCountable Y)
  : IsCountable (X * Y).
Proof.
  strip_truncations. destruct cx as [f sf], cy as [g sg].
  refine (@countable_maybe_surjection _ (maybe_prod o functor_prod f g o diag_pair) _).
  srapply issurj_compose.
  - srapply issurj_compose. exact (issurj_functor_prod f g).
  - apply BuildIsSurjection. intros [[x y] | []].
    + exact (tr ((inl x, inl y); idpath)).
    + exact (tr ((inr tt, inr tt); idpath)).
Qed.

Corollary countable_nat_sum_nat : IsCountable (nat + nat).
Proof.
  exact (countable_sum countable_nat countable_nat).
Qed.

Corollary countable_nat_prod_nat : IsCountable (nat * nat).
Proof.
  exact (countable_prod countable_nat countable_nat).
Qed.

Lemma countable_fin (n : nat) : IsCountable (Fin n).
Proof.
  induction n as [|n IH].
  - exact countable_empty.
  - exact (countable_sum IH countable_unit).
Qed.

(** * 5. Decidable subtypes *)

Section DecidableSubtype.
  Context {X : Type} (P : X -> Type) `{forall x, IsHProp (P x)}
    `{forall x, Decidable (P x)}.

  (** Keep the elements in [P], drop the rest. *)
  Definition maybe_restrict (z : maybe X) : maybe {x : X & P x}
    := match z with
       | inl x => match dec (P x) with inl p => just (x; p) | inr _ => nothing end
       | inr _ => nothing
       end.

  Lemma countable_decidable_subtype (c : IsCountable X)
    : IsCountable {x : X & P x}.
  Proof.
    strip_truncations. destruct c as [f s].
    refine (@countable_maybe_surjection _ (maybe_restrict o f) _).
    srapply issurj_compose. apply BuildIsSurjection. intros [[x p] | []].
    - apply tr. exists (inl x). simpl. destruct (dec (P x)) as [p' | np].
      + exact (ap just (path_sigma_hprop (x; p') (x; p) idpath)).
      + exact (Empty_rec (np p)).
    - exact (tr (inr tt; idpath)).
  Qed.
End DecidableSubtype.

Example maybe_restrict_example
  : maybe_restrict (fun b : Bool => b = true) (just false) = nothing
  := idpath.
