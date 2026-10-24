(** Injective maps between finite types [Fin n]. A property decidable
    at each index is decided for all indices, or fails at a computed
    one (FinSearch's [search_fin] on the negation); so injectivity of a map [Fin n -> Fin m] is decided, with two
    colliding places when it fails. An injective map [Fin n -> Fin n]
    is an equivalence: follow it by the transposition carrying the
    image of the last place back to the last place; the result fixes
    the last place, so it restricts to an injective map on [Fin n],
    an equivalence by induction, and the whole map is that equivalence
    plus the last place, then the transposition. In the same way an
    injective map of [Fin n] that sends no index to a smaller one is
    the identity.

    Original over the kernel's [fin_transpose_last_with] and
    [unfunctor_sum_l]; the statement shape is Mathlib's
    [Finite.injective_iff_bijective].

    Contents:
    1. A decision for every index
    2. Deciding injectivity
    3. Injective maps of [Fin n] are equivalences
    4. Maps that move no index down

    Layer: Combinatorics.
    Dependencies: FinSearch; Hierarchy FinNat, FinSets; HoTT Basics,
    Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat.
From Quince.Combinatorics Require Import FinSearch.

Local Open Scope nat_scope.

(** * 1. A decision for every index *)

(** A search for an index where [P] fails. *)
Definition fin_forall_dec {n : nat} (P : Fin n -> Type) (d : forall i, Decidable (P i))
  : (forall i, P i) + {i : Fin n & ~ P i}
  := match search_fin (fun i => ~ P i) (fun i => _) with
     | inl s => inr s
     | inr z => inl (fun i => match d i with inl p => p | inr r => Empty_rec (z i r) end)
     end.

Example fin_forall_dec_one
  : match fin_forall_dec (n := 3) (fun i => fin_to_nat i = 0) (fun i => dec_paths _ _) with
    | inl _ => 0 | inr s => fin_to_nat s.1 end = 1
  := idpath.

(** * 2. Deciding injectivity *)

Definition IsFinInjective {n m : nat} (f : Fin n -> Fin m) : Type
  := forall x y, f x = f y -> x = y.

Definition fin_injective_dec {n m : nat} (f : Fin n -> Fin m)
  : IsFinInjective f + {x : Fin n & {y : Fin n & ((f x = f y) * (x <> y))%type}}.
Proof.
  assert (d : forall x y, Decidable (f x = f y -> x = y)).
  { intros x y. destruct (dec_paths (f x) (f y)) as [p | p].
    - destruct (dec_paths x y) as [q | q].
      + left. exact (fun _ => q).
      + right. exact (fun h => q (h p)).
    - left. intro p'. elim (p p'). }
  destruct (fin_forall_dec (fun x => forall y, f x = f y -> x = y)
              (fun x => match fin_forall_dec _ (d x) with
                        | inl a => inl a
                        | inr (y; r) => inr (fun a => r (a y)) end)) as [a | [x r]].
  - left. exact a.
  - right. destruct (fin_forall_dec _ (d x)) as [a | [y s]]; [elim (r a) |].
    destruct (dec_paths (f x) (f y)) as [p | p].
    + destruct (dec_paths x y) as [q | q]; [elim (s (fun _ => q)) |].
      exact (x; (y; (p, q))).
    + elim (s (fun p' => Empty_rec (p p'))).
Defined. (* data: its value is computed with *)

Example fin_injective_dec_const
  : match fin_injective_dec (n := 2) (m := 2) (fun _ => inr tt) with
    | inl _ => 0 | inr s => fin_to_nat s.2.1 end = 1
  := idpath.

(** * 3. Injective maps of [Fin n] are equivalences *)

Theorem isequiv_fin_injective {n : nat} (f : Fin n -> Fin n) (inj : IsFinInjective f)
  : IsEquiv f.
Proof.
  induction n as [| n IH].
  - snapply isequiv_adjointify; [exact idmap | intros [] | intros []].
  - pose (t := fin_transpose_last_with n (f (inr tt))).
    pose (g := fun x => t (f x)).
    assert (ginj : IsFinInjective g).
    { intros x y p. exact (inj x y (equiv_inj t p)). }
    assert (glast : g (inr tt) = inr tt) by exact (fin_transpose_last_with_with n _).
    assert (gl : forall a, is_inl (g (inl a))).
    { intro a. recall (g (inl a)) as z eqn:p. destruct z as [k | []].
      - rewrite p. exact tt.
      - elim (inl_ne_inr a tt (ginj _ _ (p @ glast^))). }
    pose (h := unfunctor_sum_l g gl).
    assert (hinj : IsFinInjective h).
    { intros x y p. apply (path_sum_inl Unit).
      apply ginj. exact ((unfunctor_sum_l_beta g gl x)^ @ ap inl p @ unfunctor_sum_l_beta g gl y). }
    pose proof (IH h hinj) as he.
    assert (gh : forall x, functor_sum h idmap x = g x).
    { intros [a | []].
      - exact (unfunctor_sum_l_beta g gl a).
      - exact glast^. }
    assert (ge : IsEquiv g) by exact (isequiv_homotopic _ gh).
    refine (isequiv_homotopic (t^-1 o g) _).
    intro x. exact (eissect t (f x)).
Qed.

Definition equiv_fin_injective {n : nat} (f : Fin n -> Fin n) (inj : IsFinInjective f)
  : Fin n <~> Fin n
  := Build_Equiv _ _ f (isequiv_fin_injective f inj).

Example equiv_fin_injective_apply {n : nat} (f : Fin n -> Fin n) (inj : IsFinInjective f)
  (x : Fin n) : equiv_fin_injective f inj x = f x := idpath.

(** * 4. Maps that move no index down

    An injective map of [Fin n] that sends no index to a smaller one is
    the identity: the last place can only go to itself, so the rest
    restricts to such a map one size down. *)

Theorem fin_injective_ge_id {n : nat} (f : Fin n -> Fin n) (inj : IsFinInjective f)
  (ge : forall i, fin_to_nat i <= fin_to_nat (f i)) : forall i, f i = i.
Proof.
  induction n as [| n IH]; [intros [] |].
  assert (fl : f (inr tt) = inr tt).
  { recall (f (inr tt)) as z eqn:p. destruct z as [k | []]; [| exact p].
    pose proof (ge (inr tt)) as g. rewrite p in g.
    elim (lt_irrefl _ (leq_trans (is_bounded_fin_to_nat k) g)). }
  assert (gl : forall a, is_inl (f (inl a))).
  { intro a. recall (f (inl a)) as z eqn:p. destruct z as [k | []].
    - rewrite p. exact tt.
    - elim (inl_ne_inr a tt (inj _ _ (p @ fl^))). }
  pose (h := unfunctor_sum_l f gl).
  assert (hinj : IsFinInjective h).
  { intros x y p. apply (path_sum_inl Unit).
    apply inj. exact ((unfunctor_sum_l_beta f gl x)^ @ ap inl p @ unfunctor_sum_l_beta f gl y). }
  assert (hge : forall a, fin_to_nat a <= fin_to_nat (h a)).
  { intro a. exact (transport (fun z : Fin (S n) => fin_to_nat (inl a : Fin (S n)) <= fin_to_nat z)
                      (unfunctor_sum_l_beta f gl a)^ (ge (inl a))). }
  intros [a | []].
  - exact ((unfunctor_sum_l_beta f gl a)^ @ ap inl (IH h hinj hge a)).
  - exact fl.
Qed.
