(** Finite powers of an object. In a precategory with a terminal
    object [t] and binary products, an object [I] has powers [I^n], with
    [I^0 = t] and [I^(n+1) = I^n × I], and projections [I^n -> I]
    indexed by [Fin n]. A morphism into [I^n] is an [n]-tuple of
    morphisms into [I]: the tuple of its projections determines it, and
    every tuple is one. Any other object with [n] projections to [I] and
    that property is isomorphic to [I^n], by the tuple of its
    projections.

    Original, the [n]-fold case of the binary products of
    [Categories/BinProduct], by induction on [n].

    Contents:
    1. Powers and tuples
    2. Other powers
    3. Sets

    Layer: Categories.
    Dependencies: Categories Category, Iso, Terminal, BinProduct,
    Exponential, CartesianMonoidal; Hierarchy FinSets; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Iso Terminal BinProduct Exponential
  CartesianMonoidal.

(** * 1. Powers and tuples *)

Section Powers.

  Context {C : PreCategory} (P : BinProducts C) (t : C) (ht : IsTerminal t) (I : C).

  Fixpoint ipow (n : nat) : C
    := match n with O => t | S n => bp_ob (P (ipow n) I) end.

  Fixpoint ipr (n : nat) : Fin n -> hom (ipow n) I
    := match n with
       | O => fun e => Empty_rec e
       | S n => fun j => match j with
                         | inl i => cat_comp (bp_pr1 (P (ipow n) I)) (ipr n i)
                         | inr _ => bp_pr2 (P (ipow n) I)
                         end
       end.

  Fixpoint ituple {a : C} (n : nat) : (Fin n -> hom a I) -> hom a (ipow n)
    := match n with
       | O => fun _ => to_terminal t ht a
       | S n => fun f => bp_pair (P (ipow n) I) (ituple n (f o inl)) (f (inr tt))
       end.

  Lemma ituple_pr {a : C} (n : nat) (f : Fin n -> hom a I) (j : Fin n)
    : cat_comp (ituple n f) (ipr n j) = f j.
  Proof.
    induction n as [|n IH].
    - destruct j.
    - destruct j as [i|[]]; cbn.
      + rewrite assoc, bp_pair_pr1. apply IH.
      + apply bp_pair_pr2.
  Qed.

  Lemma ituple_unique {a : C} (n : nat) (h h' : hom a (ipow n))
    : (forall j, cat_comp h (ipr n j) = cat_comp h' (ipr n j)) -> h = h'.
  Proof.
    induction n as [|n IH]; intro e.
    - exact (@path_contr _ (ht a) h h').
    - apply bp_unique.
      + apply IH. intro i. rewrite <- !assoc. exact (e (inl i)).
      + exact (e (inr tt)).
  Qed.

  Lemma ituple_ipr (n : nat) : ituple n (ipr n) = cat_id (ipow n).
  Proof. apply ituple_unique. intro j. rewrite ituple_pr, id_left. reflexivity. Qed.

  Lemma ituple_comp {a b : C} (h : hom a b) (n : nat) (f : Fin n -> hom b I)
    : cat_comp h (ituple n f) = ituple n (fun j => cat_comp h (f j)).
  Proof. apply ituple_unique. intro j. rewrite <- assoc, !ituple_pr. reflexivity. Qed.

  (** * 2. Other powers *)

  (** [p] makes [x] an [n]-th power of [I]: an [n]-tuple of morphisms
      into [I] is one morphism into [x]. *)
  Definition IsPower {x : C} (n : nat) (p : Fin n -> hom x I) : Type
    := forall (a : C) (f : Fin n -> hom a I),
       Contr {h : hom a x & forall j, cat_comp h (p j) = f j}.

  Lemma ispower_ipow `{Funext} (n : nat) : IsPower n (ipr n).
  Proof.
    intros a f. snrefine (Build_Contr _ (ituple n f; ituple_pr n f) _).
    intros [h e]. apply path_sigma_hprop. cbn.
    apply ituple_unique. intro j. rewrite ituple_pr. exact (e j)^.
  Qed.

  (** Any other power of [I] is isomorphic to [I^n], by the tuple of
      its projections. *)
  Lemma isiso_ituple_power {x : C} (n : nat) (p : Fin n -> hom x I) (hp : IsPower n p)
    : IsIso (ituple n p).
  Proof.
    pose (k := @center _ (hp (ipow n) (ipr n))).
    snrefine (Build_IsIso _ _ _ _ k.1 _ _).
    - refine (ap pr1 (@path_contr _ (hp x p) (cat_comp (ituple n p) k.1; _) (cat_id x; _))).
      + intro j. rewrite <- assoc, k.2. apply ituple_pr.
      + intro j. apply id_left.
    - apply ituple_unique. intro j. rewrite <- assoc, ituple_pr, id_left. exact (k.2 j).
  Qed.

End Powers.

(** * 3. Sets *)

Section Sets.

  Context `{Funext}.

  Definition binproducts_hset : BinProducts hset_precategory := binproduct_hset.

  Example binproducts_hset_ob (A B : HSet) : bp_ob (binproducts_hset A B) = prod_hset A B
    := idpath.

  Example ipow_hset_two
    : ipow binproducts_hset unit_hset (Build_HSet Bool) 2
      = prod_hset (prod_hset unit_hset (Build_HSet Bool)) (Build_HSet Bool)
    := idpath.

  Example ipr_hset (b0 b1 : Bool)
    : ipr binproducts_hset unit_hset (Build_HSet Bool) 2 (inl (inr tt) : Fin 2) ((tt, b0), b1) = b0
    := idpath.

  (** The tuple [(snd, fst ∘ snd)] swaps the two coordinates of [Bool²]. *)
  Example ituple_hset_swap (b0 b1 : Bool)
    : ituple binproducts_hset unit_hset isterminal_unit (Build_HSet Bool)
        (a := ipow binproducts_hset unit_hset (Build_HSet Bool) 2) 2
        (fun j => match j with inl _ => snd | inr _ => fun x => snd (fst x) end) ((tt, b0), b1)
      = ((tt, b1), b0).
  Proof.
    pose (B := Build_HSet Bool).
    cbn. apply path_prod; [apply path_prod|]; cbn.
    - apply path_unit.
    - refine (ap snd (ap10 (bp_pair_pr1 (binproducts_hset (prod_hset unit_hset B) B) _ _)
                        (tt, b0, b1)) @ _).
      exact (ap10 (bp_pair_pr2 (binproducts_hset unit_hset B) _ _) _).
    - exact (ap10 (bp_pair_pr2 (binproducts_hset (prod_hset unit_hset B) B) _ _) _).
  Qed.

  Example ispower_hset (n : nat)
    : IsPower (C := hset_precategory) (Build_HSet Bool) n
        (ipr binproducts_hset unit_hset (Build_HSet Bool) n)
      = forall (a : HSet) (f : Fin n -> a -> Bool),
        Contr {h : a -> ipow binproducts_hset unit_hset (Build_HSet Bool) n
               & forall j, (fun x => ipr binproducts_hset unit_hset (Build_HSet Bool) n j (h x)) = f j}
    := idpath.

End Sets.
