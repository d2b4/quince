(** The functor of finitely supported mass functions, their product,
    and the commutativity of bind. The image of a mass function under a
    map keeps each weight and maps its outcome; map preserves identities,
    composition and return, and commutes with bind. The product of two
    mass functions draws from the first, then from the second. Two binds
    over independent mass functions commute: the outcome lists of
    [p >>= fun a => q >>= f a] and [q >>= fun b => p >>= fun a => f a b]
    are permutations of each other, so the product with its coordinates
    swapped is a permutation of the product in the other order. Equality
    of outcome lists fails here, since the order of the outcomes
    differs.

    Re-proved from FormalML CertRL/pmf_monad ([dist_bind_outcomes_alt],
    [dist_bind_outcomes_alt_comm], [Pmf_bind_comm], [Pmf_map],
    [Pmf_map_id], [Pmf_map_ret], [Pmf_map_bind], [Pmf_map_comp],
    [Pmf_prod]; the module names no author; IBM's FormalML project).
    Changes: the double sums as [flat_map] over Quince's inductive
    [Permutation], swapped by an induction on the outer list rather than
    through [concat_map_swap_perm]; the outcome list of a map computed;
    the product's swap a permutation of the reversed product.

    Contents:
    1. Flat maps and their permutations
    2. Bind commutes up to permutation
    3. The functor
    4. The product

    Layer: MDP.
    Dependencies: Pmf; Combinatorics Permutation; Reals Axioms, Ring;
    Hierarchy Operations, Notations; HoTT Basics, Types, Spaces.List.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Permutation.
From Quince.Reals Require Import Axioms Ring.
From Quince.MDP Require Import Pmf.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Flat maps and their permutations *)

Fixpoint flat_map {X Z : Type} (h : X -> list Z) (l : list X) : list Z
  := match l with
     | nil => nil
     | x :: l' => h x ++ flat_map h l'
     end.

Example flat_map_nat : flat_map (fun n => n :: n :: nil) (1 :: 2 :: nil) = 1 :: 1 :: 2 :: 2 :: nil
  := idpath.

Lemma flat_map_ext {X Z : Type} (h h' : X -> list Z) (e : forall x, h x = h' x) (l : list X)
  : flat_map h l = flat_map h' l.
Proof.
  induction l as [| x l IH]; [reflexivity |].
  cbn. rewrite e, IH. reflexivity.
Qed.

Lemma flat_map_nil {X Z : Type} (l : list X) : flat_map (fun _ => nil : list Z) l = nil.
Proof. induction l as [| x l IH]; [reflexivity | exact IH]. Qed.

Lemma list_map_flat_map {X Z W : Type} (g : Z -> W) (h : X -> list Z) (l : list X)
  : list_map g (flat_map h l) = flat_map (fun x => list_map g (h x)) l.
Proof.
  induction l as [| x l IH]; [reflexivity |].
  cbn. rewrite list_map_app, IH. reflexivity.
Qed.

Lemma bind_outcomes_flat_map {A B : Type} (f : A -> list (R * B)) (l : list (R * A))
  : bind_outcomes f l = flat_map (fun y => list_map (scale_outcome (fst y)) (f (snd y))) l.
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn. rewrite IH. reflexivity.
Qed.

Lemma perm_app_middle {Z : Type} (a b c d : list Z)
  : Permutation ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)).
Proof.
  rewrite <- !app_assoc. apply perm_app_head. rewrite !app_assoc.
  apply perm_app_tail. apply perm_app_comm.
Qed.

Lemma flat_map_app_perm {X Z : Type} (g h : X -> list Z) (l : list X)
  : Permutation (flat_map (fun x => g x ++ h x) l) (flat_map g l ++ flat_map h l).
Proof.
  induction l as [| x l IH]; [exact perm_nil |].
  exact (perm_trans (perm_app_head _ IH) (perm_app_middle _ _ _ _)).
Qed.

Theorem flat_map_comm {X Y Z : Type} (h : X -> Y -> list Z) (l1 : list X) (l2 : list Y)
  : Permutation (flat_map (fun x => flat_map (h x) l2) l1)
      (flat_map (fun y => flat_map (fun x => h x y) l1) l2).
Proof.
  induction l1 as [| x l1 IH].
  - rewrite flat_map_nil. exact perm_nil.
  - exact (perm_trans (perm_app_head _ IH) (perm_sym (flat_map_app_perm _ _ l2))).
Qed.

(** * 2. Bind commutes up to permutation *)

Lemma bind_outcomes_double {A B C : Type} (f : A -> B -> list (R * C))
  (lp : list (R * A)) (lq : list (R * B))
  : bind_outcomes (fun a => bind_outcomes (f a) lq) lp
    = flat_map (fun x => flat_map (fun y =>
        list_map (scale_outcome (fst x * fst y)) (f (snd x) (snd y))) lq) lp.
Proof.
  rewrite bind_outcomes_flat_map. apply flat_map_ext. intro x.
  rewrite bind_outcomes_flat_map, list_map_flat_map. apply flat_map_ext. intro y.
  exact (list_map_scale_scale _ _ _).
Qed.

Theorem pmf_bind_comm {A B C : Type} (p : Pmf A) (q : Pmf B) (f : A -> B -> Pmf C)
  : Permutation (pmf_outcomes (pmf_bind p (fun a => pmf_bind q (f a))))
      (pmf_outcomes (pmf_bind q (fun b => pmf_bind p (fun a => f a b)))).
Proof.
  cbn. rewrite !bind_outcomes_double.
  refine (transport (Permutation _) _ (flat_map_comm _ _ _)).
  apply flat_map_ext. intro y. apply flat_map_ext. intro x.
  rewrite (Rmult_comm (fst y)). reflexivity.
Qed.

(** * 3. The functor *)

Definition pmf_map {A B : Type} (f : A -> B) (p : Pmf A) : Pmf B
  := pmf_bind p (fun a => pmf_ret (f a)).

Example pmf_map_ret_outcomes (a : nat) : pmf_outcomes (pmf_map S (pmf_ret a)) = (1 * 1, S a) :: nil
  := idpath.

Lemma pmf_bind_ext {A B : Type} (p : Pmf A) (f g : A -> Pmf B) (e : forall a, f a = g a)
  : pmf_bind p f = pmf_bind p g.
Proof.
  apply path_pmf. cbn. rewrite !bind_outcomes_flat_map. apply flat_map_ext. intro y.
  rewrite (e (snd y)). reflexivity.
Qed.

Theorem pmf_map_outcomes {A B : Type} (f : A -> B) (p : Pmf A)
  : pmf_outcomes (pmf_map f p) = list_map (fun y => (fst y, f (snd y))) (pmf_outcomes p).
Proof.
  cbn. induction (pmf_outcomes p) as [| y l IH]; [reflexivity |].
  cbn. rewrite IH. exact (ap (fun z => z :: _) (path_prod' (Rmult_1_r _) idpath)).
Qed.

Theorem pmf_map_id {A : Type} (p : Pmf A) : pmf_map idmap p = p.
Proof. exact (pmf_bind_ret_r p). Qed.

Theorem pmf_map_ret {A B : Type} (f : A -> B) (a : A) : pmf_map f (pmf_ret a) = pmf_ret (f a).
Proof. exact (pmf_bind_ret_l a _). Qed.

Theorem pmf_map_bind {A B C : Type} (f : B -> C) (p : Pmf A) (g : A -> Pmf B)
  : pmf_map f (pmf_bind p g) = pmf_bind p (fun a => pmf_map f (g a)).
Proof. exact (pmf_bind_assoc _ _ _). Qed.

Theorem pmf_map_compose {A B C : Type} (f : A -> B) (g : B -> C) (p : Pmf A)
  : pmf_map g (pmf_map f p) = pmf_map (fun a => g (f a)) p.
Proof.
  refine (pmf_map_bind _ _ _ @ _). apply pmf_bind_ext. intro a. exact (pmf_map_ret _ _).
Qed.

(** * 4. The product *)

Definition pmf_prod {A B : Type} (p : Pmf A) (q : Pmf B) : Pmf (A * B)
  := pmf_bind p (fun a => pmf_bind q (fun b => pmf_ret (a, b))).

Example pmf_prod_ret_outcomes (a b : nat)
  : pmf_outcomes (pmf_prod (pmf_ret a) (pmf_ret b)) = (1 * (1 * 1), (a, b)) :: nil
  := idpath.

Theorem pmf_prod_swap {A B : Type} (p : Pmf A) (q : Pmf B)
  : Permutation (pmf_outcomes (pmf_map (fun ab => (snd ab, fst ab)) (pmf_prod p q)))
      (pmf_outcomes (pmf_prod q p)).
Proof.
  assert (e : pmf_map (fun ab => (snd ab, fst ab)) (pmf_prod p q)
              = pmf_bind p (fun a => pmf_bind q (fun b => pmf_ret (b, a)))).
  { refine (pmf_map_bind _ _ _ @ _). apply pmf_bind_ext. intro a.
    refine (pmf_map_bind _ _ _ @ _). apply pmf_bind_ext. intro b. exact (pmf_map_ret _ _). }
  rewrite e. exact (pmf_bind_comm p q (fun a b => pmf_ret (b, a))).
Qed.
