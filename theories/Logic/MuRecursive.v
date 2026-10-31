(** µ-recursive algorithms: their syntax, their relational semantics,
    and a step-indexed evaluator. An algorithm [f : mualg k] takes [k]
    arguments, a family [Fin k -> nat]. A new argument goes last, by
    [fin_snoc], where the source writes it first: primitive recursion
    [mu_rec] recurses on the last argument, and minimisation [mu_min]
    searches over a new last argument.

    [mu_rel f v x] says that [f] returns [x] on [v]. It is data, since a
    composition or a minimisation records the intermediate values.
    [mu_eval c f v] runs [f] with fuel [c]; every constructor spends one
    unit, and minimisation searches the first [c] candidates.
    [MuRecursiveEval] proves the two agree.

    Original, following Larchey-Wendling and Forster, "Hilbert's Tenth
    Problem in Coq (Extended Version)", LMCS 18(1), 2022, arXiv
    2003.04604v5: the type of µ-recursive algorithms, p. 35:24, and
    their relational semantics, Figure 2, p. 35:24. The evaluator is
    written fresh; the source's cost-aware big-step semantics (Figure 3,
    p. 35:25) is not used.

    Contents:
    1. Algorithms
    2. Relational semantics
    3. The step-indexed evaluator

    Layer: Logic.
    Dependencies: Hierarchy FinSets, FinSnoc; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc.

Local Open Scope nat_scope.

(** * 1. Algorithms *)

(** [mu_comp f g] feeds the results of the [k] algorithms [g] to [f];
    [mu_rec f g] is primitive recursion on the last argument; [mu_min f]
    the least value of a new last argument at which [f] returns 0. *)
Inductive mualg : nat -> Type :=
| mu_cst (n : nat) : mualg 0
| mu_zero : mualg 1
| mu_succ : mualg 1
| mu_prj {k : nat} (p : Fin k) : mualg k
| mu_comp {k i : nat} (f : mualg k) (g : Fin k -> mualg i) : mualg i
| mu_rec {k : nat} (f : mualg k) (g : mualg (S (S k))) : mualg (S k)
| mu_min {k : nat} (f : mualg (S k)) : mualg k.

(** The last and the second-to-last argument. *)
Definition mu_last {k : nat} : Fin (S k) := inr tt.
Definition mu_last2 {k : nat} : Fin (S (S k)) := inl (inr tt).

(** Addition, recursing on its last argument: [a + 0 = a] and
    [a + (n+1) = S (a + n)]. *)
Definition mu_add : mualg 2
  := mu_rec (mu_prj mu_last) (mu_comp mu_succ (fun _ => mu_prj mu_last2)).

(** * 2. Relational semantics *)

(** Primitive recursion, given the semantics [F] of the base case and
    [G] of the step. *)
Fixpoint mu_rec_rel {k : nat} (F : (Fin k -> nat) -> nat -> Type)
  (G : (Fin (S (S k)) -> nat) -> nat -> Type) (v : Fin k -> nat) (n x : nat)
  : Type
  := match n with
     | 0 => F v x
     | S n => {y : nat & (mu_rec_rel F G v n y * G (fin_snoc (fin_snoc v y) n) x)%type}
     end.

(** Figure 2. In the minimisation case the source takes a vector of
    the nonzero values below [x]; here each [y < x] carries its own. *)
Fixpoint mu_rel {k : nat} (f : mualg k) : (Fin k -> nat) -> nat -> Type
  := match f in mualg k return (Fin k -> nat) -> nat -> Type with
     | mu_cst n => fun _ x => n = x
     | mu_zero => fun _ x => 0 = x
     | mu_succ => fun v x => S (v mu_last) = x
     | @mu_prj _ p => fun v x => v p = x
     | @mu_comp k i f g => fun v x =>
         {w : Fin k -> nat & (mu_rel f w x * forall p, mu_rel (g p) v (w p))%type}
     | @mu_rec _ f g => fun v x =>
         mu_rec_rel (mu_rel f) (mu_rel g) (fun j => v (inl j)) (v mu_last) x
     | @mu_min _ f => fun v x =>
         (mu_rel f (fin_snoc v x) 0
          * forall y, y < x -> {z : nat & mu_rel f (fin_snoc v y) (S z)})%type
     end.

Example mu_rel_add (v : Fin 2 -> nat) (h : v mu_last2 = 2) (h' : v mu_last = 1)
  : mu_rel mu_add v 3.
Proof.
  cbn. rewrite h'. exists 2. split.
  - exact h.
  - exists (fun _ => 2). split; [reflexivity | intros _; reflexivity].
Qed.

(** * 3. The step-indexed evaluator *)

(** All of [k] results, or none. *)
Fixpoint mu_seq {k : nat} : (Fin k -> option nat) -> option (Fin k -> nat)
  := match k return (Fin k -> option nat) -> option (Fin k -> nat) with
     | 0 => fun _ => Some (fun j => Empty_rec j)
     | S k => fun u =>
         match mu_seq (fun j => u (inl j)), u mu_last with
         | Some w, Some a => Some (fin_snoc w a)
         | _, _ => None
         end
     end.

Fixpoint mu_rec_eval {k : nat} (F : (Fin k -> nat) -> option nat)
  (G : (Fin (S (S k)) -> nat) -> option nat) (v : Fin k -> nat) (n : nat)
  : option nat
  := match n with
     | 0 => F v
     | S n =>
         match mu_rec_eval F G v n with
         | Some y => G (fin_snoc (fin_snoc v y) n)
         | None => None
         end
     end.

(** The least [y'] in [y, y + b) at which [h] returns 0, provided [h]
    returns a nonzero value at every earlier candidate. *)
Fixpoint mu_search (h : nat -> option nat) (y b : nat) : option nat
  := match b with
     | 0 => None
     | S b =>
         match h y with
         | Some 0 => Some y
         | Some (S _) => mu_search h (S y) b
         | None => None
         end
     end.

Fixpoint mu_eval (c : nat) {k : nat} (f : mualg k) : (Fin k -> nat) -> option nat
  := match c with
     | 0 => fun _ => None
     | S c =>
         match f in mualg k return (Fin k -> nat) -> option nat with
         | mu_cst n => fun _ => Some n
         | mu_zero => fun _ => Some 0
         | mu_succ => fun v => Some (S (v mu_last))
         | @mu_prj _ p => fun v => Some (v p)
         | @mu_comp _ _ f g => fun v =>
             match mu_seq (fun p => mu_eval c (g p) v) with
             | Some w => mu_eval c f w
             | None => None
             end
         | @mu_rec _ f g => fun v =>
             mu_rec_eval (mu_eval c f) (mu_eval c g) (fun j => v (inl j)) (v mu_last)
         | @mu_min _ f => fun v => mu_search (fun y => mu_eval c f (fin_snoc v y)) 0 c
         end
     end.

Example mu_eval_add : mu_eval 4 mu_add (fin_snoc (fun _ => 2) 3) = Some 5 := idpath.

(** [mu_is_zero] is 1 at 0 and 0 elsewhere, so its least zero is 1. *)
Definition mu_is_zero : mualg 1
  := mu_rec (mu_cst 1) (mu_comp (mu_cst 0) (fun j => Empty_rec j)).

Example mu_eval_min_is_zero
  : mu_eval 4 (mu_min mu_is_zero) (fun j => Empty_rec j) = Some 1
  := idpath.
