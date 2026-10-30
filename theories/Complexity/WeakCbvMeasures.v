(** Time and space in the weak call-by-value λ-calculus L: sequences
    of steps and their composition, time as the number of steps to an
    abstraction, size with unary indices, and space as the largest
    size along the way. The step being a function, time and space are
    unique.

    Original, following Forster, Kunze and Roth, "The weak call-by-value
    λ-calculus is reasonable for both time and space", arXiv 1902.07515v1
    (2019): Definition 1 (p. 2), time and space of a reduction to an
    abstraction, written [s ⇓ᵏ t] after Definition 4 (p. 6); section
    2.1 (p. 6), the size [‖n‖ = 1 + n], [‖λs‖ = 1 + ‖s‖],
    [‖st‖ = 1 + ‖s‖ + ‖t‖]. The proofs are original.

    Contents:
    1. Sequences of steps
    2. Time
    3. Size and space

    Layer: Complexity.
    Dependencies: Complexity WeakCbv; TypeTheory Binding, Substitution,
    NormalForm; Combinatorics GraphPaths; Hierarchy FinSets; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.TypeTheory Require Import Binding Substitution NormalForm.
From Quince.Complexity Require Import WeakCbv.

Local Open Scope nat_scope.

(** * 1. Sequences of steps *)

(** [s ≻ᵏ s'] lifts to the function of an application. *)
Fixpoint lsteps_appl (k : nat) {s s' : Ter 0} (t : Ter 0)
  : gpaths_of_length lstep s s' k -> gpaths_of_length lstep (lam_app s t) (lam_app s' t) k
  := match k with
     | O => fun p => ap (fun x => lam_app x t) p
     | S k => fun p => (lam_app p.1 t; (lstep_appl _ _ t (fst p.2), lsteps_appl k t (snd p.2)))
     end.

(** [t ≻ᵏ t'] lifts to the argument of an applied abstraction. *)
Fixpoint lsteps_appr (k : nat) (s : Ter 1) {t t' : Ter 0}
  : gpaths_of_length lstep t t' k
    -> gpaths_of_length lstep (lam_app (lam_abs s) t) (lam_app (lam_abs s) t') k
  := match k with
     | O => fun p => ap (lam_app (lam_abs s)) p
     | S k => fun p => (lam_app (lam_abs s) p.1;
                       (lstep_appr s _ _ (fst p.2), lsteps_appr k s (snd p.2)))
     end.

(** One step is a sequence of length one. *)
Definition lsteps_one {s t : Ter 0} (h : lstep s t) : gpaths_of_length lstep s t 1
  := (t; (h, idpath)).

(** Evaluating an application: the function in [k] steps, the argument
    in [l], then the redex. *)
Definition lsteps_app_beta {k l : nat} {s t : Ter 0} {u v : Ter 1}
  (p : gpaths_of_length lstep s (lam_abs u) k) (q : gpaths_of_length lstep t (lam_abs v) l)
  : gpaths_of_length lstep (lam_app s t) (inst u (lam_abs v)) (k + (l + 1))
  := gpaths_of_length_concat (lsteps_appl k t p)
       (gpaths_of_length_concat (lsteps_appr l u q) (lsteps_one (lstep_beta u v))).

(** * 2. Time *)

(** [s] reaches the abstraction [t] in [k] steps: Forster, Kunze and
    Roth's [s ⇓ᵏ t], whose [k] is the time of [s] (Definition 1). *)
Definition time_bs (s t : Ter 0) (k : nat) : Type
  := gpaths_of_length lstep s t k * IsAbs t.

Example time_bs_id_id : time_bs (lam_app lam_id lam_id) lam_id 1
  := (lsteps_one lstep_id_id, isabs_id).

(** A sequence of steps ending in a normal form is the only one of its
    length or longer: every step is forced. *)
Lemma lsteps_normal_unique (k : nat) : forall (k' : nat) (s t t' : Ter 0),
  gpaths_of_length lstep s t k -> IsNormalForm lstep t ->
  gpaths_of_length lstep s t' k' -> IsNormalForm lstep t' -> (t = t') * (k = k').
Proof.
  induction k as [|k IH]; intros [|k'] s t t' p nf q nf'.
  - exact (p^ @ q, idpath).
  - destruct q as [u [e _]]. destruct (nf u (transport (fun x => lstep x u) p e)).
  - destruct p as [u [e _]]. destruct (nf' u (transport (fun x => lstep x u) q e)).
  - destruct p as [u [e p]], q as [u' [e' q]].
    destruct (lstep_functional e e').
    destruct (IH k' u t t' p nf q nf') as [r m].
    exact (r, ap S m).
Qed.

Theorem time_bs_unique {s t t' : Ter 0} {k k' : nat}
  : time_bs s t k -> time_bs s t' k' -> (t = t') * (k = k').
Proof.
  intros [p a] [q a']. exact (lsteps_normal_unique k k' s t t' p (isabs_normal a) q (isabs_normal a')).
Qed.

(** * 3. Size and space *)

(** Size with unary indices: [‖n‖ = 1 + n], [‖λs‖ = 1 + ‖s‖],
    [‖st‖ = 1 + ‖s‖ + ‖t‖]. *)
Fixpoint ltsize (t : LamTree) : nat
  := match t with
     | lt_var n => S n
     | lt_app s t => S (ltsize s + ltsize t)
     | lt_abs s => S (ltsize s)
     end.

Definition tsize {n : nat} (t : Ter n) : nat := ltsize (lam_tree t).

(** [‖λλ.1 0‖ = 1 + 1 + (1 + 2 + 1)]. *)
Example tsize_lam_apply : tsize lam_apply = 6 := idpath.

(** The largest size along a sequence of steps, its first and last
    terms included. *)
Fixpoint path_space (k : nat) : forall {s t : Ter 0}, gpaths_of_length lstep s t k -> nat
  := match k with
     | O => fun s _ _ => tsize s
     | S k => fun s _ p => nat_max (tsize s) (path_space k (snd p.2))
     end.

(** Two sequences of the same length from the same term pass through
    the same terms, so their space agrees. *)
Lemma path_space_unique (k : nat) : forall {s t t' : Ter 0}
  (p : gpaths_of_length lstep s t k) (q : gpaths_of_length lstep s t' k),
  path_space k p = path_space k q.
Proof.
  induction k as [|k IH]; intros s t t' p q.
  - reflexivity.
  - destruct p as [u [e p]], q as [u' [e' q]].
    destruct (lstep_functional e e').
    exact (ap (nat_max (tsize s)) (IH _ _ _ p q)).
Qed.

(** [s] reaches the abstraction [t] using space [m]: the largest size
    along its reduction (Definition 1). *)
Definition space_bs (s : Ter 0) (m : nat) (t : Ter 0) : Type
  := {k : nat & {p : gpaths_of_length lstep s t k & (IsAbs t * (path_space k p = m))%type}}.

(** [‖(λ0)(λ0)‖ = 5] and [‖λ0‖ = 2]. *)
Example space_bs_id_id : space_bs (lam_app lam_id lam_id) 5 lam_id
  := (1; (lsteps_one lstep_id_id; (isabs_id, idpath))).

Theorem space_bs_unique {s t t' : Ter 0} {m m' : nat}
  : space_bs s m t -> space_bs s m' t' -> m = m'.
Proof.
  intros [k [p [a r]]] [k' [q [a' r']]].
  destruct (snd (time_bs_unique (p, a) (q, a'))).
  exact (r^ @ path_space_unique k p q @ r').
Qed.
