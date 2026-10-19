(** Fourier-Motzkin elimination over [Q]: one step on the k-th
    variable keeps the constraints in which it has coefficient zero
    and adds, for each pair of a constraint with positive and one with
    negative coefficient, the positive combination that cancels it;
    the steps run over every variable, and [fm_refute] reports a
    constraint left constant and false. Each step reduces the
    coefficients it produces (RationalsReduce.v), which leaves the
    constraints unchanged as elements of [Q] but keeps their unary
    numerators and denominators from multiplying at every step. Every constraint produced is a
    positive combination of the hypotheses, so a refutation is sound:
    the hypotheses hold together under no environment in any ordered
    field.

    Original. The procedure is Fourier-Motzkin elimination; the
    certificate idea is Rocq Stdlib micromega/Fourier and
    RingMicromega's [checker] (rocq-stdlib 9.1.0). Only soundness is
    proved; the procedure is computed in Gallina over [Q].

    Contents:
    1. Lists: Boolean filter, pairwise maps, Boolean existence
    2. The elimination step and its soundness
    3. Elimination of every variable; [fm_refute] and its soundness
    4. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsOrder,
    RationalsOrderedField, RationalsReduce, LinearForm, LinearConstraint, Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField,
    HoTT Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Orders Ring.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsOrder RationalsOrderedField
  RationalsReduce.
From Quince.Numbers Require Import LinearForm LinearConstraint.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Lists *)

Fixpoint list_filterb {A : Type} (f : A -> Bool) (l : list A) : list A :=
  match l with
  | nil => nil
  | x :: l' => if f x then x :: list_filterb f l' else list_filterb f l'
  end.

(** All pairs [f x y] for [x] in [xs] and [y] in [ys]. *)
Fixpoint pairs_map {A B C : Type} (f : A -> B -> C) (xs : list A) (ys : list B) : list C :=
  match xs with
  | nil => nil
  | x :: xs' => list_map (f x) ys ++ pairs_map f xs' ys
  end.

Fixpoint list_existsb {A : Type} (f : A -> Bool) (l : list A) : Bool :=
  match l with
  | nil => false
  | x :: l' => orb (f x) (list_existsb f l')
  end.

Section ListLemmas.

  Lemma for_all_filterb {A : Type} (P : A -> Type) (f : A -> Bool) (l : list A) (h : for_all P l)
    : for_all (fun x => ((f x = true) * P x)%type) (list_filterb f l).
  Proof.
    induction l as [| x l IH]; cbn in *.
    - exact tt.
    - destruct h as [px pl].
      refine (match f x as b return f x = b -> for_all _ (if b then _ else _) with
              | true => fun e => _ | false => fun _ => _ end idpath).
      + exact ((e, px), IH pl).
      + exact (IH pl).
  Qed.

  Lemma for_all_weaken {A : Type} (P Q : A -> Type) (k : forall x, P x -> Q x) (l : list A)
    (h : for_all P l) : for_all Q l.
  Proof.
    induction l as [| x l IH]; cbn in *.
    - exact tt.
    - exact (k x (fst h), IH (snd h)).
  Qed.

  Lemma for_all_app {A : Type} (P : A -> Type) (l l' : list A) (h : for_all P l) (h' : for_all P l')
    : for_all P (l ++ l').
  Proof.
    induction l as [| x l IH]; cbn in *.
    - exact h'.
    - exact (fst h, IH (snd h)).
  Qed.

  Lemma for_all_pairs_map {A B C : Type} (P : A -> Type) (Q : B -> Type) (R : C -> Type)
    (f : A -> B -> C) (k : forall x y, P x -> Q y -> R (f x y))
    (xs : list A) (ys : list B) (hx : for_all P xs) (hy : for_all Q ys)
    : for_all R (pairs_map f xs ys).
  Proof.
    induction xs as [| x xs IH].
    - exact tt.
    - exact (for_all_app R _ _
               (for_all_list_map Q R (f x) (fun y => k x y (fst hx)) ys hy)
               (IH (snd hx))).
  Qed.

  Lemma list_existsb_for_all {A : Type} (P : A -> Type) (f : A -> Bool)
    (k : forall x, f x = true -> P x -> Empty) (l : list A)
    (e : list_existsb f l = true) (h : for_all P l) : Empty.
  Proof.
    induction l as [| x l IH]; cbn in *.
    - exact (false_ne_true e).
    - revert e. refine (match f x as b return f x = b -> orb b _ = true -> Empty with
                        | true => fun ex _ => k x ex (fst h)
                        | false => fun _ e => IH e (snd h) end idpath).
  Qed.

End ListLemmas.

(** * 2. The elimination step *)

Definition fm_pos (k : nat) (c : Constraint) : Bool := Q_ltb 0 (cst_coef k c).
Definition fm_neg (k : nat) (c : Constraint) : Bool := Q_ltb (cst_coef k c) 0.
Definition fm_zero (k : nat) (c : Constraint) : Bool
  := andb (negb (fm_pos k c)) (negb (fm_neg k c)).

(** A constraint with every coefficient reduced (RationalsReduce.v); it
    is the same constraint, and keeps the numbers of the elimination
    small. *)
Definition cst_reduce (c : Constraint) : Constraint
  := Build_Constraint
       (Build_LinForm (Q_reduce (lf_const (cst_form c))) (list_map Q_reduce (lf_coefs (cst_form c))))
       (cst_strict c).

Lemma list_map_Q_reduce (cs : list Q) : list_map Q_reduce cs = cs.
Proof.
  induction cs as [| q cs IH]; cbn.
  - reflexivity.
  - exact (ap011 cons (Q_reduce_id q) IH).
Qed.

Lemma cst_reduce_id (c : Constraint) : cst_reduce c = c.
Proof.
  destruct c as [[k cs] s]. unfold cst_reduce; cbn.
  rewrite Q_reduce_id, list_map_Q_reduce. reflexivity.
Qed.

(** For [p] with coefficient [a > 0] and [n] with [b < 0], the
    combination [(- b) p + a n] has coefficient zero. *)
Definition fm_step (k : nat) (cs : list Constraint) : list Constraint
  := list_map cst_reduce
       (list_filterb (fm_zero k) cs
        ++ pairs_map (fun p n => cst_combine (- cst_coef k n) (cst_coef k p) p n)
             (list_filterb (fm_pos k) cs) (list_filterb (fm_neg k) cs)).

Section Soundness.

  Context {F : Type} `{IsOrderedField F}.

  Lemma fm_step_sound (env : nat -> F) (k : nat) (cs : list Constraint)
    (h : for_all (cst_holds env) cs) : for_all (cst_holds env) (fm_step k cs).
  Proof.
    refine (for_all_list_map _ _ cst_reduce
              (fun c hc => transport (cst_holds env) (cst_reduce_id c)^ hc) _ _).
    apply for_all_app.
    - exact (for_all_weaken _ _ (fun _ => snd) _ (for_all_filterb _ _ _ h)).
    - refine (for_all_pairs_map _ _ _ _ _ _ _
                (for_all_filterb _ (fm_pos k) _ h) (for_all_filterb _ (fm_neg k) _ h)).
      intros p n [ep hp] [en hn].
      exact (cst_holds_combine env _ _ p n (neg_pos_of_neg _ en) ep hp hn).
  Qed.

  (** * 3. Elimination of every variable *)

  Fixpoint fm_elim (n : nat) (cs : list Constraint) : list Constraint :=
    match n with
    | O => cs
    | S n => fm_elim n (fm_step n cs)
    end.

  Lemma fm_elim_sound (env : nat -> F) (n : nat) (cs : list Constraint)
    (h : for_all (cst_holds env) cs) : for_all (cst_holds env) (fm_elim n cs).
  Proof.
    revert cs h. induction n as [| n IH]; intros cs h; cbn.
    - exact h.
    - exact (IH _ (fm_step_sound env n cs h)).
  Qed.

End Soundness.

Fixpoint cst_nvars (cs : list Constraint) : nat :=
  match cs with
  | nil => O
  | c :: cs' => nat_max (length (lf_coefs (cst_form c))) (cst_nvars cs')
  end.

Definition fm_refute (cs : list Constraint) : Bool
  := list_existsb cst_contra (fm_elim (cst_nvars cs) cs).

Theorem fm_refute_sound {F : Type} `{IsOrderedField F} (env : nat -> F)
  (cs : list Constraint) (e : fm_refute cs = true) (h : for_all (cst_holds env) cs)
  : Empty.
Proof.
  exact (list_existsb_for_all _ _ (cst_contra_sound env) _ e
           (fm_elim_sound env _ cs h)).
Qed.

(** * 4. Examples *)

(** [0 < x0] and [0 ≤ - x0] refute. *)
Example fm_refute_opposite
  : fm_refute [Build_Constraint (lf_var 0) true,
               Build_Constraint (lf_scale (neg 1) (lf_var 0)) false] = true := idpath.

(** [x1 < x0], [x2 < x1] and [x0 ≤ x2] refute. *)
Example fm_refute_cycle
  : fm_refute [Build_Constraint (lf_add (lf_var 0) (lf_scale (neg 1) (lf_var 1))) true,
               Build_Constraint (lf_add (lf_var 1) (lf_scale (neg 1) (lf_var 2))) true,
               Build_Constraint (lf_add (lf_var 2) (lf_scale (neg 1) (lf_var 0))) false]
    = true := idpath.

(** [0 < x0] and [0 < 1 - x0] have a solution, and do not refute. *)
Example fm_refute_satisfiable
  : fm_refute [Build_Constraint (lf_var 0) true,
               Build_Constraint (lf_add (lf_constant 1) (lf_scale (neg 1) (lf_var 0))) true]
    = false := idpath.
