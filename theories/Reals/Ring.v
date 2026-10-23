(** Registration of R as a ring and field for Rocq's ring/field tactics.

    Key finding: Stdlib's Ring_theory, Field_theory, Ring, and Field modules
    CAN be imported under -noinit. The ring and field tactics work with our
    axiomatic R via a Prop-valued equality wrapper (Req).

    The bridge works as follows:
    - Req : R -> R -> Prop   (Prop-valued, needed by Stdlib's ring/field)
    - paths : R -> R -> Type (HoTT's identity type, used in all proofs)
    - paths_Req : paths -> Req (always valid: Type -> Prop)
    - Req_paths : Req -> paths (a definition: paths in R are
      decidable by trichotomy, so Req is True or False by cases)

    Proof workflow:
    - For Req goals: use ring/field directly
    - For paths goals: use ring_paths/field_paths (apply Req_paths first)

    Layer: Reals.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Derived; HoTT
        Basics, Types; Stdlib Setoid, Morphisms, Ring_theory,
        Field_theory, Ring, Field, InitialRing.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived.

From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Ring_theory Field_theory Ring Field InitialRing.
Local Open Scope hierarchy_scope.

(** *** Prop-valued equality for R *)

(** Paths in [R] are decidable, by trichotomy. *)
Definition R_decidable_paths (x y : R) : Decidable (x = y).
Proof.
  destruct (Rlt_trichotomy x y) as [[l | e] | g].
  - right. intro e. exact (Rlt_irrefl x (transport (fun w => x < w) e^ l)).
  - left. exact e.
  - right. intro e. exact (Rlt_irrefl y (transport (fun w => y < w) e g)).
Defined. (* data: its value is computed with *)

(** [Req x y] is [True] or [False] by cases, so it is a proposition in
    Stdlib's sense that eliminates into paths without an axiom. Until
    2026-10-17 the bridge back was an axiom on an inductive [Req],
    which -indices-matter keeps from eliminating into [Type]. *)
Definition Req (x y : R) : Prop :=
  match R_decidable_paths x y with
  | inl _ => Logic.True
  | inr _ => Logic.False
  end.

Lemma Req_refl (x : R) : Req x x.
Proof.
  unfold Req. destruct (R_decidable_paths x x) as [_ | n].
  - exact Logic.I.
  - exact (Empty_rec (n idpath)).
Qed.

Lemma paths_Req (x y : R) : x = y -> Req x y.
Proof. intros []. apply Req_refl. Qed.

Definition Req_paths (x y : R) : Req x y -> x = y.
Proof.
  unfold Req. destruct (R_decidable_paths x y) as [p | n].
  - exact (fun _ => p).
  - exact (fun f => match f with end).
Qed.

Lemma Req_sym : forall x y, Req x y -> Req y x.
Proof.
  intros x y H. apply paths_Req. symmetry. exact (Req_paths _ _ H).
Qed.

Lemma Req_trans : forall x y z, Req x y -> Req y z -> Req x z.
Proof.
  intros x y z H1 H2. apply paths_Req.
  exact (Req_paths _ _ H1 @ Req_paths _ _ H2).
Qed.

#[export] Instance Req_Equivalence : Equivalence Req :=
  Build_Equivalence _ Req_refl Req_sym Req_trans.

(** *** Setoid morphisms for operations *)

#[export] Instance Rplus_Proper : Proper (Req ==> Req ==> Req) plus.
Proof.
  intros ?? Hx ?? Hy. apply paths_Req.
  exact (ap (fun w => w + _) (Req_paths _ _ Hx) @
         ap (fun w => _ + w) (Req_paths _ _ Hy)).
Qed.

#[export] Instance Rmult_Proper : Proper (Req ==> Req ==> Req) mult.
Proof.
  intros ?? Hx ?? Hy. apply paths_Req.
  exact (ap (fun w => w * _) (Req_paths _ _ Hx) @
         ap (fun w => _ * w) (Req_paths _ _ Hy)).
Qed.

#[export] Instance Ropp_Proper : Proper (Req ==> Req) neg.
Proof.
  intros ?? H. apply paths_Req. exact (ap neg (Req_paths _ _ H)).
Qed.

#[export] Instance Rinv_Proper : Proper (Req ==> Req) inv.
Proof.
  intros ?? H. apply paths_Req. exact (ap inv (Req_paths _ _ H)).
Qed.

(** *** Derived lemmas *)

Lemma Rmult_plus_distr_r : forall x y z : R, (x + y) * z = x * z + y * z.
Proof.
  intros. exact (Rmult_comm _ z @ Rmult_plus_distr_l z x y @
                 ap (fun w => w + _) (Rmult_comm z x) @
                 ap (fun w => _ + w) (Rmult_comm z y)).
Qed.

Lemma Rinv_l_left : forall x : R, x <> 0 -> (/ x) * x = 1.
Proof. intros x H. exact (Rmult_comm (/ x) x @ Rinv_l x H). Qed.

(** *** Bridge HoTT Empty <-> Stdlib False *)

Definition Empty_False : Empty -> Logic.False :=
  fun e => match e with end.
Definition False_Empty : Logic.False -> Empty :=
  fun f => match f with end.

(** *** Ring registration *)

Lemma R_ring_theory :
  ring_theory 0 1 plus mult (fun x y => plus x (neg y)) neg Req.
Proof.
  constructor.
  - intro x. apply paths_Req. exact (Rplus_0_l x).
  - intros x y. apply paths_Req. exact (Rplus_comm x y).
  - intros x y z. apply paths_Req. exact (Rplus_assoc x y z).
  - intro x. apply paths_Req. exact (Rmult_1_l x).
  - intros x y. apply paths_Req. exact (Rmult_comm x y).
  - intros x y z. apply paths_Req. exact (Rmult_assoc x y z).
  - intros x y z. apply paths_Req. exact (Rmult_plus_distr_r x y z).
  - intros x y. apply Req_refl.
  - intro x. apply paths_Req. exact (Rplus_opp_r x).
Qed.

Add Ring R_ring : R_ring_theory.

(** *** Field registration *)

Lemma Req_1_neq_0 : Logic.not (Req 1 0).
Proof. intro H. exact (Empty_False (R1_neq_R0 (Req_paths _ _ H))). Qed.

Lemma R_field_theory :
  field_theory 0 1 plus mult (fun x y => plus x (neg y)) neg
               (fun x y => mult x (inv y)) inv Req.
Proof.
  constructor.
  - exact R_ring_theory.
  - exact Req_1_neq_0.
  - intros x y. apply Req_refl.
  - intros x H. apply paths_Req. apply Rinv_l_left.
    intro Hp. exact (False_Empty (H (paths_Req _ _ Hp))).
Qed.

Add Field R_field : R_field_theory.

(** *** Convenience tactics *)

(** Solve a paths (=) goal using the ring tactic. *)
Ltac ring_paths := apply Req_paths; ring.

(** Solve a paths (=) goal using the field tactic.
    Non-zero side conditions remain as Req goals. *)
Ltac field_paths := apply Req_paths; field.

(** *** Order-to-Req utilities *)

(** Strict inequality implies Req-disequality (for field side conditions). *)
Lemma Rlt_Req_neq : forall x y : R, x < y -> Logic.not (Req y x).
Proof.
  intros x y Hlt Heq.
  pose proof (Req_paths _ _ Heq) as Hp.
  exact (Empty_False (Rlt_irrefl x (transport (Rlt x) Hp Hlt))).
Qed.
