(** The quotient of a preorder with finite meets and joins is a bounded
    lattice. A lattice preorder is a type with a mere preorder [≤] and
    operations [∧], [∨], [⊤] and [⊥] given by their universal
    properties: [x ∧ y] is a greatest lower bound, [x ∨ y] a least upper
    bound, [⊤] greatest and [⊥] least. Its quotient by the equivalence
    [x ≤ y ≤ x] carries the operations, and every lattice law holds
    there, since each holds up to that equivalence. The lattice order on
    the quotient is the preorder's: [x ≤ y] gives [[x] ≤ [y]], and the
    converse holds under Univalence, by effectiveness of the quotient.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 66 (p. 23), whose
    algebras are such preorders, there left unquotiented and here
    quotiented onto Quince's lattice classes.

    Contents:
    1. Lattice preorders
    2. The quotient and its operations
    3. The lattice laws
    4. The order of the quotient

    Layer: OrderTheory.
    Dependencies: Hierarchy Operations, Notations, Lattice,
    LatticeOrder, BoundedLattice; HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder BoundedLattice.
Local Open Scope hierarchy_scope.

(** * 1. Lattice preorders *)

Record LatticePreorder (X : Type) := {
  lp_le : X -> X -> Type ;
  lp_le_hprop : forall x y, IsHProp (lp_le x y) ;
  lp_refl : forall x, lp_le x x ;
  lp_trans : forall x y z, lp_le x y -> lp_le y z -> lp_le x z ;
  lp_meet : X -> X -> X ;
  lp_join : X -> X -> X ;
  lp_top : X ;
  lp_bot : X ;
  lp_meet_l : forall x y, lp_le (lp_meet x y) x ;
  lp_meet_r : forall x y, lp_le (lp_meet x y) y ;
  lp_meet_intro : forall x y z, lp_le z x -> lp_le z y -> lp_le z (lp_meet x y) ;
  lp_join_l : forall x y, lp_le x (lp_join x y) ;
  lp_join_r : forall x y, lp_le y (lp_join x y) ;
  lp_join_elim : forall x y z, lp_le x z -> lp_le y z -> lp_le (lp_join x y) z ;
  lp_top_intro : forall x, lp_le x lp_top ;
  lp_bot_elim : forall x, lp_le lp_bot x }.

Arguments lp_le {X} l x y.
Arguments lp_le_hprop {X} l x y.
Arguments lp_refl {X} l x.
Arguments lp_trans {X} l {x y z} _ _.
Arguments lp_meet {X} l x y.
Arguments lp_join {X} l x y.
Arguments lp_top {X} l.
Arguments lp_bot {X} l.
Arguments lp_meet_l {X} l x y.
Arguments lp_meet_r {X} l x y.
Arguments lp_meet_intro {X} l {x y z} _ _.
Arguments lp_join_l {X} l x y.
Arguments lp_join_r {X} l x y.
Arguments lp_join_elim {X} l {x y z} _ _.
Arguments lp_top_intro {X} l x.
Arguments lp_bot_elim {X} l x.

Global Existing Instance lp_le_hprop.

(** The booleans under [a ≤ b] as [b] when [a] is true. *)
Local Definition bool_le (a b : Bool) : Bool := if a then b else true.

Definition bool_lattice_preorder : LatticePreorder Bool.
Proof.
  snapply (Build_LatticePreorder Bool (fun a b => bool_le a b = true) _ _ _ andb orb true false).
  all: intros; repeat match goal with b : Bool |- _ => destruct b end; cbn in *; trivial.
  all: try contradiction (false_ne_true _); exact _.
Defined. (* data: the preorder and its operations *)

Example bool_lattice_preorder_meet : lp_meet bool_lattice_preorder true false = false := idpath.

(** * 2. The quotient and its operations *)

Section Quotient.

  Context {X : Type} (P : LatticePreorder X).

  Definition lp_equiv (x y : X) : Type := lp_le P x y * lp_le P y x.

  Definition lp_quot : Type := Quotient lp_equiv.

  Definition lp_qclass (x : X) : lp_quot := class_of lp_equiv x.

  Definition lp_qclass_path {x y : X} (h : lp_le P x y) (k : lp_le P y x)
    : lp_qclass x = lp_qclass y
    := qglue (h, k).

  Lemma lp_meet_mono {x x' y y' : X} (h : lp_le P x x') (k : lp_le P y y')
    : lp_le P (lp_meet P x y) (lp_meet P x' y').
  Proof.
    exact (lp_meet_intro P (lp_trans P (lp_meet_l P x y) h) (lp_trans P (lp_meet_r P x y) k)).
  Qed.

  Lemma lp_join_mono {x x' y y' : X} (h : lp_le P x x') (k : lp_le P y y')
    : lp_le P (lp_join P x y) (lp_join P x' y').
  Proof.
    exact (lp_join_elim P (lp_trans P h (lp_join_l P x' y')) (lp_trans P k (lp_join_r P x' y'))).
  Qed.

  (** An operation monotone in both arguments descends to the quotient. *)
  Definition lp_op2 (f : X -> X -> X)
    (hf : forall x x' y y', lp_le P x x' -> lp_le P y y' -> lp_le P (f x y) (f x' y'))
    : lp_quot -> lp_quot -> lp_quot.
  Proof.
    srefine (Quotient_rec2 lp_equiv lp_quot (fun x y => lp_qclass (f x y)) _ _).
    - intros x x' y [h k]. exact (lp_qclass_path (hf _ _ _ _ h (lp_refl P y))
                                                (hf _ _ _ _ k (lp_refl P y))).
    - intros x y y' [h k]. exact (lp_qclass_path (hf _ _ _ _ (lp_refl P x) h)
                                                (hf _ _ _ _ (lp_refl P x) k)).
  Defined. (* computes: the operations reduce on classes *)

  Global Instance meet_lp_quot : Meet lp_quot
    := lp_op2 (lp_meet P) (fun _ _ _ _ => lp_meet_mono).
  Global Instance join_lp_quot : Join lp_quot
    := lp_op2 (lp_join P) (fun _ _ _ _ => lp_join_mono).
  Global Instance top_lp_quot : Top lp_quot := lp_qclass (lp_top P).
  Global Instance bot_lp_quot : Bot lp_quot := lp_qclass (lp_bot P).

  Example lp_qclass_meet (x y : X) : lp_qclass x ⊓ lp_qclass y = lp_qclass (lp_meet P x y)
    := idpath.

End Quotient.

Arguments lp_qclass {X P} x.
Arguments lp_qclass_path {X P x y} h k.

(** Goals over elements of the quotient reduce to classes when they are
    mere propositions. *)
Ltac lp_quot_ind x := revert x; srapply Quotient_ind_hprop; intro x.

(** * 3. The lattice laws *)

Section Laws.

  Context {X : Type} (P : LatticePreorder X).

  Local Notation le := (lp_le P).

  Local Ltac lp_trans_r h := refine (lp_trans P _ h).

  Global Instance ismeetsemilattice_lp_quot : IsMeetSemiLattice (lp_quot P).
  Proof.
    snapply Build_IsMeetSemiLattice.
    - exact _.
    - intros x y z. lp_quot_ind x. lp_quot_ind y. lp_quot_ind z.
      apply lp_qclass_path.
      + refine (lp_meet_intro P (lp_meet_intro P (lp_meet_l P _ _) _) _).
        * lp_trans_r (lp_meet_l P y z). apply lp_meet_r.
        * lp_trans_r (lp_meet_r P y z). apply lp_meet_r.
      + refine (lp_meet_intro P _ (lp_meet_intro P _ (lp_meet_r P _ _))).
        * lp_trans_r (lp_meet_l P x y). apply lp_meet_l.
        * lp_trans_r (lp_meet_r P x y). apply lp_meet_l.
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_meet_intro P (lp_meet_r P _ _) (lp_meet_l P _ _))
                           (lp_meet_intro P (lp_meet_r P _ _) (lp_meet_l P _ _))).
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_meet_l P x x) (lp_meet_intro P (lp_refl P x) (lp_refl P x))).
  Defined. (* data: an instance whose laws later proofs project *)

  Global Instance isjoinsemilattice_lp_quot : IsJoinSemiLattice (lp_quot P).
  Proof.
    snapply Build_IsJoinSemiLattice.
    - exact _.
    - intros x y z. lp_quot_ind x. lp_quot_ind y. lp_quot_ind z.
      apply lp_qclass_path.
      + refine (lp_join_elim P (lp_trans P (lp_join_l P x y) (lp_join_l P _ _)) _).
        refine (lp_join_elim P _ (lp_join_r P _ _)).
        exact (lp_trans P (lp_join_r P x y) (lp_join_l P _ _)).
      + refine (lp_join_elim P (lp_join_elim P (lp_join_l P _ _) _) _).
        * exact (lp_trans P (lp_join_l P y z) (lp_join_r P _ _)).
        * exact (lp_trans P (lp_join_r P y z) (lp_join_r P _ _)).
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_join_elim P (lp_join_r P _ _) (lp_join_l P _ _))
                           (lp_join_elim P (lp_join_r P _ _) (lp_join_l P _ _))).
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_join_elim P (lp_refl P x) (lp_refl P x)) (lp_join_l P x x)).
  Defined. (* data: an instance whose laws later proofs project *)

  Global Instance islattice_lp_quot : IsLattice (lp_quot P).
  Proof.
    snapply Build_IsLattice.
    1, 2: exact _.
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_meet_l P _ _) (lp_meet_intro P (lp_refl P x) (lp_join_l P x y))).
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_join_elim P (lp_refl P x) (lp_meet_l P x y)) (lp_join_l P _ _)).
  Defined. (* data: an instance whose laws later proofs project *)

  Global Instance isboundedlattice_lp_quot : IsBoundedLattice (lp_quot P).
  Proof.
    snapply Build_IsBoundedLattice.
    - exact _.
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_join_elim P (lp_bot_elim P x) (lp_refl P x)) (lp_join_r P _ _)).
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_meet_r P _ _) (lp_meet_intro P (lp_top_intro P x) (lp_refl P x))).
  Defined. (* data: an instance whose laws later proofs project *)

  (** * 4. The order of the quotient *)

  Lemma lp_qclass_le {x y : X} (h : le x y) : lp_qclass (P := P) x ≤ lp_qclass y.
  Proof.
    exact (lp_qclass_path (lp_meet_l P x y) (lp_meet_intro P (lp_refl P x) h)).
  Qed.

  Lemma lp_le_of_qclass_le `{Univalence} {x y : X} (h : lp_qclass (P := P) x ≤ lp_qclass y)
    : le x y.
  Proof.
    refine (lp_trans P _ (lp_meet_r P x y)).
    refine (snd (related_quotient_paths (lp_equiv P) _ _ h)).
    - intros a b c [f g] [f' g']. exact (lp_trans P f f', lp_trans P g' g).
    - intros a b [f g]. exact (g, f).
    - intro a. exact (lp_refl P a, lp_refl P a).
  Qed.

End Laws.
