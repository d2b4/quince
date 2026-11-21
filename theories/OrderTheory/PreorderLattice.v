(** The quotient of a preorder with finite meets and joins is a bounded
    lattice. A lattice preorder, [IsLatticePreorder R mt jn tp bt], is
    a mere preorder [R] in the sense of [IsPreOrder] with operations
    [∧], [∨], [⊤] and [⊥] given by their universal properties: [x ∧ y]
    is a greatest lower bound, [x ∨ y] a least upper bound, [⊤]
    greatest and [⊥] least. The order and the operations are explicit
    arguments, since one carrier may carry several. The quotient by the
    equivalence [x ≤ y ≤ x] carries the operations, and every lattice
    law holds there, since each holds up to that equivalence. The
    lattice order on the quotient is the preorder's: [x ≤ y] gives
    [[x] ≤ [y]], and the converse holds under Univalence, by
    effectiveness of the quotient.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 66 (p. 23), whose
    Heyting algebras are such preorders with an implication added
    (OrderTheory/PreorderHeyting), there left unquotiented and here
    quotiented onto Quince's lattice classes.  Definition 66 has no
    top among its operations; here [⊤] is given.  Its complete
    algebras, with arbitrary meets and joins, are not treated.

    Contents:
    1. Lattice preorders, a property class over explicit operations
    2. The quotient and its operations
    3. The lattice laws
    4. The order of the quotient

    Layer: OrderTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder BoundedLattice.
Local Open Scope hierarchy_scope.

(** * 1. Lattice preorders *)

(** The order and the operations are explicit arguments, as for a
    structure a carrier can carry twice: a type of formulas carries one
    derivability order for each logic and context. *)
Class IsLatticePreorder {X : Type} (R : X -> X -> Type) (mt jn : X -> X -> X) (tp bt : X) := {
  lp_preorder :: @IsPreOrder X R ;
  lp_meet_l : forall x y, R (mt x y) x ;
  lp_meet_r : forall x y, R (mt x y) y ;
  lp_meet_intro : forall {x y z}, R z x -> R z y -> R z (mt x y) ;
  lp_join_l : forall x y, R x (jn x y) ;
  lp_join_r : forall x y, R y (jn x y) ;
  lp_join_elim : forall {x y z}, R x z -> R y z -> R (jn x y) z ;
  lp_top_intro : forall x, R x tp ;
  lp_bot_elim : forall x, R bt x }.

Global Instance ishprop_islatticepreorder `{Funext} {X : Type} (R : X -> X -> Type)
  (mt jn : X -> X -> X) (tp bt : X)
  : IsHProp (IsLatticePreorder R mt jn tp bt).
Proof.
  apply hprop_allpath. intros [p a b c d e f g h] [p' a' b' c' d' e' f' g' h'].
  destruct (path_ishprop p p').
  destruct (path_ishprop a a'), (path_ishprop b b'), (path_ishprop c c'),
    (path_ishprop d d'), (path_ishprop e e'), (path_ishprop f f'),
    (path_ishprop g g'), (path_ishprop h h').
  reflexivity.
Qed.

(** The booleans under [a ≤ b] as [implb a b = true]. *)
Definition islatticepreorder_bool
  : IsLatticePreorder (fun a b => implb a b = true) andb orb true false.
Proof.
  snapply Build_IsLatticePreorder.
  1: snapply Build_IsPreOrder; [exact _ | intros []; reflexivity | intros [] [] []; cbn; trivial].
  all: intros; repeat match goal with b : Bool |- _ => destruct b end; cbn in *; trivial.
  all: contradiction (false_ne_true _).
Qed.

#[local] Existing Instance islatticepreorder_bool.

Section Preorder.

  Context {X : Type} {R : X -> X -> Type} {mt jn : X -> X -> X} {tp bt : X}
    `{!IsLatticePreorder R mt jn tp bt}.

  Definition lp_refl (x : X) : R x x := reflexivity x.

  Definition lp_trans {x y z : X} : R x y -> R y z -> R x z := transitivity.

  Lemma lp_meet_mono {x x' y y' : X} (h : R x x') (k : R y y')
    : R (mt x y) (mt x' y').
  Proof.
    exact (lp_meet_intro (lp_trans (lp_meet_l x y) h) (lp_trans (lp_meet_r x y) k)).
  Qed.

  Lemma lp_join_mono {x x' y y' : X} (h : R x x') (k : R y y')
    : R (jn x y) (jn x' y').
  Proof.
    exact (lp_join_elim (lp_trans h (lp_join_l x' y')) (lp_trans k (lp_join_r x' y'))).
  Qed.

End Preorder.

(** * 2. The quotient and its operations *)

Definition lp_equiv {X : Type} (R : X -> X -> Type) (x y : X) : Type := R x y * R y x.

(** The operations index the quotient's type, so that its lattice
    instances are found from it. *)
Definition lp_quot {X : Type} (R : X -> X -> Type) (mt jn : X -> X -> X) (tp bt : X) : Type
  := Quotient (lp_equiv R).

Definition lp_qclass {X : Type} {R : X -> X -> Type} {mt jn : X -> X -> X} {tp bt : X} (x : X)
  : lp_quot R mt jn tp bt
  := class_of (lp_equiv R) x.

Section Quotient.

  Context {X : Type} {R : X -> X -> Type} {mt jn : X -> X -> X} {tp bt : X}
    `{!IsLatticePreorder R mt jn tp bt}.

  Local Notation Q := (lp_quot R mt jn tp bt).
  Local Notation cls := (@lp_qclass X R mt jn tp bt).

  Definition lp_qclass_path {x y : X} (h : R x y) (k : R y x) : cls x = cls y
    := qglue (h, k).

  (** An operation monotone in both arguments descends to the quotient. *)
  Definition lp_op2 (f : X -> X -> X)
    (hf : forall x x' y y', R x x' -> R y y' -> R (f x y) (f x' y'))
    : Q -> Q -> Q.
  Proof.
    srefine (Quotient_rec2 (lp_equiv R) Q (fun x y => cls (f x y)) _ _).
    - intros x x' y [h k]. exact (lp_qclass_path (hf _ _ _ _ h (lp_refl y))
                                                (hf _ _ _ _ k (lp_refl y))).
    - intros x y y' [h k]. exact (lp_qclass_path (hf _ _ _ _ (lp_refl x) h)
                                                (hf _ _ _ _ (lp_refl x) k)).
  Defined. (* computes: the operations reduce on classes *)

  Global Instance meet_lp_quot : Meet Q := lp_op2 mt (fun _ _ _ _ => lp_meet_mono).
  Global Instance join_lp_quot : Join Q := lp_op2 jn (fun _ _ _ _ => lp_join_mono).
  Global Instance top_lp_quot : Top Q := cls tp.
  Global Instance bot_lp_quot : Bot Q := cls bt.

  Example lp_qclass_meet (x y : X) : cls x ⊓ cls y = cls (mt x y) := idpath.

End Quotient.

Example lp_qclass_meet_bool
  : @lp_qclass Bool (fun a b => implb a b = true) andb orb true false true ⊓ lp_qclass false
    = lp_qclass false
  := idpath.

(** Goals over elements of the quotient reduce to classes when they are
    mere propositions. *)
Ltac lp_quot_ind x := revert x; srapply Quotient_ind_hprop; intro x.

(** * 3. The lattice laws *)

Section Laws.

  Context {X : Type} {R : X -> X -> Type} {mt jn : X -> X -> X} {tp bt : X}
    `{!IsLatticePreorder R mt jn tp bt}.

  Local Notation Q := (lp_quot R mt jn tp bt).
  Local Notation cls := (@lp_qclass X R mt jn tp bt).

  Local Ltac lp_trans_r h := refine (lp_trans _ h).

  Global Instance ismeetsemilattice_lp_quot : IsMeetSemiLattice Q.
  Proof.
    snapply Build_IsMeetSemiLattice.
    - exact _.
    - intros x y z. lp_quot_ind x. lp_quot_ind y. lp_quot_ind z.
      apply lp_qclass_path.
      + refine (lp_meet_intro (lp_meet_intro (lp_meet_l _ _) _) _).
        * lp_trans_r (lp_meet_l y z). apply lp_meet_r.
        * lp_trans_r (lp_meet_r y z). apply lp_meet_r.
      + refine (lp_meet_intro _ (lp_meet_intro _ (lp_meet_r _ _))).
        * lp_trans_r (lp_meet_l x y). apply lp_meet_l.
        * lp_trans_r (lp_meet_r x y). apply lp_meet_l.
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_meet_intro (lp_meet_r _ _) (lp_meet_l _ _))
                           (lp_meet_intro (lp_meet_r _ _) (lp_meet_l _ _))).
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_meet_l x x) (lp_meet_intro (lp_refl x) (lp_refl x))).
  Defined. (* data: an instance whose laws later proofs project *)

  Global Instance isjoinsemilattice_lp_quot : IsJoinSemiLattice Q.
  Proof.
    snapply Build_IsJoinSemiLattice.
    - exact _.
    - intros x y z. lp_quot_ind x. lp_quot_ind y. lp_quot_ind z.
      apply lp_qclass_path.
      + refine (lp_join_elim (lp_trans (lp_join_l x y) (lp_join_l _ _)) _).
        refine (lp_join_elim _ (lp_join_r _ _)).
        exact (lp_trans (lp_join_r x y) (lp_join_l _ _)).
      + refine (lp_join_elim (lp_join_elim (lp_join_l _ _) _) _).
        * exact (lp_trans (lp_join_l y z) (lp_join_r _ _)).
        * exact (lp_trans (lp_join_r y z) (lp_join_r _ _)).
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_join_elim (lp_join_r _ _) (lp_join_l _ _))
                           (lp_join_elim (lp_join_r _ _) (lp_join_l _ _))).
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_join_elim (lp_refl x) (lp_refl x)) (lp_join_l x x)).
  Defined. (* data: an instance whose laws later proofs project *)

  Global Instance islattice_lp_quot : IsLattice Q.
  Proof.
    snapply Build_IsLattice.
    1, 2: exact _.
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_meet_l _ _) (lp_meet_intro (lp_refl x) (lp_join_l x y))).
    - intros x y. lp_quot_ind x. lp_quot_ind y.
      exact (lp_qclass_path (lp_join_elim (lp_refl x) (lp_meet_l x y)) (lp_join_l _ _)).
  Defined. (* data: an instance whose laws later proofs project *)

  Global Instance isboundedlattice_lp_quot : IsBoundedLattice Q.
  Proof.
    snapply Build_IsBoundedLattice.
    - exact _.
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_join_elim (lp_bot_elim x) (lp_refl x)) (lp_join_r _ _)).
    - intro x. lp_quot_ind x.
      exact (lp_qclass_path (lp_meet_r _ _) (lp_meet_intro (lp_top_intro x) (lp_refl x))).
  Defined. (* data: an instance whose laws later proofs project *)

  (** * 4. The order of the quotient *)

  Lemma lp_qclass_le {x y : X} (h : R x y) : cls x ≤ cls y.
  Proof.
    exact (lp_qclass_path (lp_meet_l x y) (lp_meet_intro (lp_refl x) h)).
  Qed.

  Lemma lp_le_of_qclass_le `{Univalence} {x y : X} (h : cls x ≤ cls y) : R x y.
  Proof.
    refine (lp_trans _ (lp_meet_r x y)).
    refine (snd (related_quotient_paths (lp_equiv R) _ _ h)).
    - intros a b c [f g] [f' g']. exact (lp_trans f f', lp_trans g' g).
    - intros a b [f g]. exact (g, f).
    - intro a. exact (lp_refl a, lp_refl a).
  Qed.

End Laws.
