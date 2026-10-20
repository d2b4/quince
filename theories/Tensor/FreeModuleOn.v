(** The free module on a type. Over a ring [R], the free module on a
    type [S] is the set quotient of the formal sums on [S] by the steps
    of [Tensor/FormalSum]: terms commute, terms on one generator add
    their coefficients, and zero terms vanish. Concatenation, the empty
    sum and scaling by [r] descend to the quotient; the negative of a
    sum is its scaling by [-1]. Concatenation is commutative because a
    single term moves past any sum by swaps, and a sum cancels against
    its negative because each term merges with its negated copy into a
    zero term. So the quotient is a left module, a set whether or not
    [S] is, and each generator [s] gives the class of [1 s].

    Original; Mathlib [LinearAlgebra.Finsupp] read for the statement
    shapes.

    Contents:
    1. The quotient and its operations
    2. Moving terms
    3. The module laws
    4. Examples

    Layer: Tensor.
    Dependencies: FormalSum; Algebra Module; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Colimits.Quotient,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module.
From Quince.Tensor Require Import FormalSum.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

(** * 1. The quotient and its operations *)

Section FreeModuleOn.

  Context {R : Type} `{IsRing R} (S : Type).

  Local Notation fs := (formal_sum R S).

  Definition fm_carrier : Type := Quotient (fs_step (R := R) (S := S)).

  Definition fm_class (w : fs) : fm_carrier := class_of _ w.

  Lemma fm_step_eq {w w' : fs} (r : fs_step w w') : fm_class w = fm_class w'.
  Proof. exact (qglue r). Qed.

  Global Instance plus_fm : Plus fm_carrier
    := Quotient_rec2 _ fm_carrier (fun w w' => fm_class (w ++ w'))
         (fun w w' z r => fm_step_eq (fs_step_app_r z r)) (fun z w w' r => fm_step_eq (fs_step_app_l z r)).

  Global Instance zero_fm : Zero fm_carrier := fm_class nil.

  Lemma fm_scale_step (a : R) {w w' : fs} (r : fs_step w w') : fm_class (fs_scale a w) = fm_class (fs_scale a w').
  Proof.
    destruct r as [u x y v | u b c s v | u s v]; rewrite !fs_scale_app; cbn.
    - destruct x as [b s], y as [c t]. exact (fm_step_eq (fs_swap _ _ _ _)).
    - refine (fm_step_eq (fs_merge _ _ _ _ _) @ _). rewrite ring_distr_l. reflexivity.
    - rewrite ring_mult_0_r. exact (fm_step_eq (fs_drop _ _ _)).
  Qed.

  Global Instance scalar_fm : Scalar R fm_carrier
    := fun a => Quotient_rec _ fm_carrier (fun w => fm_class (fs_scale a w)) (fun w w' r => fm_scale_step a r).

  Global Instance neg_fm : Neg fm_carrier := scalar (- (1 : R)).

  (** The generator [s], the class of [1 s]. *)
  Definition fm_gen (s : S) : fm_carrier := fm_class [(1, s)].

  Example fm_plus_class (w w' : fs) : fm_class w + fm_class w' = fm_class (w ++ w') := idpath.

  Example fm_scalar_class (a : R) (w : fs) : scalar a (fm_class w) = fm_class (fs_scale a w) := idpath.

  (** * 2. Moving terms *)

  Lemma fm_class_app_l (z : fs) {w w' : fs} (p : fm_class w = fm_class w') : fm_class (z ++ w) = fm_class (z ++ w').
  Proof. exact (ap (plus (fm_class z)) p). Qed.

  (** A term moves past any sum. *)
  Lemma fm_move (x : R * S) (v : fs) : fm_class (x :: v) = fm_class (v ++ [x]).
  Proof.
    induction v as [| y v IH]; [reflexivity |].
    exact (fm_step_eq (fs_swap nil x y v) @ fm_class_app_l [y] IH).
  Qed.

  Lemma fm_class_comm (u v : fs) : fm_class (u ++ v) = fm_class (v ++ u).
  Proof.
    induction u as [| x u IH] in v |- *; cbn.
    - exact (ap fm_class (app_nil v)^).
    - refine (fm_class_app_l [x] (IH v) @ fm_move x (v ++ u) @ _).
      refine (ap fm_class (app_assoc v u [x])^ @ fm_class_app_l v _).
      exact (fm_move x u)^.
  Qed.

  (** A term inside a sum moves to its front. *)
  Lemma fm_move_front (u : fs) (x : R * S) (w : fs) : fm_class (u ++ x :: w) = fm_class (x :: u ++ w).
  Proof.
    change (x :: w) with ([x] ++ w). rewrite (app_assoc u [x] w).
    exact (ap (fun c => c + fm_class w) (fm_class_comm u [x])).
  Qed.

  (** * 3. The module laws *)

  Global Instance isabgroup_fm : IsAbGroup (A := fm_carrier) plus zero neg.
  Proof.
    assert (inv_r : forall w : fs, fm_class (w ++ fs_scale (- (1 : R)) w) = fm_class nil).
    { induction w as [| [a s] w IH]; [reflexivity |]. cbn.
      refine (fm_class_app_l [(a, s)] (fm_move_front w _ _) @ fm_step_eq (fs_merge nil _ _ _ _) @ _).
      assert (e : a + - (1 : R) * a = 0).
      { rewrite ring_neg_mult_l, (monoid_unit_l (op := mult) a). exact (group_inv_r a). }
      cbn. rewrite e. exact (fm_step_eq (fs_drop nil _ _) @ IH). }
    repeat split.
    - exact _.
    - intros x y z. revert x; srapply Quotient_ind_hprop; intro u. revert y; srapply Quotient_ind_hprop; intro v.
      revert z; srapply Quotient_ind_hprop; intro w. exact (ap fm_class (app_assoc u v w)).
    - intros x; revert x; srapply Quotient_ind_hprop; intro u. reflexivity.
    - intros x; revert x; srapply Quotient_ind_hprop; intro u. exact (ap fm_class (app_nil u)).
    - intros x; revert x; srapply Quotient_ind_hprop; intro u. exact (fm_class_comm _ _ @ inv_r u).
    - intros x; revert x; srapply Quotient_ind_hprop; intro u. exact (inv_r u).
    - intros x y. revert x; srapply Quotient_ind_hprop; intro u. revert y; srapply Quotient_ind_hprop; intro v.
      exact (fm_class_comm u v).
  Qed.

  (** [Defined]: [Tensor/TensorAlgebra] reduces through it, as through
      [FreeAlgebra]'s [isring_fa]. *)
  Global Instance isleftmodule_fm : IsLeftModule R fm_carrier.
  Proof.
    split; [exact _ | | | |].
    - intros a b x. revert x; srapply Quotient_ind_hprop; intro w. change (fm_class (fs_scale (a + b) w)
        = fm_class (fs_scale a w ++ fs_scale b w)).
      induction w as [| [c s] w IH]; [reflexivity |]. cbn.
      refine (_ @ (fm_class_app_l [(a * c, s)] (fm_move_front (fs_scale a w) _ _))^).
      refine (fm_class_app_l [((a + b) * c, s)] IH @ _).
      refine (_ @ (fm_step_eq (fs_merge nil _ _ _ _))^). cbn. rewrite ring_distr_r. reflexivity.
    - intros a x y. revert x; srapply Quotient_ind_hprop; intro u. revert y; srapply Quotient_ind_hprop; intro v.
      exact (ap fm_class (fs_scale_app a u v)).
    - intros a b x. revert x; srapply Quotient_ind_hprop; intro w.
      change (fm_class (fs_scale (a * b) w) = fm_class (fs_scale a (fs_scale b w))). apply ap.
      induction w as [| [c s] w IH]; [reflexivity |]. cbn. rewrite IH, (sg_assoc (op := mult)). reflexivity.
    - intros x; revert x; srapply Quotient_ind_hprop; intro w.
      change (fm_class (fs_scale 1 w) = fm_class w). apply ap.
      induction w as [| [c s] w IH]; [reflexivity |]. cbn. rewrite IH, (monoid_unit_l (op := mult)). reflexivity.
  Defined.
End FreeModuleOn.


(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsRing R} {S : Type}.

  (** [a s + b s] is [(a + b) s] in the free module. *)
  Example fm_merge_gen (a b : R) (s : S)
    : scalar a (fm_gen (R := R) S s) + scalar b (fm_gen (R := R) S s) = scalar (a + b) (fm_gen (R := R) S s)
    := (scalar_plus_l a b (fm_gen (R := R) S s))^.

  Example fm_gen_class (s : S) : fm_gen (R := R) S s = fm_class S [(1, s)] := idpath.
End Examples.
