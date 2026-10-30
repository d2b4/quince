(** Scott encodings of booleans and bit strings in the weak
    call-by-value λ-calculus L: [true = λxy. x], [false = λxy. y],
    [nil = λab. a] and [b :: x = λab. b ⌜b⌝ ⌜x⌝]. Every encoding is an
    abstraction, the encodings are injective (their trees read back),
    and the size of an encoded string is between its length and nine
    times its length plus four, so a polynomial bound in one is one in
    the other. Under Funext, substitution commutes with application
    and leaves the encodings and weakened closed terms unchanged.

    Original, following Gäher and Kunze, "Mechanising complexity theory:
    the Cook-Levin theorem in Coq", ITP 2021, p. 5: first-order
    datatypes in the Scott encoding, and Definition 2's input size as
    the size of the encoding; and Forster, Kunze and Roth, "The weak
    call-by-value λ-calculus is reasonable for both time and space",
    arXiv 1902.07515v1 (2019), p. 3, [true = λxy. x]. The proofs are
    original.

    Contents:
    1. Scott encodings
    2. Substitution into encodings and closed terms

    Layer: Complexity.
    Dependencies: Complexity WeakCbv, WeakCbvMeasures; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Complexity Require Import WeakCbv WeakCbvMeasures.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Scott encodings *)

(** The booleans, [true = λxy. x] and [false = λxy. y], at every scope,
    so that a program may name them under its binders. *)
Definition enc_bool_at {n : nat} (b : Bool) : Ter n
  := lam_abs (lam_abs (tvar (if b then var1 else var0))).

Definition enc_bool (b : Bool) : Ter 0 := enc_bool_at b.

Example lam_tree_enc_true : lam_tree (enc_bool true) = lt_abs (lt_abs (lt_var 1)) := idpath.

(** Bit strings: [nil = λab. a] and [b :: x = λab. b ⌜b⌝ ⌜x⌝]. *)
Fixpoint enc_list_at {n : nat} (x : list Bool) : Ter n
  := match x with
     | nil => lam_abs (lam_abs (tvar var1))
     | b :: x => lam_abs (lam_abs (lam_app (lam_app (tvar var0) (enc_bool_at b)) (enc_list_at x)))
     end.

Definition enc_list (x : list Bool) : Ter 0 := enc_list_at x.

Example lam_tree_enc_false_nil
  : lam_tree (enc_list [false])
    = lt_abs (lt_abs (lt_app (lt_app (lt_var 0) (lt_abs (lt_abs (lt_var 0))))
                             (lt_abs (lt_abs (lt_var 1)))))
  := idpath.

Definition isabs_enc_bool (b : Bool) : IsAbs (enc_bool b) := (_; idpath).

Definition isabs_enc_list (x : list Bool) : IsAbs (enc_list x)
  := match x with nil => (_; idpath) | _ :: _ => (_; idpath) end.

(** The trees of the encodings, which do not depend on the scope. *)
Definition bool_tree (b : Bool) : LamTree := lt_abs (lt_abs (lt_var (if b then 1 else 0))).

Fixpoint list_tree (x : list Bool) : LamTree
  := match x with
     | nil => lt_abs (lt_abs (lt_var 1))
     | b :: x => lt_abs (lt_abs (lt_app (lt_app (lt_var 0) (bool_tree b)) (list_tree x)))
     end.

Example list_tree_true : list_tree [true] = lam_tree (enc_list [true]) := idpath.

Lemma lam_tree_enc_bool_at {n : nat} (b : Bool) : lam_tree (enc_bool_at (n := n) b) = bool_tree b.
Proof. destruct b; reflexivity. Qed.

Lemma lam_tree_enc_list_at (x : list Bool) : forall {n : nat},
  lam_tree (enc_list_at (n := n) x) = list_tree x.
Proof.
  induction x as [| b x IH]; intro n.
  - reflexivity.
  - exact (ap011 (fun u v => lt_abs (lt_abs (lt_app (lt_app (lt_var 0) u) v)))
             (lam_tree_enc_bool_at b) (IH _)).
Qed.

(** Reading a tree back: an encoding is decoded, anything else is read
    as [false] or [nil]. *)
Definition tree_bool (t : LamTree) : Bool
  := match t with lt_abs (lt_abs (lt_var 1)) => true | _ => false end.

Fixpoint tree_list (t : LamTree) : list Bool
  := match t with
     | lt_abs (lt_abs (lt_app (lt_app _ b) x)) => tree_bool b :: tree_list x
     | _ => nil
     end.

Example tree_list_false_true : tree_list (list_tree [false, true]) = [false, true] := idpath.

Lemma tree_bool_tree (b : Bool) : tree_bool (bool_tree b) = b.
Proof. destruct b; reflexivity. Qed.

Lemma tree_list_tree (x : list Bool) : tree_list (list_tree x) = x.
Proof.
  induction x as [| b x IH].
  - reflexivity.
  - exact (ap011 cons (tree_bool_tree b) IH).
Qed.

Theorem enc_bool_inj {b b' : Bool} (p : enc_bool b = enc_bool b') : b = b'.
Proof.
  exact ((tree_bool_tree b)^ @ (ap tree_bool ((lam_tree_enc_bool_at b)^ @ ap lam_tree p
           @ lam_tree_enc_bool_at b')) @ tree_bool_tree b').
Qed.

Theorem enc_list_inj {x y : list Bool} (p : enc_list x = enc_list y) : x = y.
Proof.
  exact ((tree_list_tree x)^ @ (ap tree_list ((lam_tree_enc_list_at x)^ @ ap lam_tree p
           @ lam_tree_enc_list_at y)) @ tree_list_tree y).
Qed.

(** Sizes: [‖⌜true⌝‖ = 4], [‖⌜false⌝‖ = 3], [‖⌜nil⌝‖ = 4] and
    [‖⌜b :: x⌝‖ = 5 + ‖⌜b⌝‖ + ‖⌜x⌝‖]. So the size of an encoded string
    and its length bound each other linearly, and a polynomial bound
    in one is a polynomial bound in the other. *)
Example tsize_enc_false_nil : tsize (enc_list [false]) = 12 := idpath.

Lemma ltsize_bool_tree (b : Bool) : ltsize (bool_tree b) <= 4.
Proof. destruct b; cbn; exact _. Qed.

Lemma length_le_ltsize (x : list Bool) : length x <= ltsize (list_tree x).
Proof.
  induction x as [| b y IH] using list_rect.
  - exact _.
  - change (S (length y) <= S (S (S (S (S (ltsize (bool_tree b) + ltsize (list_tree y))))))).
    apply leq_succ. exact (leq_trans IH _).
Qed.

Lemma ltsize_le_length (x : list Bool) : ltsize (list_tree x) <= 9 * length x + 4.
Proof.
  induction x as [| b y IH] using list_rect.
  - exact _.
  - change (S (S (S (S (S (ltsize (bool_tree b) + ltsize (list_tree y))))))
            <= 9 * S (length y) + 4).
    rewrite nat_mul_succ_r, (nat_add_comm (9 * length y) 9).
    do 5 apply leq_succ. exact (nat_add_monotone (ltsize_bool_tree b) IH).
Qed.

Theorem length_le_tsize_enc_list (x : list Bool) : length x <= tsize (enc_list x).
Proof. unfold tsize, enc_list. rewrite lam_tree_enc_list_at. exact (length_le_ltsize x). Qed.

Theorem tsize_enc_list_le (x : list Bool) : tsize (enc_list x) <= 9 * length x + 4.
Proof. unfold tsize, enc_list. rewrite lam_tree_enc_list_at. exact (ltsize_le_length x). Qed.

(** * 2. Substitution into encodings and closed terms *)

(** A closed term weakened into any scope. *)
Definition wk0 {n : nat} (t : Ter 0) : Ter n := rename t (fun x : Fin 0 => match x with end).

Example lam_tree_wk0_id : lam_tree (wk0 (n := 2) lam_id) = lt_abs (lt_var 0) := idpath.

Section Subst.

  Context `{Funext}.

  (** Substitution commutes with application. With abstraction it does
      so by computation. *)
  Lemma subst_lam_app {m n : nat} (s t : Ter m) (σ : Fin m -> Ter n)
    : subst (lam_app s t) σ = lam_app (subst s σ) (subst t σ).
  Proof.
    refine (ap (top (Sg := lam_sig) true) (path_forall _ _ _)).
    intros [[[] | []] | []]; reflexivity.
  Qed.

  Lemma subst_enc_bool_at {m n : nat} (b : Bool) (σ : Fin m -> Ter n)
    : subst (enc_bool_at b) σ = enc_bool_at b.
  Proof. destruct b; reflexivity. Qed.

  Lemma subst_enc_list_at (x : list Bool) : forall {m n : nat} (σ : Fin m -> Ter n),
    subst (enc_list_at x) σ = enc_list_at x.
  Proof.
    induction x as [| b x IH]; intros m n σ.
    - reflexivity.
    - change (lam_abs (lam_abs (subst (lam_app (lam_app (tvar var0) (enc_bool_at b))
                                             (enc_list_at x)) (lift_sub 1 (lift_sub 1 σ))))
              = lam_abs (lam_abs (lam_app (lam_app (tvar var0) (enc_bool_at b)) (enc_list_at x)))).
      refine (ap (fun u => lam_abs (lam_abs u)) _).
      refine (subst_lam_app _ _ _ @ _).
      refine (ap011 lam_app (subst_lam_app _ _ _ @ _) (IH _ _ _)).
      exact (ap (lam_app (tvar var0)) (subst_enc_bool_at b _)).
  Qed.

  (** A weakened closed term, substituted by closed terms, is itself. *)
  Lemma subst_wk0 {m : nat} (t : Ter 0) (σ : Fin m -> Ter 0) : subst (wk0 t) σ = t.
  Proof.
    unfold wk0. refine (subst_rename _ _ _ @ _ @ subst_var t).
    apply subst_ext. intros [].
  Qed.

End Subst.
