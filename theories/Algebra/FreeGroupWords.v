(** Words for the free group. A letter on a type [X] is a generator
    [inl x] or a formal inverse [inr x]; flipping exchanges the two. A
    word is a list of letters, and its inverse is the reversed list of
    flipped letters, so inverting reverses concatenation and is an
    involution. One step of reduction deletes a letter followed by its
    flip, [u a a' v ~> u v]; it is compatible with concatenation on
    either side and with inversion. The carrier of the free group is
    the set quotient of words by reduction, a set whether or not [X]
    is; concatenation, the empty word and inversion descend to it.

    Re-proved from Coq-HoTT Algebra.Groups.FreeGroup ([Words],
    [change_sign], [change_sign_inv], [freegroup_type],
    [freegroup_eta], [freegroup_tau], [sgop_freegroup],
    [word_change_sign], [word_change_sign_ww], [word_change_sign_inv],
    [inverse_freegroup_type]; the module names no author) onto the
    Quince tower: the quotient is the kernel's [Quotient] of an
    inductive reduction relation rather than a truncated coequalizer,
    and the inverse of a word is defined by recursion.

    Contents:
    1. Letters and words
    2. The inverse of a word
    3. Reduction
    4. The quotient and its operations

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.FreeGroup; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 582 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List ListTheory.

Local Open Scope list_scope.

Section Words.

  Context {X : Type}.

  (** * 1. Letters and words *)

  Definition flip (a : X + X) : X + X := match a with inl x => inr x | inr x => inl x end.

  Example flip_inl (x : X) : flip (inl x) = inr x := idpath.

  Lemma flip_flip (a : X + X) : flip (flip a) = a.
  Proof. by destruct a. Qed.

  Definition word : Type := list (X + X).

  (** * 2. The inverse of a word *)

  Fixpoint word_inv (w : word) : word :=
    match w with
    | nil => nil
    | a :: w => word_inv w ++ [flip a]
    end.

  Example word_inv_pair (x y : X) : word_inv [inl x, inr y] = [inl y, inr x] := idpath.

  Lemma word_inv_app (w w' : word) : word_inv (w ++ w') = word_inv w' ++ word_inv w.
  Proof.
    induction w as [| a w IH]; cbn [app word_inv].
    - exact (app_nil _)^.
    - rewrite IH. exact (app_assoc _ _ _)^.
  Qed.

  Lemma word_inv_inv (w : word) : word_inv (word_inv w) = w.
  Proof.
    induction w as [| a w IH]; [reflexivity |]. cbn [word_inv].
    rewrite word_inv_app, IH. cbn. rewrite flip_flip. reflexivity.
  Qed.

  (** * 3. Reduction *)

  Inductive reduce : word -> word -> Type :=
    | reduce_step (u : word) (a : X + X) (v : word) : reduce (u ++ a :: flip a :: v) (u ++ v).

  Example reduce_pair (x : X) : reduce [inl x, inr x] nil := reduce_step nil (inl x) nil.

  Definition reduce_transport {w1 w2 w1' w2' : word} (p : w1 = w2) (q : w1' = w2')
    : reduce w1 w1' -> reduce w2 w2'
    := match p, q with idpath, idpath => idmap end.

  Lemma reduce_app_l (z : word) {w w' : word} : reduce w w' -> reduce (z ++ w) (z ++ w').
  Proof.
    intros [u a v].
    exact (reduce_transport (app_assoc z u _)^ (app_assoc z u v)^ (reduce_step (z ++ u) a v)).
  Qed.

  Lemma reduce_app_r (z : word) {w w' : word} : reduce w w' -> reduce (w ++ z) (w' ++ z).
  Proof.
    intros [u a v].
    exact (reduce_transport (app_assoc u (a :: flip a :: v) z) (app_assoc u v z)
             (reduce_step u a (v ++ z))).
  Qed.

  Lemma reduce_inv {w w' : word} : reduce w w' -> reduce (word_inv w) (word_inv w').
  Proof.
    intros [u a v]. refine (reduce_transport _ _ (reduce_step (word_inv v) a (word_inv u))).
    - rewrite word_inv_app. cbn [word_inv]. rewrite flip_flip, <- !app_assoc. reflexivity.
    - exact (word_inv_app u v)^.
  Qed.

  (** * 4. The quotient and its operations *)

  Definition fg_carrier : Type := Quotient reduce.

  Definition fg_class (w : word) : fg_carrier := class_of reduce w.

  Definition fg_mul : fg_carrier -> fg_carrier -> fg_carrier
    := Quotient_rec2 reduce fg_carrier (fun w w' => fg_class (w ++ w'))
         (fun w w' z r => qglue (reduce_app_r z r)) (fun z w w' r => qglue (reduce_app_l z r)).

  Definition fg_unit : fg_carrier := fg_class nil.

  Definition fg_inv : fg_carrier -> fg_carrier
    := Quotient_rec reduce fg_carrier (fun w => fg_class (word_inv w)) (fun w w' r => qglue (reduce_inv r)).

  Example fg_mul_class (w w' : word) : fg_mul (fg_class w) (fg_class w') = fg_class (w ++ w')
    := idpath.

  Example fg_inv_class (w : word) : fg_inv (fg_class w) = fg_class (word_inv w) := idpath.

  Lemma fg_cancel (u : word) (a : X + X) (v : word)
    : fg_class (u ++ a :: flip a :: v) = fg_class (u ++ v).
  Proof. exact (qglue (reduce_step u a v)). Qed.

End Words.

Arguments word X : clear implicits.
Arguments fg_carrier X : clear implicits.
