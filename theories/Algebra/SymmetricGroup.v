(** The symmetric group. Under Funext the self-equivalences of a set
    form a group under composition, [f · g = f ∘ g], with the identity
    as unit and the inverse equivalence as inverse, and right
    translation [s ↦ s ∘ t] is an equivalence. On a type with
    decidable paths the transposition [(a b)] exchanges [a] and [b] and
    fixes every other point; it is an involution, [(a b) = (b a)],
    [(a a)] is the identity, and for distinct [a], [b], [c]
    conjugating [(a b)] by [(b c)] gives [(a c)].

    Original. The statement shapes are Mathlib's [Equiv.Perm] group
    and [Equiv.swap] ([swap_self], [swap_comm], [swap_apply_left],
    [swap_apply_right], [swap_apply_of_ne_of_ne], [swap_mul_self],
    [swap_mul_swap_mul_swap]); nothing is copied. [swap_conj] assumes
    [b ≠ c] besides [a ≠ b] and [a ≠ c], which are all that Mathlib's
    [swap_mul_swap_mul_swap] assumes.

    Contents:
    1. The group of permutations
    2. Transpositions
    3. Conjugating transpositions

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.

(** * 1. The group of permutations *)

Section Permutations.

  Context `{Funext} (X : Type) `{IsHSet X}.

  Definition perm : Type := X <~> X.

  Definition perm_op (f g : perm) : perm := f oE g.

  Definition perm_id : perm := equiv_idmap.

  Definition perm_inv (f : perm) : perm := equiv_inverse f.

  Example perm_op_apply (f g : perm) (x : X) : perm_op f g x = f (g x) := idpath.

  Definition path_perm {f g : perm} (h : forall x, f x = g x) : f = g
    := path_equiv (path_forall _ _ h).

  Global Instance isgroup_perm : IsGroup perm_op perm_id perm_inv.
  Proof.
    snrefine (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact _.
    - intros f g h. apply path_perm. reflexivity.
    - intro f. apply path_perm. reflexivity.
    - intro f. apply path_perm. reflexivity.
    - intro f. apply path_perm. exact (eissect f).
    - intro f. apply path_perm. exact (eisretr f).
  Qed.

  Definition symmetric_group : Group := Build_Group perm perm_op perm_id perm_inv isgroup_perm.

  Example perm_inv_apply (f : perm) (x : X) : perm_inv f (f x) = x := eissect f x.

  (** Right translation [s ↦ s ∘ t] by a permutation [t] is an
      equivalence, with inverse right translation by [t⁻¹]. *)
  Definition equiv_perm_op_r (t : perm) : perm <~> perm.
  Proof.
    snapply equiv_adjointify.
    - exact (fun s => perm_op s t).
    - exact (fun s => perm_op s (perm_inv t)).
    - intro s. apply path_perm. intro x. exact (ap s (eissect t x)).
    - intro s. apply path_perm. intro x. exact (ap s (eisretr t x)).
  Defined. (* data: its value is computed with *)

  Example equiv_perm_op_r_apply (t s : perm) (x : X) : equiv_perm_op_r t s x = s (t x)
    := idpath.

End Permutations.

Arguments perm_op {X} f g.
Arguments perm_id {X}.
Arguments perm_inv {X} f.
Arguments path_perm {_ X f g} h.
Arguments equiv_perm_op_r {_ X} t.

(** * 2. Transpositions *)

Section Transpositions.

  Context {X : Type} `{DecidablePaths X}.

  Definition swap_fun (a b x : X) : X :=
    match dec_paths x a with
    | inl _ => b
    | inr _ => match dec_paths x b with inl _ => a | inr _ => x end
    end.

  Lemma swap_fun_l (a b : X) : swap_fun a b a = b.
  Proof. unfold swap_fun. destruct (dec_paths a a) as [_ | n]; [reflexivity | destruct (n idpath)]. Qed.

  Lemma swap_fun_r (a b : X) : swap_fun a b b = a.
  Proof.
    unfold swap_fun. destruct (dec_paths b a) as [p | _]; [exact p |].
    destruct (dec_paths b b) as [_ | n]; [reflexivity | destruct (n idpath)].
  Qed.

  Lemma swap_fun_other (a b x : X) : x <> a -> x <> b -> swap_fun a b x = x.
  Proof.
    intros na nb. unfold swap_fun.
    destruct (dec_paths x a) as [p | _]; [destruct (na p) |].
    destruct (dec_paths x b) as [p | _]; [destruct (nb p) | reflexivity].
  Qed.

  Lemma swap_fun_invol (a b x : X) : swap_fun a b (swap_fun a b x) = x.
  Proof.
    destruct (dec_paths x a) as [p | na].
    - destruct p. rewrite swap_fun_l. exact (swap_fun_r x b).
    - destruct (dec_paths x b) as [q | nb].
      + destruct q. rewrite swap_fun_r. exact (swap_fun_l a x).
      + rewrite !(swap_fun_other a b x na nb). reflexivity.
  Qed.

  Definition swap (a b : X) : X <~> X
    := equiv_adjointify (swap_fun a b) (swap_fun a b) (swap_fun_invol a b) (swap_fun_invol a b).

  Example swap_unfold (a b x : X) : swap a b x = swap_fun a b x := idpath.

  Definition swap_l (a b : X) : swap a b a = b := swap_fun_l a b.
  Definition swap_r (a b : X) : swap a b b = a := swap_fun_r a b.
  Definition swap_other (a b x : X) : x <> a -> x <> b -> swap a b x = x := swap_fun_other a b x.

  Lemma swap_invol (a b x : X) : swap a b (swap a b x) = x.
  Proof. exact (swap_fun_invol a b x). Qed.

  Lemma swap_comm_pointwise (a b x : X) : swap a b x = swap b a x.
  Proof.
    destruct (dec_paths x a) as [p | na].
    - destruct p. exact (swap_l x b @ (swap_r b x)^).
    - destruct (dec_paths x b) as [q | nb].
      + destruct q. exact (swap_r a x @ (swap_l x a)^).
      + exact (swap_other a b x na nb @ (swap_other b a x nb na)^).
  Qed.

  Lemma swap_self_pointwise (a x : X) : swap a a x = x.
  Proof.
    destruct (dec_paths x a) as [p | na].
    - destruct p. exact (swap_l x x).
    - exact (swap_other a a x na na).
  Qed.

End Transpositions.

Example swap_bool : swap true false true = false := idpath.

(** * 3. Conjugating transpositions *)

Ltac neq := let q := fresh in intro q;
  match goal with
  | h : ~ (_ = _) |- _ => first [exact (h q) | exact (h q^)]
  | h : _ = _ -> Empty |- _ => first [exact (h q) | exact (h q^)]
  end.

Section Group.

  Context `{Funext} {X : Type} `{DecidablePaths X}.

  Lemma swap_comm (a b : X) : swap a b = swap b a :> perm X.
  Proof. exact (path_perm (swap_comm_pointwise a b)). Qed.

  Lemma swap_self (a : X) : swap a a = perm_id :> perm X.
  Proof. apply path_perm. exact (swap_self_pointwise a). Qed.

  Lemma swap_mul_self (a b : X) : perm_op (swap a b) (swap a b) = perm_id :> perm X.
  Proof. apply path_perm. exact (swap_invol a b). Qed.

  Lemma swap_conj (a b c : X) (nab : a <> b) (nac : a <> c) (nbc : b <> c)
    : perm_op (swap b c) (perm_op (swap a b) (swap b c)) = swap a c :> perm X.
  Proof.
    apply path_perm. intro x. change (swap b c (swap a b (swap b c x)) = swap a c x).
    destruct (dec_paths x a) as [p | na]; [| destruct (dec_paths x b) as [p | nb]];
      [| | destruct (dec_paths x c) as [p | nc]]; try destruct p.
    - rewrite (swap_other b c x) by neq. rewrite swap_l, swap_l. exact (swap_l x c)^.
    - rewrite swap_l, (swap_other a x c) by neq. rewrite swap_r. exact (swap_other a c x na nbc)^.
    - rewrite swap_r, swap_r, (swap_other b x a) by neq. exact (swap_r a x)^.
    - rewrite !(swap_other b c x) by neq. rewrite (swap_other a b x) by neq.
      rewrite (swap_other b c x) by neq. exact (swap_other a c x na nc)^.
  Qed.

End Group.
