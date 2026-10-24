(** Morphisms of binding signatures and signature extension. A
    morphism [f : Sg -> Sg'] sends each operation [c] to an operation
    [f c] of [Sg'], each argument position [i] of [f c] to a position
    [e i] of [c], binding as many variables: [sig_bind (f c) i =
    sig_bind c (e i)]. It translates terms, operation by operation,
    commuting with renaming and with substitution, so the translation is
    a morphism of the syntax relative monads, and it sends each
    operation's term to the image operation's, by computation: a
    morphism of representations. The sum of two signatures extends
    each, by the inclusions.

    Original, following Ahrens, "Modules over relative monads for
    syntax and semantics", arXiv 1107.5252v3, Definitions 6 (page 7)
    and 39 (page 14), for the relative monad on [Fin] in sets; morphisms
    of signatures as maps of operations with matching binders are
    added.

    Contents:
    1. Signature morphisms and the translation of terms
    2. The translation commutes with renaming and substitution
    3. A morphism of syntax relative monads
    4. Signature extension

    Layer: TypeTheory.
    Dependencies: Binding, Substitution, SyntaxMonad; Categories
    Category, RelativeMonad, RelativeMonadMor; HoTT Basics, Types,
    Spaces.Nat.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category RelativeMonad RelativeMonadMor.
From Quince.TypeTheory Require Import Binding Substitution SyntaxMonad.

(** * 1. Signature morphisms and the translation of terms *)

Record SigMor (Sg Sg' : BindingSig) := {
  sigmor_op : sig_op Sg -> sig_op Sg' ;
  sigmor_pos : forall c : sig_op Sg, Fin (sig_arity (sigmor_op c)) -> Fin (sig_arity c) ;
  sigmor_bind : forall (c : sig_op Sg) (i : Fin (sig_arity (sigmor_op c))),
    sig_bind (sigmor_op c) i = sig_bind c (sigmor_pos c i) }.

Arguments sigmor_op {Sg Sg'} f c : rename.
Arguments sigmor_pos {Sg Sg'} f c i : rename.
Arguments sigmor_bind {Sg Sg'} f c i : rename.

Section Translate.

  Context {Sg Sg' : BindingSig} (f : SigMor Sg Sg').

  Fixpoint sig_translate {n : nat} (t : Tm Sg n) : Tm Sg' n
    := match t with
       | @tvar _ _ x => tvar x
       | @top _ m c ts => top (sigmor_op f c) (fun i =>
           transport (fun k => Tm Sg' (k + m)) (sigmor_bind f c i)^
             (sig_translate (ts (sigmor_pos f c i))))
       end.

  Example sig_translate_tvar {n : nat} (x : Fin n) : sig_translate (tvar x) = tvar x := idpath.

  (** The translation of an operation is the image operation on the
      translated arguments, by computation. *)
  Example sig_translate_top {n : nat} (c : sig_op Sg) (ts : forall i, Tm Sg (sig_bind c i + n))
    : sig_translate (top c ts)
      = top (sigmor_op f c) (fun i => transport (fun k => Tm Sg' (k + n)) (sigmor_bind f c i)^
                                        (sig_translate (ts (sigmor_pos f c i))))
    := idpath.

  (** * 2. The translation commutes with renaming and substitution *)

  Lemma transport_rename {k k' l m : nat} (p : k' = k) (u : Tm Sg' (k + l)) (ρ : Fin l -> Fin m)
    : transport (fun j => Tm Sg' (j + m)) p^ (rename u (lift_ren k ρ))
      = rename (transport (fun j => Tm Sg' (j + l)) p^ u) (lift_ren k' ρ).
  Proof. destruct p. reflexivity. Qed.

  Lemma transport_subst {k k' l m : nat} (p : k' = k) (u : Tm Sg' (k + l))
    (σ : Fin l -> Tm Sg' m)
    : transport (fun j => Tm Sg' (j + m)) p^ (subst u (lift_sub k σ))
      = subst (transport (fun j => Tm Sg' (j + l)) p^ u) (lift_sub k' σ).
  Proof. destruct p. reflexivity. Qed.

  Context `{Funext}.

  Theorem sig_translate_rename {l : nat} (t : Tm Sg l) {m : nat} (ρ : Fin l -> Fin m)
    : sig_translate (rename t ρ) = rename (sig_translate t) ρ.
  Proof.
    revert m ρ. induction t as [l x | l c ts IH]; intros m ρ.
    - reflexivity.
    - refine (ap (top _) (path_forall _ _ _)). intro i. cbn.
      exact (ap _ (IH _ _ _) @ transport_rename (sigmor_bind f c i) _ ρ).
  Qed.

  Lemma sig_translate_lift_sub (k : nat) {m n : nat} (σ : Fin m -> Tm Sg n) (x : Fin (k + m))
    : sig_translate (lift_sub k σ x) = lift_sub k (fun y => sig_translate (σ y)) x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | u].
      + exact (sig_translate_rename _ _ @ ap (fun w => rename w _) (IH x)).
      + reflexivity.
  Qed.

  Theorem sig_translate_subst {l : nat} (t : Tm Sg l) {m : nat} (σ : Fin l -> Tm Sg m)
    : sig_translate (subst t σ) = subst (sig_translate t) (fun y => sig_translate (σ y)).
  Proof.
    revert m σ. induction t as [l x | l c ts IH]; intros m σ.
    - reflexivity.
    - refine (ap (top _) (path_forall _ _ _)). intro i. cbn.
      refine (ap _ (IH _ _ _ @ subst_ext _ _ _ (sig_translate_lift_sub _ σ)) @ _).
      exact (transport_subst (sigmor_bind f c i) _ _).
  Qed.

  (** * 3. A morphism of syntax relative monads *)

  Context `{IsHSet (sig_op Sg), IsHSet (sig_op Sg')}.

  Definition sig_relmonadmor : RelMonadMor (syntax_relmonad Sg) (syntax_relmonad Sg').
  Proof.
    refine (fun n => @sig_translate n; (fun n => idpath, _)).
    intros m n σ. apply path_forall. intro t.
    exact (sig_translate_subst t σ)^.
  Defined. (* data: its components are the translation *)

  Example sig_relmonadmor_component (n : nat) (t : Tm Sg n)
    : sig_relmonadmor.1 n t = sig_translate t := idpath.

End Translate.

(** * 4. Signature extension *)

(** The operations of either signature, with their arities and
    binders. *)
Definition sig_sum (Sg Sg' : BindingSig) : BindingSig
  := Build_BindingSig (sig_op Sg + sig_op Sg')
       (fun c => match c with inl a => sig_arity a | inr b => sig_arity b end)
       (fun c => match c return Fin (match c with inl a => sig_arity a | inr b => sig_arity b end) -> nat
                 with inl a => sig_bind a | inr b => sig_bind b end).

Definition sigmor_inl (Sg Sg' : BindingSig) : SigMor Sg (sig_sum Sg Sg')
  := Build_SigMor Sg (sig_sum Sg Sg') inl (fun c i => i) (fun c i => idpath).

Definition sigmor_inr (Sg Sg' : BindingSig) : SigMor Sg' (sig_sum Sg Sg')
  := Build_SigMor Sg' (sig_sum Sg Sg') inr (fun c i => i) (fun c i => idpath).

(** One constant, with no arguments. *)
Definition const_sig : BindingSig := Build_BindingSig Unit (fun _ => 0%nat) (fun _ i => Empty_rec i).

(** Extending the λ-calculus by a constant keeps [λx. x]. *)
Example sig_translate_lam_id
  : sig_translate (sigmor_inl lam_sig const_sig) (lam_abs (n := 0) (tvar var0))
    = top (Sg := sig_sum lam_sig const_sig) (inl false) (fun _ => tvar var0)
  := idpath.
