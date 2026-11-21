(** Simultaneous substitution for the syntax of any binding signature,
    and its laws. A substitution [σ : Fin m -> Tm n] replaces each
    variable of scope [m] by a term of scope [n]; under [k] binders it
    is lifted, keeping the [k] new variables and weakening the terms it
    substitutes past them by renaming.

    Variables and substitution make the terms a relative monad on the
    inclusion of [Fin] into types, in the sense of Altenkirch, Chapman
    and Uustalu: the unit is [tvar], the Kleisli extension of [σ] is
    substitution by [σ], and the three laws hold: substituting into a
    variable gives its image (right unital), substituting variables for
    themselves is the identity (left unital), and substituting twice is
    substituting the composite (associativity). Renaming is substitution
    by variables, the functor the paper derives from the laws. The four
    fusion lemmas, renaming or substituting after renaming or
    substituting, are proved once for every signature; each lifts to
    binders by induction on their number. Instantiating the innermost
    variable, as a β-step does, commutes with substitution. For the
    λ-calculus, substitution commutes with application.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Definition
    2.1 (page 4) and Example 2.4 (page 5), without its quotients by β-
    and βη-equality.

    Contents:
    1. Substitution under binders
    2. Fusion with renaming
    3. The relative monad laws
    4. Instantiation
    5. Application in the λ-calculus

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.

(** * 1. Substitution under binders *)

Section Substitution.

  Context {Sg : BindingSig}.

  Fixpoint lift_sub (k : nat) {m n : nat} (σ : Fin m -> Tm Sg n) : Fin (k + m) -> Tm Sg (k + n)
    := match k return Fin (k + m) -> Tm Sg (k + n) with
       | O => σ
       | S k => fun x => match x with
                         | inl y => rename (lift_sub k σ y) fin_incl
                         | inr _ => tvar var0
                         end
       end.

  Fixpoint subst {m : nat} (t : Tm Sg m) : forall {n : nat}, (Fin m -> Tm Sg n) -> Tm Sg n
    := match t with
       | @tvar _ _ x => fun n σ => σ x
       | @top _ _ c ts => fun n σ => top c (fun i => subst (ts i) (lift_sub (sig_bind c i) σ))
       end.

  Arguments subst {m} t {n} σ.

  (** The right unital law holds by computation. *)
  Example subst_tvar {m n : nat} (σ : Fin m -> Tm Sg n) (x : Fin m) : subst (tvar x) σ = σ x
    := idpath.

  Context `{Funext}.

  Lemma lift_sub_ext (k : nat) {m n : nat} (σ σ' : Fin m -> Tm Sg n) (h : forall x, σ x = σ' x)
    (x : Fin (k + m)) : lift_sub k σ x = lift_sub k σ' x.
  Proof.
    induction k as [|k IH].
    - exact (h x).
    - destruct x as [x | u].
      + exact (ap (fun t => rename t fin_incl) (IH x)).
      + reflexivity.
  Qed.

  Lemma subst_ext {m : nat} (t : Tm Sg m) {n : nat} (σ σ' : Fin m -> Tm Sg n)
    (h : forall x, σ x = σ' x) : subst t σ = subst t σ'.
  Proof.
    revert n σ σ' h. induction t as [m x | m c ts IH]; intros n σ σ' h.
    - exact (h x).
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ _ (lift_sub_ext _ σ σ' h)).
  Qed.

  (** * 2. Fusion with renaming *)

  (** Renaming is substitution by variables. *)
  Lemma lift_sub_tvar (k : nat) {m n : nat} (ρ : Fin m -> Fin n) (x : Fin (k + m))
    : lift_sub k (tvar o ρ) x = tvar (lift_ren k ρ x).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | []].
      + exact (ap (fun t => rename t fin_incl) (IH x)).
      + reflexivity.
  Qed.

  Theorem rename_as_subst {m : nat} (t : Tm Sg m) {n : nat} (ρ : Fin m -> Fin n)
    : rename t ρ = subst t (tvar o ρ).
  Proof.
    revert n ρ. induction t as [m x | m c ts IH]; intros n ρ.
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ @ subst_ext _ _ _ (fun x => (lift_sub_tvar _ ρ x)^)).
  Qed.

  Lemma lift_sub_lift_ren (k : nat) {l m n : nat} (ρ : Fin l -> Fin m) (σ : Fin m -> Tm Sg n)
    (x : Fin (k + l)) : lift_sub k σ (lift_ren k ρ x) = lift_sub k (σ o ρ) x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | u].
      + exact (ap (fun t => rename t fin_incl) (IH x)).
      + reflexivity.
  Qed.

  Theorem subst_rename {l : nat} (t : Tm Sg l) {m n : nat} (ρ : Fin l -> Fin m)
    (σ : Fin m -> Tm Sg n) : subst (rename t ρ) σ = subst t (σ o ρ).
  Proof.
    revert m n ρ σ. induction t as [l x | l c ts IH]; intros m n ρ σ.
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ _ _ @ subst_ext _ _ _ (lift_sub_lift_ren _ ρ σ)).
  Qed.

  Lemma lift_ren_lift_sub (k : nat) {l m n : nat} (σ : Fin l -> Tm Sg m) (ρ : Fin m -> Fin n)
    (x : Fin (k + l))
    : rename (lift_sub k σ x) (lift_ren k ρ) = lift_sub k (fun y => rename (σ y) ρ) x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | u].
      + cbn. refine (rename_rename _ _ _ @ _).
        refine (_ @ ap (fun t => rename t fin_incl) (IH x)).
        exact (rename_rename (lift_sub k σ x) (lift_ren k ρ) fin_incl)^.
      + reflexivity.
  Qed.

  Theorem rename_subst {l : nat} (t : Tm Sg l) {m n : nat} (σ : Fin l -> Tm Sg m)
    (ρ : Fin m -> Fin n) : rename (subst t σ) ρ = subst t (fun y => rename (σ y) ρ).
  Proof.
    revert m n σ ρ. induction t as [l x | l c ts IH]; intros m n σ ρ.
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ _ _ @ subst_ext _ _ _ (lift_ren_lift_sub _ σ ρ)).
  Qed.

  (** * 3. The relative monad laws *)

  Lemma lift_sub_var (k : nat) {m : nat} (x : Fin (k + m))
    : lift_sub k (tvar : Fin m -> Tm Sg m) x = tvar x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | []].
      + exact (ap (fun t => rename t fin_incl) (IH x)).
      + reflexivity.
  Qed.

  (** Left unital law: [tvar* = id]. *)
  Theorem subst_var {m : nat} (t : Tm Sg m) : subst t tvar = t.
  Proof.
    induction t as [m x | m c ts IH].
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (subst_ext _ _ _ (lift_sub_var _) @ IH i).
  Qed.

  Lemma lift_sub_comp (k : nat) {l m n : nat} (σ : Fin l -> Tm Sg m) (τ : Fin m -> Tm Sg n)
    (x : Fin (k + l))
    : subst (lift_sub k σ x) (lift_sub k τ) = lift_sub k (fun y => subst (σ y) τ) x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | u].
      + cbn. refine (subst_rename _ _ _ @ _).
        refine (_ @ ap (fun t => rename t fin_incl) (IH x)).
        exact (rename_subst _ _ _)^.
      + reflexivity.
  Qed.

  (** Associativity: [(τ* ∘ σ)* = τ* ∘ σ*]. *)
  Theorem subst_subst {l : nat} (t : Tm Sg l) {m n : nat} (σ : Fin l -> Tm Sg m)
    (τ : Fin m -> Tm Sg n) : subst (subst t σ) τ = subst t (fun y => subst (σ y) τ).
  Proof.
    revert m n σ τ. induction t as [l x | l c ts IH]; intros m n σ τ.
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ _ _ @ subst_ext _ _ _ (lift_sub_comp _ σ τ)).
  Qed.

  (** * 4. Instantiation *)

  (** The innermost variable replaced by [u], the others kept. *)
  Definition inst_sub {n : nat} (u : Tm Sg n) : Fin (S n) -> Tm Sg n
    := fun x => match x with inl y => tvar y | inr _ => u end.

  Definition inst {n : nat} (s : Tm Sg (S n)) (u : Tm Sg n) : Tm Sg n := subst s (inst_sub u).

  Example inst_var0 {n : nat} (u : Tm Sg n) : inst (tvar var0) u = u := idpath.

  (** Instantiation commutes with substitution: [s[u] σ = (s σ⁺)[u σ]]. *)
  Theorem subst_inst {m n : nat} (s : Tm Sg (S m)) (u : Tm Sg m) (σ : Fin m -> Tm Sg n)
    : subst (inst s u) σ = inst (subst s (lift_sub 1 σ)) (subst u σ).
  Proof.
    unfold inst. refine (subst_subst _ _ _ @ _ @ (subst_subst _ _ _)^).
    apply subst_ext. intros [y | []].
    - exact ((subst_var _)^ @ (subst_rename _ _ _)^).
    - reflexivity.
  Qed.

End Substitution.

Arguments subst {Sg m} t {n} σ.

(** * 5. Application in the λ-calculus *)

(** Substitution commutes with application. With abstraction it does
    so by computation. *)
Lemma subst_lam_app `{Funext} {m n : nat} (s t : Tm lam_sig m) (σ : Fin m -> Tm lam_sig n)
  : subst (lam_app s t) σ = lam_app (subst s σ) (subst t σ).
Proof.
  unfold lam_app. cbn. apply ap. apply path_forall. intros [i | i]; reflexivity.
Qed.

(** [(x x)[λy. y]] is [(λy. y) (λy. y)]. *)
Example inst_self_apply
  : lam_tree (inst (lam_app (tvar var0) (tvar var0) : Tm lam_sig 1) (lam_abs (tvar var0)))
    = lt_app (lt_abs (lt_var 0)) (lt_abs (lt_var 0))
  := idpath.

(** [(λy. x y)[z]]: the free [z] is shifted past the binder. *)
Example inst_under_binder
  : lam_tree (inst (lam_abs (lam_app (tvar var1) (tvar var0)) : Tm lam_sig 2)
                (tvar var0 : Tm lam_sig 1))
    = lt_abs (lt_app (lt_var 1) (lt_var 0))
  := idpath.
