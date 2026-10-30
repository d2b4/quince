(** Regular formulas over a signature, well scoped by their number of
    free variables, and their substitution laws. A regular formula in
    scope [n] is [⊤], an equation between terms, an atom, a conjunction,
    or an existential over a formula in scope [n + 1]; these are the
    connectives of regular logic. Terms are those of [Logic/Syntax], so
    term substitution and its laws are reused. The finite conjunction
    [rconj] of a family over [Fin k], and the equations [reqs] between two
    tuples of terms, are what the equality rules of the calculus need.

    Substitution [rsubst φ σ] maps term substitution over equations and
    atoms and lifts it under [∃]; it depends only on the values of [σ],
    substituting variables for themselves is the identity, substituting
    twice is substituting the composite, and it commutes with [rconj].
    Weakening [rshift] and instantiation [rinst] are substitutions.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 3, (T1) to
    (F4) (p. 12), where the language is many-sorted, has constants and
    names its variables; here it is single-sorted, as [Logic/Syntax] is,
    a constant is a function symbol of arity 0, and the scope is an
    index of the type. The laws are those of [Logic/Syntax], proved again for
    this inductive.

    Contents:
    1. Regular formulas
    2. Substitution, weakening and instantiation
    3. The substitution laws

    Layer: Logic.
    Dependencies: Syntax; TypeTheory Binding, Substitution; Hierarchy
    FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax.

(** * 1. Regular formulas *)

Inductive rform (Sg : FolSig) : nat -> Type :=
| rtop {n : nat} : rform Sg n
| req {n : nat} : term Sg n -> term Sg n -> rform Sg n
| ratom {n : nat} (P : fol_pred Sg) : (Fin (fol_pred_arity P) -> term Sg n) -> rform Sg n
| rand {n : nat} : rform Sg n -> rform Sg n -> rform Sg n
| rex {n : nat} : rform Sg (S n) -> rform Sg n.

Arguments rtop {Sg n}.
Arguments req {Sg n} s t.
Arguments ratom {Sg n} P ts.
Arguments rand {Sg n} φ ψ.
Arguments rex {Sg n} φ.

(** A function symbol applied to a tuple of terms. *)
Definition tfunc {Sg : FolSig} {n : nat} (f : fol_func Sg)
  (ts : Fin (fol_func_arity f) -> term Sg n) : term Sg n
  := top (Sg := term_sig Sg) f ts.

(** The conjunction of a family over [Fin k], [⊤] when [k = 0]. *)
Fixpoint rconj {Sg : FolSig} {n : nat} (k : nat) : (Fin k -> rform Sg n) -> rform Sg n
  := match k with
     | 0%nat => fun _ => rtop
     | S k => fun φs => rand (rconj k (fun i => φs (inl i))) (φs (inr tt))
     end.

(** Two tuples of terms equal componentwise. *)
Definition reqs {Sg : FolSig} {n k : nat} (s t : Fin k -> term Sg n) : rform Sg n
  := rconj k (fun i => req (s i) (t i)).

Example reqs_two {Sg : FolSig} {n : nat} (s t : Fin 2 -> term Sg n)
  : reqs s t = rand (rand rtop (req (s (inl (inr tt))) (t (inl (inr tt)))))
                 (req (s (inr tt)) (t (inr tt)))
  := idpath.

(** The relation signature of [Logic/Syntax]: [∃y. R(x, y) ∧ y = x]. *)
Example rel_regular : rform rel_sig 1
  := rex (rand (ratom (Sg := rel_sig) tt (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end))
                (req (tvar var0) (tvar var1))).

(** * 2. Substitution, weakening and instantiation *)

Section RegularSubst.

  Context {Sg : FolSig}.

  Fixpoint rsubst {m : nat} (φ : rform Sg m) : forall {n : nat}, (Fin m -> term Sg n) -> rform Sg n
    := match φ with
       | @rtop _ _ => fun n σ => rtop
       | @req _ _ s t => fun n σ => req (subst s σ) (subst t σ)
       | @ratom _ _ P ts => fun n σ => ratom P (fun i => subst (ts i) σ)
       | @rand _ _ φ ψ => fun n σ => rand (rsubst φ σ) (rsubst ψ σ)
       | @rex _ _ φ => fun n σ => rex (rsubst φ (lift_sub 1 σ))
       end.

  Arguments rsubst {m} φ {n} σ.

  (** Weakening into a scope with one more variable, the new index 0. *)
  Definition rshift {n : nat} (φ : rform Sg n) : rform Sg (S n)
    := rsubst φ (fun x => tvar (fin_incl x)).

  (** The innermost variable replaced by [t]. *)
  Definition rinst {n : nat} (φ : rform Sg (S n)) (t : term Sg n) : rform Sg n
    := rsubst φ (inst_sub t).

  Example rsubst_req_var {m n : nat} (x y : Fin m) (σ : Fin m -> term Sg n)
    : rsubst (req (tvar x) (tvar y)) σ = req (σ x) (σ y) := idpath.

  Example rsubst_rex {m n : nat} (φ : rform Sg (S m)) (σ : Fin m -> term Sg n)
    : rsubst (rex φ) σ = rex (rsubst φ (lift_sub 1 σ)) := idpath.

  Lemma rsubst_rconj {m n k : nat} (φs : Fin k -> rform Sg m) (σ : Fin m -> term Sg n)
    : rsubst (rconj k φs) σ = rconj k (fun i => rsubst (φs i) σ).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (ap (fun z => rand z _) (IH _)).
  Qed.

  Lemma rsubst_reqs {m n k : nat} (s t : Fin k -> term Sg m) (σ : Fin m -> term Sg n)
    : rsubst (reqs s t) σ = reqs (fun i => subst (s i) σ) (fun i => subst (t i) σ).
  Proof. exact (rsubst_rconj _ σ). Qed.

  (** * 3. The substitution laws *)

  Context `{Funext}.

  Lemma rsubst_ext {m : nat} (φ : rform Sg m) {n : nat} (σ σ' : Fin m -> term Sg n)
    (h : forall x, σ x = σ' x) : rsubst φ σ = rsubst φ σ'.
  Proof.
    revert n σ σ' h.
    induction φ as [m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IH]; intros n σ σ' h; cbn.
    - reflexivity.
    - exact (ap011 req (subst_ext _ _ _ h) (subst_ext _ _ _ h)).
    - exact (ap (ratom P) (path_forall _ _ (fun i => subst_ext _ _ _ h))).
    - exact (ap011 rand (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap rex (IH _ _ _ (lift_sub_ext 1 σ σ' h))).
  Qed.

  Theorem rsubst_var {n : nat} (φ : rform Sg n) : rsubst φ tvar = φ.
  Proof.
    induction φ as [n | n s t | n P ts | n φ IHφ ψ IHψ | n φ IH]; cbn.
    - reflexivity.
    - exact (ap011 req (subst_var _) (subst_var _)).
    - exact (ap (ratom P) (path_forall _ _ (fun i => subst_var _))).
    - exact (ap011 rand IHφ IHψ).
    - exact (ap rex (rsubst_ext _ _ _ (lift_sub_var 1) @ IH)).
  Qed.

  Theorem rsubst_rsubst {l : nat} (φ : rform Sg l) {m n : nat} (σ : Fin l -> term Sg m)
    (τ : Fin m -> term Sg n) : rsubst (rsubst φ σ) τ = rsubst φ (fun x => subst (σ x) τ).
  Proof.
    revert m n σ τ.
    induction φ as [l | l s t | l P ts | l φ IHφ ψ IHψ | l φ IH]; intros m n σ τ; cbn.
    - reflexivity.
    - exact (ap011 req (subst_subst _ _ _) (subst_subst _ _ _)).
    - exact (ap (ratom P) (path_forall _ _ (fun i => subst_subst _ _ _))).
    - exact (ap011 rand (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap rex (IH _ _ _ _ @ rsubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
  Qed.

  Lemma rinst_rshift {n : nat} (φ : rform Sg n) (t : term Sg n) : rinst (rshift φ) t = φ.
  Proof.
    refine (rsubst_rsubst _ _ _ @ _). exact (rsubst_var φ).
  Qed.

  (** Weakening commutes with substitution: [(↑φ)[σ⁺] = ↑(φ[σ])]. *)
  Lemma rsubst_rshift {m n : nat} (φ : rform Sg m) (σ : Fin m -> term Sg n)
    : rsubst (rshift φ) (lift_sub 1 σ) = rshift (rsubst φ σ).
  Proof.
    refine (rsubst_rsubst _ _ _ @ rsubst_ext _ _ _ _ @ (rsubst_rsubst _ _ _)^).
    intro x. exact (rename_as_subst _ _).
  Qed.

End RegularSubst.

Arguments rsubst {Sg m} φ {n} σ.
