(** First-order formulas over a signature, well scoped by their number
    of free variables, and their substitution laws. A signature gives
    function and predicate symbols with arities; its terms are section
    17's terms of a binding signature whose operations bind nothing, so
    renaming and substitution of terms and their laws are reused. A
    formula in scope [n] is [⊥], an atom (a predicate applied to terms),
    an implication, conjunction or disjunction, or a quantifier over a
    formula in scope [n + 1].

    Substitution [fsubst φ σ] maps term substitution over the atoms and
    lifts it under a quantifier, so that index 0 is kept and the other
    variables shift. It depends only on the values of [σ], substituting
    variables for themselves is the identity, and substituting twice is
    substituting the composite. Weakening [fshift] and instantiation of
    the innermost variable [finst] are substitutions, and commute with
    substitution as the term versions do.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 1 (p. 4, terms and
    formulas) and Definition 2 (p. 5, instantiation), there over
    unscoped de Bruijn indices; here the scope is an index of the type.

    Contents:
    1. Signatures, terms and formulas
    2. Substitution, weakening and instantiation
    3. The substitution laws

    Layer: Logic.
    Dependencies: TypeTheory Binding, Substitution; Hierarchy FinSets,
    List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.

(** * 1. Signatures, terms and formulas *)

Record FolSig := {
  fol_func : Type ;
  fol_func_arity : fol_func -> nat ;
  fol_pred : Type ;
  fol_pred_arity : fol_pred -> nat }.

Arguments fol_func_arity {_} f.
Arguments fol_pred_arity {_} P.

(** Function symbols are operations binding nothing. *)
Definition term_sig (Sg : FolSig) : BindingSig
  := Build_BindingSig (fol_func Sg) fol_func_arity (fun _ _ => 0%nat).

Definition term (Sg : FolSig) (n : nat) : Type := Tm (term_sig Sg) n.

Inductive form (Sg : FolSig) : nat -> Type :=
| fbot {n : nat} : form Sg n
| fatom {n : nat} (P : fol_pred Sg) : (Fin (fol_pred_arity P) -> term Sg n) -> form Sg n
| fimp {n : nat} : form Sg n -> form Sg n -> form Sg n
| fand {n : nat} : form Sg n -> form Sg n -> form Sg n
| forr {n : nat} : form Sg n -> form Sg n -> form Sg n
| fall {n : nat} : form Sg (S n) -> form Sg n
| fex {n : nat} : form Sg (S n) -> form Sg n.

Arguments fbot {Sg n}.
Arguments fatom {Sg n} P ts.
Arguments fimp {Sg n} φ ψ.
Arguments fand {Sg n} φ ψ.
Arguments forr {Sg n} φ ψ.
Arguments fall {Sg n} φ.
Arguments fex {Sg n} φ.

Definition fneg {Sg : FolSig} {n : nat} (φ : form Sg n) : form Sg n := fimp φ fbot.

(** A formula's connectives and quantifiers, read back as a tree with
    the atoms forgotten, so that formulas can be compared in Examples. *)
Inductive FormShape : Type :=
| sh_bot | sh_atom | sh_imp (a b : FormShape) | sh_and (a b : FormShape)
| sh_or (a b : FormShape) | sh_all (a : FormShape) | sh_ex (a : FormShape).

Fixpoint form_shape {Sg : FolSig} {n : nat} (φ : form Sg n) : FormShape
  := match φ with
     | @fbot _ _ => sh_bot
     | @fatom _ _ _ _ => sh_atom
     | @fimp _ _ φ ψ => sh_imp (form_shape φ) (form_shape ψ)
     | @fand _ _ φ ψ => sh_and (form_shape φ) (form_shape ψ)
     | @forr _ _ φ ψ => sh_or (form_shape φ) (form_shape ψ)
     | @fall _ _ φ => sh_all (form_shape φ)
     | @fex _ _ φ => sh_ex (form_shape φ)
     end.

(** The signature of one binary predicate and no function symbols. *)
Definition rel_sig : FolSig := Build_FolSig Empty (Empty_rec) Unit (fun _ => 2%nat).

Definition rel_atom {n : nat} (x y : Fin n) : form rel_sig n
  := fatom (tt : fol_pred rel_sig)
       (fun i : Fin 2 => match i with inl _ => tvar x | inr _ => tvar y end).

(** [∀x. ∃y. R x y] *)
Definition rel_total : form rel_sig 0 := fall (fex (rel_atom (n := 2) var1 var0)).

Example form_shape_rel_total : form_shape rel_total = sh_all (sh_ex sh_atom) := idpath.

(** * 2. Substitution, weakening and instantiation *)

Section FormSubst.

  Context {Sg : FolSig}.

  Fixpoint fsubst {m : nat} (φ : form Sg m) : forall {n : nat}, (Fin m -> term Sg n) -> form Sg n
    := match φ with
       | @fbot _ _ => fun n σ => fbot
       | @fatom _ _ P ts => fun n σ => fatom P (fun i => subst (ts i) σ)
       | @fimp _ _ φ ψ => fun n σ => fimp (fsubst φ σ) (fsubst ψ σ)
       | @fand _ _ φ ψ => fun n σ => fand (fsubst φ σ) (fsubst ψ σ)
       | @forr _ _ φ ψ => fun n σ => forr (fsubst φ σ) (fsubst ψ σ)
       | @fall _ _ φ => fun n σ => fall (fsubst φ (lift_sub 1 σ))
       | @fex _ _ φ => fun n σ => fex (fsubst φ (lift_sub 1 σ))
       end.

  Arguments fsubst {m} φ {n} σ.

  (** Weakening into a scope with one more variable, the new index 0. *)
  Definition fshift {n : nat} (φ : form Sg n) : form Sg (S n)
    := fsubst φ (fun x => tvar (fin_incl x)).

  (** The innermost variable replaced by [t]. *)
  Definition finst {n : nat} (φ : form Sg (S n)) (t : term Sg n) : form Sg n
    := fsubst φ (inst_sub t).

  Definition ctx_shift {n : nat} (Γ : list (form Sg n)) : list (form Sg (S n))
    := list_map fshift Γ.

  Example form_shape_fsubst {m n : nat} (φ : form Sg (S m)) (σ : Fin m -> term Sg n)
    : form_shape (fsubst (fall (fimp φ fbot)) σ)
      = sh_all (sh_imp (form_shape (fsubst φ (lift_sub 1 σ))) sh_bot)
    := idpath.

  (** * 3. The substitution laws *)

  Context `{Funext}.

  Lemma fsubst_ext {m : nat} (φ : form Sg m) {n : nat} (σ σ' : Fin m -> term Sg n)
    (h : forall x, σ x = σ' x) : fsubst φ σ = fsubst φ σ'.
  Proof.
    revert n σ σ' h.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ σ' h; cbn.
    - reflexivity.
    - exact (ap (fatom P) (path_forall _ _ (fun i => subst_ext _ _ _ h))).
    - exact (ap011 fimp (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap011 fand (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap011 forr (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap fall (IH _ _ _ (lift_sub_ext 1 σ σ' h))).
    - exact (ap fex (IH _ _ _ (lift_sub_ext 1 σ σ' h))).
  Qed.

  Theorem fsubst_var {n : nat} (φ : form Sg n) : fsubst φ tvar = φ.
  Proof.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; cbn.
    - reflexivity.
    - exact (ap (fatom P) (path_forall _ _ (fun i => subst_var _))).
    - exact (ap011 fimp IHφ IHψ).
    - exact (ap011 fand IHφ IHψ).
    - exact (ap011 forr IHφ IHψ).
    - exact (ap fall (fsubst_ext _ _ _ (lift_sub_var 1) @ IH)).
    - exact (ap fex (fsubst_ext _ _ _ (lift_sub_var 1) @ IH)).
  Qed.

  Theorem fsubst_fsubst {l : nat} (φ : form Sg l) {m n : nat} (σ : Fin l -> term Sg m)
    (τ : Fin m -> term Sg n) : fsubst (fsubst φ σ) τ = fsubst φ (fun x => subst (σ x) τ).
  Proof.
    revert m n σ τ.
    induction φ as [l | l P ts | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ
                   | l φ IH | l φ IH]; intros m n σ τ; cbn.
    - reflexivity.
    - exact (ap (fatom P) (path_forall _ _ (fun i => subst_subst _ _ _))).
    - exact (ap011 fimp (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap011 fand (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap011 forr (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap fall (IH _ _ _ _ @ fsubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
    - exact (ap fex (IH _ _ _ _ @ fsubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
  Qed.

  (** Two composites of substitutions agreeing on every variable give
      the same formula. *)
  Lemma fsubst_fsubst_ext {l m m' n : nat} (φ : form Sg l) (σ : Fin l -> term Sg m)
    (τ : Fin m -> term Sg n) (σ' : Fin l -> term Sg m') (τ' : Fin m' -> term Sg n)
    (h : forall x, subst (σ x) τ = subst (σ' x) τ')
    : fsubst (fsubst φ σ) τ = fsubst (fsubst φ σ') τ'.
  Proof.
    exact (fsubst_fsubst _ _ _ @ fsubst_ext _ _ _ h @ (fsubst_fsubst _ _ _)^).
  Qed.

  Lemma finst_fshift {n : nat} (φ : form Sg n) (t : term Sg n) : finst (fshift φ) t = φ.
  Proof.
    refine (fsubst_fsubst _ _ _ @ _). exact (fsubst_var φ).
  Qed.

  (** Weakening commutes with substitution: [(↑φ)[σ⁺] = ↑(φ[σ])]. *)
  Lemma fsubst_fshift {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n)
    : fsubst (fshift φ) (lift_sub 1 σ) = fshift (fsubst φ σ).
  Proof.
    apply fsubst_fsubst_ext. intro x.
    exact (rename_as_subst _ _).
  Qed.

  (** Instantiation commutes with substitution: [φ[t] σ = (φ σ⁺)[t σ]]. *)
  Lemma fsubst_finst {m n : nat} (φ : form Sg (S m)) (t : term Sg m) (σ : Fin m -> term Sg n)
    : fsubst (finst φ t) σ = finst (fsubst φ (lift_sub 1 σ)) (subst t σ).
  Proof.
    apply fsubst_fsubst_ext. intros [y | []].
    - exact ((subst_rename _ _ _ @ subst_var _)^).
    - reflexivity.
  Qed.

  (** Weakening under the binder and instantiating at the new variable
      gives the formula back. *)
  Lemma finst_lift_fshift {n : nat} (φ : form Sg (S n))
    : finst (fsubst φ (lift_sub 1 (fun x => tvar (fin_incl x)))) (tvar var0) = φ.
  Proof.
    refine (fsubst_fsubst _ _ _ @ _ @ fsubst_var φ).
    apply fsubst_ext. intros [y | []]; reflexivity.
  Qed.

  Lemma ctx_shift_fsubst {m n : nat} (Γ : list (form Sg m)) (σ : Fin m -> term Sg n)
    : list_map (fun ψ => fsubst ψ (lift_sub 1 σ)) (ctx_shift Γ)
      = ctx_shift (list_map (fun ψ => fsubst ψ σ) Γ).
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (fsubst_fshift ψ σ) IH).
  Qed.

End FormSubst.

Arguments fsubst {Sg m} φ {n} σ.
