(** Coherent formulas over a signature, well scoped by their number of
    free variables, and their substitution laws. A coherent formula in
    scope [n] is a regular one ([Logic/RegularSyntax]) or [⊥] or a
    disjunction: [⊤], [⊥], an equation between terms, an atom, a
    conjunction, a disjunction, or an existential over a formula in
    scope [n + 1]. The finite conjunction [cconj] and the equations
    [ceqs] between two tuples of terms are those of [rconj] and [reqs].

    Substitution [csubst] is [rsubst] with two more cases; its laws, the
    same as [rsubst]'s, are proved again for this inductive. Each regular
    formula is a coherent one ([cform_of_rform]), and the inclusion
    commutes with substitution ([cform_of_rform_rsubst]), with
    weakening and with the equations [reqs].

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.1, p. 227: "coherent logic only has
    =, ∧, ⊤, ∨, ⊥, ∃", in a many-sorted language with named variables
    (p. 223); here it is
    single-sorted, as [Logic/Syntax] is, and the scope is an index of
    the type.

    Contents:
    1. Coherent formulas
    2. Substitution, weakening and instantiation
    3. The substitution laws
    4. Regular formulas as coherent ones

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax; TypeTheory Binding,
    Substitution; Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax.

(** * 1. Coherent formulas *)

Inductive cform (Sg : FolSig) : nat -> Type :=
| ctop {n : nat} : cform Sg n
| cbot {n : nat} : cform Sg n
| ceq {n : nat} : term Sg n -> term Sg n -> cform Sg n
| catom {n : nat} (P : fol_pred Sg) : (Fin (fol_pred_arity P) -> term Sg n) -> cform Sg n
| cand {n : nat} : cform Sg n -> cform Sg n -> cform Sg n
| cor {n : nat} : cform Sg n -> cform Sg n -> cform Sg n
| cex {n : nat} : cform Sg (S n) -> cform Sg n.

Arguments ctop {Sg n}.
Arguments cbot {Sg n}.
Arguments ceq {Sg n} s t.
Arguments catom {Sg n} P ts.
Arguments cand {Sg n} φ ψ.
Arguments cor {Sg n} φ ψ.
Arguments cex {Sg n} φ.

(** The conjunction of a family over [Fin k], [⊤] when [k = 0]. *)
Fixpoint cconj {Sg : FolSig} {n : nat} (k : nat) : (Fin k -> cform Sg n) -> cform Sg n
  := match k with
     | 0%nat => fun _ => ctop
     | S k => fun φs => cand (cconj k (fun i => φs (inl i))) (φs (inr tt))
     end.

(** Two tuples of terms equal componentwise. *)
Definition ceqs {Sg : FolSig} {n k : nat} (s t : Fin k -> term Sg n) : cform Sg n
  := cconj k (fun i => ceq (s i) (t i)).

Example ceqs_one {Sg : FolSig} {n : nat} (s t : Fin 1 -> term Sg n)
  : ceqs s t = cand ctop (ceq (s (inr tt)) (t (inr tt)))
  := idpath.

(** The relation signature of [Logic/Syntax]: [R(x, x) ∨ ∃y. R(x, y)]. *)
Example rel_coherent : cform rel_sig 1
  := cor (catom (Sg := rel_sig) tt (fun _ => tvar var0))
         (cex (catom (Sg := rel_sig) tt
                 (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end))).

(** * 2. Substitution, weakening and instantiation *)

Section CoherentSubst.

  Context {Sg : FolSig}.

  Fixpoint csubst {m : nat} (φ : cform Sg m) : forall {n : nat}, (Fin m -> term Sg n) -> cform Sg n
    := match φ with
       | @ctop _ _ => fun n σ => ctop
       | @cbot _ _ => fun n σ => cbot
       | @ceq _ _ s t => fun n σ => ceq (subst s σ) (subst t σ)
       | @catom _ _ P ts => fun n σ => catom P (fun i => subst (ts i) σ)
       | @cand _ _ φ ψ => fun n σ => cand (csubst φ σ) (csubst ψ σ)
       | @cor _ _ φ ψ => fun n σ => cor (csubst φ σ) (csubst ψ σ)
       | @cex _ _ φ => fun n σ => cex (csubst φ (lift_sub 1 σ))
       end.

  Arguments csubst {m} φ {n} σ.

  (** Weakening into a scope with one more variable, the new index 0. *)
  Definition cshift {n : nat} (φ : cform Sg n) : cform Sg (S n)
    := csubst φ (fun x => tvar (fin_incl x)).

  (** The innermost variable replaced by [t]. *)
  Definition cform_inst {n : nat} (φ : cform Sg (S n)) (t : term Sg n) : cform Sg n
    := csubst φ (inst_sub t).

  Example csubst_cor {m n : nat} (φ ψ : cform Sg m) (σ : Fin m -> term Sg n)
    : csubst (cor φ ψ) σ = cor (csubst φ σ) (csubst ψ σ) := idpath.

  Example cshift_cbot {n : nat} : cshift (cbot : cform Sg n) = cbot := idpath.

  Example cform_inst_ceq_var0 {n : nat} (t : term Sg n)
    : cform_inst (ceq (tvar var0) (tvar var0)) t = ceq t t := idpath.

  Lemma csubst_cconj {m n k : nat} (φs : Fin k -> cform Sg m) (σ : Fin m -> term Sg n)
    : csubst (cconj k φs) σ = cconj k (fun i => csubst (φs i) σ).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (ap (fun z => cand z _) (IH _)).
  Qed.

  Lemma csubst_ceqs {m n k : nat} (s t : Fin k -> term Sg m) (σ : Fin m -> term Sg n)
    : csubst (ceqs s t) σ = ceqs (fun i => subst (s i) σ) (fun i => subst (t i) σ).
  Proof. exact (csubst_cconj _ σ). Qed.

  (** * 3. The substitution laws *)

  Context `{Funext}.

  Lemma csubst_ext {m : nat} (φ : cform Sg m) {n : nat} (σ σ' : Fin m -> term Sg n)
    (h : forall x, σ x = σ' x) : csubst φ σ = csubst φ σ'.
  Proof.
    revert n σ σ' h.
    induction φ as [m | m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IH];
      intros n σ σ' h; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ceq (subst_ext _ _ _ h) (subst_ext _ _ _ h)).
    - exact (ap (catom P) (path_forall _ _ (fun i => subst_ext _ _ _ h))).
    - exact (ap011 cand (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap011 cor (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap cex (IH _ _ _ (lift_sub_ext 1 σ σ' h))).
  Qed.

  Theorem csubst_var {n : nat} (φ : cform Sg n) : csubst φ tvar = φ.
  Proof.
    induction φ as [n | n | n s t | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IH]; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ceq (subst_var _) (subst_var _)).
    - exact (ap (catom P) (path_forall _ _ (fun i => subst_var _))).
    - exact (ap011 cand IHφ IHψ).
    - exact (ap011 cor IHφ IHψ).
    - exact (ap cex (csubst_ext _ _ _ (lift_sub_var 1) @ IH)).
  Qed.

  Theorem csubst_csubst {l : nat} (φ : cform Sg l) {m n : nat} (σ : Fin l -> term Sg m)
    (τ : Fin m -> term Sg n) : csubst (csubst φ σ) τ = csubst φ (fun x => subst (σ x) τ).
  Proof.
    revert m n σ τ.
    induction φ as [l | l | l s t | l P ts | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ | l φ IH];
      intros m n σ τ; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ceq (subst_subst _ _ _) (subst_subst _ _ _)).
    - exact (ap (catom P) (path_forall _ _ (fun i => subst_subst _ _ _))).
    - exact (ap011 cand (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap011 cor (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap cex (IH _ _ _ _ @ csubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
  Qed.

  Lemma cform_inst_cshift {n : nat} (φ : cform Sg n) (t : term Sg n) : cform_inst (cshift φ) t = φ.
  Proof.
    refine (csubst_csubst _ _ _ @ _). exact (csubst_var φ).
  Qed.

  (** Weakening commutes with substitution: [(↑φ)[σ⁺] = ↑(φ[σ])]. *)
  Lemma csubst_cshift {m n : nat} (φ : cform Sg m) (σ : Fin m -> term Sg n)
    : csubst (cshift φ) (lift_sub 1 σ) = cshift (csubst φ σ).
  Proof.
    refine (csubst_csubst _ _ _ @ csubst_ext _ _ _ _ @ (csubst_csubst _ _ _)^).
    intro x. exact (rename_as_subst _ _).
  Qed.

End CoherentSubst.

Arguments csubst {Sg m} φ {n} σ.

(** * 4. Regular formulas as coherent ones *)

Fixpoint cform_of_rform {Sg : FolSig} {n : nat} (φ : rform Sg n) : cform Sg n
  := match φ with
     | @rtop _ _ => ctop
     | @req _ _ s t => ceq s t
     | @ratom _ _ P ts => catom P ts
     | @rand _ _ φ ψ => cand (cform_of_rform φ) (cform_of_rform ψ)
     | @rex _ _ φ => cex (cform_of_rform φ)
     end.

Example cform_of_rel_regular
  : cform_of_rform rel_regular
    = cex (cand (catom (Sg := rel_sig) tt
                   (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end))
                (ceq (tvar var0) (tvar var1)))
  := idpath.

Section OfRegular.

  Context {Sg : FolSig}.

  Lemma cform_of_rform_rsubst {m : nat} (φ : rform Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : cform_of_rform (rsubst φ σ) = csubst (cform_of_rform φ) σ.
  Proof.
    revert n σ.
    induction φ as [m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IH]; intros n σ; cbn.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (ap011 cand (IHφ _ _) (IHψ _ _)).
    - exact (ap cex (IH _ _)).
  Qed.

  Lemma cform_of_rform_rshift {n : nat} (φ : rform Sg n)
    : cform_of_rform (rshift φ) = cshift (cform_of_rform φ).
  Proof. exact (cform_of_rform_rsubst φ _). Qed.

  Lemma cform_of_rform_rconj {n k : nat} (φs : Fin k -> rform Sg n)
    : cform_of_rform (rconj k φs) = cconj k (fun i => cform_of_rform (φs i)).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (ap (fun z => cand z _) (IH _)).
  Qed.

  Lemma cform_of_rform_reqs {n k : nat} (s t : Fin k -> term Sg n)
    : cform_of_rform (reqs s t) = ceqs s t.
  Proof. exact (cform_of_rform_rconj _). Qed.

End OfRegular.
