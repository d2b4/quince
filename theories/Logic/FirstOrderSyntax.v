(** First-order formulas over a signature, well scoped by their number
    of free variables, and their substitution laws. A first-order
    formula in scope [n] is a coherent one ([Logic/CoherentSyntax]) or
    an implication or a universal: [⊤], [⊥], an equation between terms,
    an atom, a conjunction, a disjunction, an implication, or an
    existential or a universal over a formula in scope [n + 1]. The
    finite conjunction [foconj] and the equations [foeqs] between two
    tuples of terms are those of [cconj] and [ceqs].

    Substitution [fosubst] is [csubst] with two more cases, [∀] lifting
    the substitution past its bound variable as [∃] does; its laws, the
    same as [csubst]'s, are proved again for this inductive. Each
    coherent formula is a first-order one ([foform_of_cform]), and the
    inclusion commutes with substitution ([foform_of_cform_csubst]),
    with weakening and with the equations [ceqs].

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.1, Fig. 4.1 (p. 225): first-order
    predicate logic has [=, ∧, ⊤, ∨, ⊥, ⊃, ∃, ∀], in a many-sorted
    language with named variables; here it is single-sorted, as
    [Logic/Syntax] is, and the scope is an index of the type.

    Contents:
    1. First-order formulas
    2. Substitution, weakening and instantiation
    3. The substitution laws
    4. Coherent formulas as first-order ones

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, CoherentSyntax; TypeTheory
    Binding, Substitution; Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax CoherentSyntax.

(** * 1. First-order formulas *)

Inductive foform (Sg : FolSig) : nat -> Type :=
| fotop {n : nat} : foform Sg n
| fobot {n : nat} : foform Sg n
| foeq {n : nat} : term Sg n -> term Sg n -> foform Sg n
| foatom {n : nat} (P : fol_pred Sg) : (Fin (fol_pred_arity P) -> term Sg n) -> foform Sg n
| foand {n : nat} : foform Sg n -> foform Sg n -> foform Sg n
| foor {n : nat} : foform Sg n -> foform Sg n -> foform Sg n
| foimp {n : nat} : foform Sg n -> foform Sg n -> foform Sg n
| foex {n : nat} : foform Sg (S n) -> foform Sg n
| foall {n : nat} : foform Sg (S n) -> foform Sg n.

Arguments fotop {Sg n}.
Arguments fobot {Sg n}.
Arguments foeq {Sg n} s t.
Arguments foatom {Sg n} P ts.
Arguments foand {Sg n} φ ψ.
Arguments foor {Sg n} φ ψ.
Arguments foimp {Sg n} φ ψ.
Arguments foex {Sg n} φ.
Arguments foall {Sg n} φ.

(** The conjunction of a family over [Fin k], [⊤] when [k = 0]. *)
Fixpoint foconj {Sg : FolSig} {n : nat} (k : nat) : (Fin k -> foform Sg n) -> foform Sg n
  := match k with
     | 0%nat => fun _ => fotop
     | S k => fun φs => foand (foconj k (fun i => φs (inl i))) (φs (inr tt))
     end.

(** Two tuples of terms equal componentwise. *)
Definition foeqs {Sg : FolSig} {n k : nat} (s t : Fin k -> term Sg n) : foform Sg n
  := foconj k (fun i => foeq (s i) (t i)).

Example foeqs_one {Sg : FolSig} {n : nat} (s t : Fin 1 -> term Sg n)
  : foeqs s t = foand fotop (foeq (s (inr tt)) (t (inr tt)))
  := idpath.

(** The relation signature of [Logic/Syntax]: [∀y. R(x, y) → R(y, x)]. *)
Example rel_first_order : foform rel_sig 1
  := foall (foimp
              (foatom (Sg := rel_sig) tt
                 (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end))
              (foatom (Sg := rel_sig) tt
                 (fun i => match i with inl _ => tvar var0 | inr _ => tvar var1 end))).

(** * 2. Substitution, weakening and instantiation *)

Section FirstOrderSubst.

  Context {Sg : FolSig}.

  Fixpoint fosubst {m : nat} (φ : foform Sg m)
    : forall {n : nat}, (Fin m -> term Sg n) -> foform Sg n
    := match φ with
       | @fotop _ _ => fun n σ => fotop
       | @fobot _ _ => fun n σ => fobot
       | @foeq _ _ s t => fun n σ => foeq (subst s σ) (subst t σ)
       | @foatom _ _ P ts => fun n σ => foatom P (fun i => subst (ts i) σ)
       | @foand _ _ φ ψ => fun n σ => foand (fosubst φ σ) (fosubst ψ σ)
       | @foor _ _ φ ψ => fun n σ => foor (fosubst φ σ) (fosubst ψ σ)
       | @foimp _ _ φ ψ => fun n σ => foimp (fosubst φ σ) (fosubst ψ σ)
       | @foex _ _ φ => fun n σ => foex (fosubst φ (lift_sub 1 σ))
       | @foall _ _ φ => fun n σ => foall (fosubst φ (lift_sub 1 σ))
       end.

  Arguments fosubst {m} φ {n} σ.

  (** Weakening into a scope with one more variable, the new index 0. *)
  Definition foshift {n : nat} (φ : foform Sg n) : foform Sg (S n)
    := fosubst φ (fun x => tvar (fin_incl x)).

  (** The innermost variable replaced by [t]. *)
  Definition foform_inst {n : nat} (φ : foform Sg (S n)) (t : term Sg n) : foform Sg n
    := fosubst φ (inst_sub t).

  Example fosubst_foimp {m n : nat} (φ ψ : foform Sg m) (σ : Fin m -> term Sg n)
    : fosubst (foimp φ ψ) σ = foimp (fosubst φ σ) (fosubst ψ σ) := idpath.

  Example foshift_foimp {n : nat} (φ ψ : foform Sg n)
    : foshift (foimp φ ψ) = foimp (foshift φ) (foshift ψ) := idpath.

  Example foform_inst_foeq_var0 {n : nat} (t : term Sg n)
    : foform_inst (foeq (tvar var0) (tvar var0)) t = foeq t t := idpath.

  Lemma fosubst_foconj {m n k : nat} (φs : Fin k -> foform Sg m) (σ : Fin m -> term Sg n)
    : fosubst (foconj k φs) σ = foconj k (fun i => fosubst (φs i) σ).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (ap (fun z => foand z _) (IH _)).
  Qed.

  Lemma fosubst_foeqs {m n k : nat} (s t : Fin k -> term Sg m) (σ : Fin m -> term Sg n)
    : fosubst (foeqs s t) σ = foeqs (fun i => subst (s i) σ) (fun i => subst (t i) σ).
  Proof. exact (fosubst_foconj _ σ). Qed.

  (** * 3. The substitution laws *)

  Context `{Funext}.

  Lemma fosubst_ext {m : nat} (φ : foform Sg m) {n : nat} (σ σ' : Fin m -> term Sg n)
    (h : forall x, σ x = σ' x) : fosubst φ σ = fosubst φ σ'.
  Proof.
    revert n σ σ' h.
    induction φ as [m | m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                    | m φ IHφ ψ IHψ | m φ IH | m φ IH];
      intros n σ σ' h; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 foeq (subst_ext _ _ _ h) (subst_ext _ _ _ h)).
    - exact (ap (foatom P) (path_forall _ _ (fun i => subst_ext _ _ _ h))).
    - exact (ap011 foand (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap011 foor (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap011 foimp (IHφ _ _ _ h) (IHψ _ _ _ h)).
    - exact (ap foex (IH _ _ _ (lift_sub_ext 1 σ σ' h))).
    - exact (ap foall (IH _ _ _ (lift_sub_ext 1 σ σ' h))).
  Qed.

  Theorem fosubst_var {n : nat} (φ : foform Sg n) : fosubst φ tvar = φ.
  Proof.
    induction φ as [n | n | n s t | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                    | n φ IHφ ψ IHψ | n φ IH | n φ IH]; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 foeq (subst_var _) (subst_var _)).
    - exact (ap (foatom P) (path_forall _ _ (fun i => subst_var _))).
    - exact (ap011 foand IHφ IHψ).
    - exact (ap011 foor IHφ IHψ).
    - exact (ap011 foimp IHφ IHψ).
    - exact (ap foex (fosubst_ext _ _ _ (lift_sub_var 1) @ IH)).
    - exact (ap foall (fosubst_ext _ _ _ (lift_sub_var 1) @ IH)).
  Qed.

  Theorem fosubst_fosubst {l : nat} (φ : foform Sg l) {m n : nat} (σ : Fin l -> term Sg m)
    (τ : Fin m -> term Sg n) : fosubst (fosubst φ σ) τ = fosubst φ (fun x => subst (σ x) τ).
  Proof.
    revert m n σ τ.
    induction φ as [l | l | l s t | l P ts | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ
                    | l φ IHφ ψ IHψ | l φ IH | l φ IH];
      intros m n σ τ; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 foeq (subst_subst _ _ _) (subst_subst _ _ _)).
    - exact (ap (foatom P) (path_forall _ _ (fun i => subst_subst _ _ _))).
    - exact (ap011 foand (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap011 foor (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap011 foimp (IHφ _ _ _ _) (IHψ _ _ _ _)).
    - exact (ap foex (IH _ _ _ _ @ fosubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
    - exact (ap foall (IH _ _ _ _ @ fosubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
  Qed.

  Lemma foform_inst_foshift {n : nat} (φ : foform Sg n) (t : term Sg n)
    : foform_inst (foshift φ) t = φ.
  Proof.
    refine (fosubst_fosubst _ _ _ @ _). exact (fosubst_var φ).
  Qed.

  (** Weakening commutes with substitution: [(↑φ)[σ⁺] = ↑(φ[σ])]. *)
  Lemma fosubst_foshift {m n : nat} (φ : foform Sg m) (σ : Fin m -> term Sg n)
    : fosubst (foshift φ) (lift_sub 1 σ) = foshift (fosubst φ σ).
  Proof.
    refine (fosubst_fosubst _ _ _ @ fosubst_ext _ _ _ _ @ (fosubst_fosubst _ _ _)^).
    intro x. exact (rename_as_subst _ _).
  Qed.

End FirstOrderSubst.

Arguments fosubst {Sg m} φ {n} σ.

(** * 4. Coherent formulas as first-order ones *)

Fixpoint foform_of_cform {Sg : FolSig} {n : nat} (φ : cform Sg n) : foform Sg n
  := match φ with
     | @ctop _ _ => fotop
     | @cbot _ _ => fobot
     | @ceq _ _ s t => foeq s t
     | @catom _ _ P ts => foatom P ts
     | @cand _ _ φ ψ => foand (foform_of_cform φ) (foform_of_cform ψ)
     | @cor _ _ φ ψ => foor (foform_of_cform φ) (foform_of_cform ψ)
     | @cex _ _ φ => foex (foform_of_cform φ)
     end.

Example foform_of_rel_coherent
  : foform_of_cform rel_coherent
    = foor (foatom (Sg := rel_sig) tt (fun _ => tvar var0))
           (foex (foatom (Sg := rel_sig) tt
                    (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end)))
  := idpath.

Section OfCoherent.

  Context {Sg : FolSig}.

  Lemma foform_of_cform_csubst {m : nat} (φ : cform Sg m) {n : nat}
    (σ : Fin m -> term Sg n)
    : foform_of_cform (csubst φ σ) = fosubst (foform_of_cform φ) σ.
  Proof.
    revert n σ.
    induction φ as [m | m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IH];
      intros n σ; cbn.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (ap011 foand (IHφ _ _) (IHψ _ _)).
    - exact (ap011 foor (IHφ _ _) (IHψ _ _)).
    - exact (ap foex (IH _ _)).
  Qed.

  Lemma foform_of_cform_cshift {n : nat} (φ : cform Sg n)
    : foform_of_cform (cshift φ) = foshift (foform_of_cform φ).
  Proof. exact (foform_of_cform_csubst φ _). Qed.

  Lemma foform_of_cform_cconj {n k : nat} (φs : Fin k -> cform Sg n)
    : foform_of_cform (cconj k φs) = foconj k (fun i => foform_of_cform (φs i)).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (ap (fun z => foand z _) (IH _)).
  Qed.

  Lemma foform_of_cform_ceqs {n k : nat} (s t : Fin k -> term Sg n)
    : foform_of_cform (ceqs s t) = foeqs s t.
  Proof. exact (foform_of_cform_cconj _). Qed.

End OfCoherent.
