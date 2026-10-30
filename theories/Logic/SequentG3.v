(** The intuitionistic sequent calculus G3 for first-order logic, with
    identity derived and every sequent derivation read as a natural
    deduction. A derivation [g3i Γ φ] of the sequent [Γ ⇒ φ] has right
    rules, which build the conclusion, and left rules, which take apart
    a hypothesis of [Γ] and keep it in the premises; identity is
    restricted to atoms, and there is no cut.

    Identity at every formula is admissible, by induction on the
    formula (the global form of the local expansions). Each sequent
    derivation gives a natural deduction of the same conclusion from
    the same hypotheses: a right rule is the introduction rule, and a
    left rule is the elimination rule followed by a cut. The converse,
    from natural deduction to G3, needs cut admissibility in G3 and is
    the next node's.

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), the summary of rules on p. L9.9 (left rules keep the
    principal formula; [⊤] is [⊥ → ⊥] here), and "Lecture notes on cut
    elimination", Lecture 10 (5 October 2017), section 5, Theorem 4
    (identity, p. L10.9). Those notes are propositional; the quantifier
    rules follow the same pattern over the scoped de Bruijn formulas of
    [Logic/Syntax], [∀R] and [∃L] with the weakened hypotheses as in
    natural deduction (Forster, Kirst and Wehr, arXiv 2006.04399v2,
    p. 5).

    Contents:
    1. The rules
    2. Identity
    3. From G3 to natural deduction

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List, ListLength; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction.

Local Open Scope list_scope.

(** * 1. The rules *)

Inductive g3i {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| g3_ax {n} {Γ : list (form Sg n)} P ts : InList (fatom P ts) Γ -> g3i Γ (fatom P ts)
| g3_botL {n} {Γ : list (form Sg n)} {χ} : InList fbot Γ -> g3i Γ χ
| g3_andR {n} {Γ : list (form Sg n)} {φ ψ} : g3i Γ φ -> g3i Γ ψ -> g3i Γ (fand φ ψ)
| g3_andL {n} {Γ : list (form Sg n)} {φ ψ χ}
  : InList (fand φ ψ) Γ -> g3i (φ :: ψ :: Γ) χ -> g3i Γ χ
| g3_orR1 {n} {Γ : list (form Sg n)} {φ ψ} : g3i Γ φ -> g3i Γ (forr φ ψ)
| g3_orR2 {n} {Γ : list (form Sg n)} {φ ψ} : g3i Γ ψ -> g3i Γ (forr φ ψ)
| g3_orL {n} {Γ : list (form Sg n)} {φ ψ χ}
  : InList (forr φ ψ) Γ -> g3i (φ :: Γ) χ -> g3i (ψ :: Γ) χ -> g3i Γ χ
| g3_impR {n} {Γ : list (form Sg n)} {φ ψ} : g3i (φ :: Γ) ψ -> g3i Γ (fimp φ ψ)
| g3_impL {n} {Γ : list (form Sg n)} {φ ψ χ}
  : InList (fimp φ ψ) Γ -> g3i Γ φ -> g3i (ψ :: Γ) χ -> g3i Γ χ
| g3_allR {n} {Γ : list (form Sg n)} {φ} : g3i (ctx_shift Γ) φ -> g3i Γ (fall φ)
| g3_allL {n} {Γ : list (form Sg n)} {φ χ} (t : term Sg n)
  : InList (fall φ) Γ -> g3i (finst φ t :: Γ) χ -> g3i Γ χ
| g3_exR {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : g3i Γ (finst φ t) -> g3i Γ (fex φ)
| g3_exL {n} {Γ : list (form Sg n)} {φ χ}
  : InList (fex φ) Γ -> g3i (φ :: ctx_shift Γ) (fshift χ) -> g3i Γ χ.

Arguments g3_ax {Sg n Γ} P ts _.
Arguments g3_botL {Sg n Γ χ} _.
Arguments g3_andR {Sg n Γ φ ψ} _ _.
Arguments g3_andL {Sg n Γ φ ψ χ} _ _.
Arguments g3_orR1 {Sg n Γ φ ψ} _.
Arguments g3_orR2 {Sg n Γ φ ψ} _.
Arguments g3_orL {Sg n Γ φ ψ χ} _ _ _.
Arguments g3_impR {Sg n Γ φ ψ} _.
Arguments g3_impL {Sg n Γ φ ψ χ} _ _ _.
Arguments g3_allR {Sg n Γ φ} _.
Arguments g3_allL {Sg n Γ φ χ} t _ _.
Arguments g3_exR {Sg n Γ φ} t _.
Arguments g3_exL {Sg n Γ φ χ} _ _.

(** [R x y ∧ R y x ⇒ R y x ∧ R x y], by [∧L], [∧R] and two atomic
    identities. *)
Example g3i_and_swap
  : g3i (fand (rel_atom (n := 2) var1 var0) (rel_atom var0 var1) :: nil)
      (fand (rel_atom var0 var1) (rel_atom var1 var0)).
Proof.
  refine (g3_andL _ (g3_andR _ _)); [exact (inl idpath) | |].
  - apply g3_ax. exact (inr (inl idpath)).
  - apply g3_ax. exact (inl idpath).
Defined. (* data: a derivation *)

(** * 2. Identity *)

Section Identity.

  Context `{Funext} {Sg : FolSig}.

  Theorem g3i_id {n : nat} (φ : form Sg n)
    : forall (Γ : list (form Sg n)), InList φ Γ -> g3i Γ φ.
  Proof.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intros Γ h.
    - exact (g3_botL h).
    - exact (g3_ax P ts h).
    - apply g3_impR.
      exact (g3_impL (inlist_there φ h) (IHφ _ (inlist_here _ _)) (IHψ _ (inlist_here _ _))).
    - exact (g3_andL h (g3_andR (IHφ _ (inlist_here _ _)) (IHψ _ (inlist_there φ (inlist_here _ _))))).
    - exact (g3_orL h (g3_orR1 (IHφ _ (inlist_here _ _))) (g3_orR2 (IHψ _ (inlist_here _ _)))).
    - apply g3_allR.
      refine (g3_allL (tvar var0) (inlist_map fshift Γ (fall φ) h) _).
      apply IH. exact (inl (finst_lift_fshift φ)).
    - refine (g3_exL h _). apply (g3_exR (tvar var0)).
      exact (transport (g3i _) (finst_lift_fshift φ)^ (IH _ (inlist_here _ _))).
  Defined. (* data: the derivation is the result *)

End Identity.

(** * 3. From G3 to natural deduction *)

Section G3Nd.

  Context {Sg : FolSig}.

  Theorem g3i_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : g3i Γ φ)
    : nd intu Γ φ.
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH].
    - exact (nd_ax i).
    - exact (nd_botE (nd_ax i)).
    - exact (nd_andI IH1 IH2).
    - refine (nd_cut intu (nd_andE2 (nd_ax i)) (nd_cut intu (nd_andE1 (nd_ax _)) IH)).
      exact (inr i).
    - exact (nd_orI1 IH).
    - exact (nd_orI2 IH).
    - exact (nd_orE (nd_ax i) IH1 IH2).
    - exact (nd_impI IH).
    - exact (nd_cut intu (nd_impE (nd_ax i) IH1) IH2).
    - exact (nd_allI IH).
    - exact (nd_cut intu (nd_allE t (nd_ax i)) IH).
    - exact (nd_exI t IH).
    - exact (nd_exE (nd_ax i) IH).
  Defined. (* data: the natural deduction is the result *)

End G3Nd.

(** Identity at [∀x. ∃y. R x y], read as a natural deduction. *)
Example g3i_nd_rel_total `{Funext}
  : nd intu (rel_total :: nil) rel_total
  := g3i_nd (g3i_id rel_total _ (inlist_here _ _)).
