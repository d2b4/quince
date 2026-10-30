(** Natural deduction for first-order logic, intuitionistic and
    classical, and its structural properties. A derivation [nd m Γ φ]
    of [φ] from the list of hypotheses [Γ], in scope [n], uses the
    introduction and elimination rules of each connective and
    quantifier; in the classical mode [clas] Peirce's law is an axiom.
    The quantifier rules work on scoped de Bruijn formulas: [∀]
    introduction proves [φ] from the weakened hypotheses [↑Γ], in which
    index 0 is a fresh individual, and [∃] elimination proves [↑ψ] from
    [φ] and [↑Γ].

    Derivations are closed under weakening along inclusion of
    hypotheses and under substitution of terms, cut is a derived rule,
    every intuitionistic derivation is a classical one, and the
    classical mode eliminates double negation.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2: the rules are Definition 90 (p. 37)
    and Definition 91 (p. 38), the quantifier rules as on p. 5;
    weakening and substitution are Lemma 3 (p. 5). One inductive with a
    mode replaces their two.

    Contents:
    1. The rules
    2. Weakening
    3. Substitution
    4. Cut and the classical mode

    Layer: Logic.
    Dependencies: Logic Syntax; TypeTheory Binding, Substitution;
    Hierarchy FinSets, List, ListLength; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax.

Local Open Scope list_scope.

(** * 1. The rules *)

(** Membership at the head and in the tail, with the list given by the
    type, so that a derivation's hypotheses are found by unification. *)
Definition inlist_here {A : Type} (a : A) (l : list A) : InList a (a :: l) := inl idpath.

Definition inlist_there {A : Type} (b : A) {a : A} {l : list A} (i : InList a l)
  : InList a (b :: l)
  := inr i.

Inductive ndmode := intu | clas.

Inductive nd {Sg : FolSig} (m : ndmode) : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| nd_ax {n} {Γ : list (form Sg n)} {φ} : InList φ Γ -> nd m Γ φ
| nd_impI {n} {Γ : list (form Sg n)} {φ ψ} : nd m (φ :: Γ) ψ -> nd m Γ (fimp φ ψ)
| nd_impE {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ (fimp φ ψ) -> nd m Γ φ -> nd m Γ ψ
| nd_botE {n} {Γ : list (form Sg n)} {φ} : nd m Γ fbot -> nd m Γ φ
| nd_andI {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ φ -> nd m Γ ψ -> nd m Γ (fand φ ψ)
| nd_andE1 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ (fand φ ψ) -> nd m Γ φ
| nd_andE2 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ (fand φ ψ) -> nd m Γ ψ
| nd_orI1 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ φ -> nd m Γ (forr φ ψ)
| nd_orI2 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ ψ -> nd m Γ (forr φ ψ)
| nd_orE {n} {Γ : list (form Sg n)} {φ ψ χ}
  : nd m Γ (forr φ ψ) -> nd m (φ :: Γ) χ -> nd m (ψ :: Γ) χ -> nd m Γ χ
| nd_allI {n} {Γ : list (form Sg n)} {φ} : nd m (ctx_shift Γ) φ -> nd m Γ (fall φ)
| nd_allE {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nd m Γ (fall φ) -> nd m Γ (finst φ t)
| nd_exI {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nd m Γ (finst φ t) -> nd m Γ (fex φ)
| nd_exE {n} {Γ : list (form Sg n)} {φ ψ}
  : nd m Γ (fex φ) -> nd m (φ :: ctx_shift Γ) (fshift ψ) -> nd m Γ ψ
| nd_peirce {n} {Γ : list (form Sg n)} (φ ψ : form Sg n)
  : m = clas -> nd m Γ (fimp (fimp (fimp φ ψ) φ) φ).

Arguments nd_ax {Sg m n Γ φ} _.
Arguments nd_impI {Sg m n Γ φ ψ} _.
Arguments nd_impE {Sg m n Γ φ ψ} _ _.
Arguments nd_botE {Sg m n Γ φ} _.
Arguments nd_andI {Sg m n Γ φ ψ} _ _.
Arguments nd_andE1 {Sg m n Γ φ ψ} _.
Arguments nd_andE2 {Sg m n Γ φ ψ} _.
Arguments nd_orI1 {Sg m n Γ φ ψ} _.
Arguments nd_orI2 {Sg m n Γ φ ψ} _.
Arguments nd_orE {Sg m n Γ φ ψ χ} _ _ _.
Arguments nd_allI {Sg m n Γ φ} _.
Arguments nd_allE {Sg m n Γ φ} t _.
Arguments nd_exI {Sg m n Γ φ} t _.
Arguments nd_exE {Sg m n Γ φ ψ} _ _.
Arguments nd_peirce {Sg m n Γ} φ ψ _.

(** [∀x. ∃y. R x y] implies itself. *)
Example nd_rel_total_self (m : ndmode) : nd m nil (fimp rel_total rel_total).
Proof.
  apply nd_impI, nd_ax. exact (inl idpath).
Defined. (* data: a derivation *)

Definition ctx_incl {Sg : FolSig} {n : nat} (Γ Δ : list (form Sg n)) : Type
  := forall φ, InList φ Γ -> InList φ Δ.

(** * 2. Weakening *)

Section Weakening.

  Context {Sg : FolSig}.

  Lemma ctx_incl_cons {n : nat} (φ : form Sg n) {Γ Δ : list (form Sg n)}
    (h : ctx_incl Γ Δ) : ctx_incl (φ :: Γ) (φ :: Δ).
  Proof.
    intros ψ [p | i].
    - exact (inl p).
    - exact (inr (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_tl {n : nat} (φ : form Sg n) (Γ : list (form Sg n)) : ctx_incl Γ (φ :: Γ).
  Proof.
    intros ψ i. exact (inr i).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_shift {n : nat} {Γ Δ : list (form Sg n)} (h : ctx_incl Γ Δ)
    : ctx_incl (ctx_shift Γ) (ctx_shift Δ).
  Proof.
    intros ψ i.
    destruct (inlist_map' fshift Γ ψ i) as [φ [p j]].
    destruct p. exact (inlist_map fshift Δ φ (h φ j)).
  Defined. (* data: membership is proof-relevant *)

  Theorem nd_weaken (m : ndmode) {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd m Γ φ) : forall Δ, ctx_incl Γ Δ -> nd m Δ φ.
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p]; intros Δ h.
    - exact (nd_ax (h φ i)).
    - exact (nd_impI (IH _ (ctx_incl_cons φ h))).
    - exact (nd_impE (IH1 Δ h) (IH2 Δ h)).
    - exact (nd_botE (IH Δ h)).
    - exact (nd_andI (IH1 Δ h) (IH2 Δ h)).
    - exact (nd_andE1 (IH Δ h)).
    - exact (nd_andE2 (IH Δ h)).
    - exact (nd_orI1 (IH Δ h)).
    - exact (nd_orI2 (IH Δ h)).
    - exact (nd_orE (IH1 Δ h) (IH2 _ (ctx_incl_cons φ h)) (IH3 _ (ctx_incl_cons ψ h))).
    - exact (nd_allI (IH _ (ctx_incl_shift h))).
    - exact (nd_allE t (IH Δ h)).
    - exact (nd_exI t (IH Δ h)).
    - exact (nd_exE (IH1 Δ h) (IH2 _ (ctx_incl_cons φ (ctx_incl_shift h)))).
    - exact (nd_peirce φ ψ p).
  Defined. (* data: a derivation is data, and the weakened one is the result *)

End Weakening.

(** * 3. Substitution *)

Section NdSubst.

  Context `{Funext} {Sg : FolSig} (m : ndmode).

  Definition ctx_subst {n n' : nat} (Γ : list (form Sg n)) (σ : Fin n -> term Sg n')
    : list (form Sg n')
    := list_map (fun ψ => fsubst ψ σ) Γ.

  Theorem nd_subst {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd m Γ φ)
    : forall {n'} (σ : Fin n -> term Sg n'), nd m (ctx_subst Γ σ) (fsubst φ σ).
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p]; intros n' σ; cbn.
    - exact (nd_ax (inlist_map _ Γ φ i)).
    - exact (nd_impI (IH _ σ)).
    - exact (nd_impE (IH1 _ σ) (IH2 _ σ)).
    - exact (nd_botE (IH _ σ)).
    - exact (nd_andI (IH1 _ σ) (IH2 _ σ)).
    - exact (nd_andE1 (IH _ σ)).
    - exact (nd_andE2 (IH _ σ)).
    - exact (nd_orI1 (IH _ σ)).
    - exact (nd_orI2 (IH _ σ)).
    - exact (nd_orE (IH1 _ σ) (IH2 _ σ) (IH3 _ σ)).
    - apply nd_allI. exact (transport (fun Δ => nd m Δ _) (ctx_shift_fsubst Γ σ) (IH _ _)).
    - refine (transport (nd m _) (fsubst_finst φ t σ)^ _).
      exact (nd_allE (subst t σ) (IH _ σ)).
    - apply (nd_exI (subst t σ)).
      exact (transport (nd m _) (fsubst_finst φ t σ) (IH _ σ)).
    - apply (nd_exE (IH1 _ σ)).
      refine (transport (fun Δ => nd m (_ :: Δ) _) (ctx_shift_fsubst Γ σ) _).
      exact (transport (nd m _) (fsubst_fshift ψ σ) (IH2 _ (lift_sub 1 σ))).
    - exact (nd_peirce _ _ p).
  Defined. (* data: a derivation is data, and the substituted one is the result *)

End NdSubst.

(** * 4. Cut and the classical mode *)

Section Cut.

  Context {Sg : FolSig}.

  Theorem nd_cut (m : ndmode) {n : nat} {Γ : list (form Sg n)} {φ ψ : form Sg n}
    (d : nd m Γ φ) (e : nd m (φ :: Γ) ψ) : nd m Γ ψ.
  Proof.
    exact (nd_impE (nd_impI e) d).
  Defined. (* data: the derivation is the result *)

  Theorem nd_intu_clas {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd intu Γ φ) : nd clas Γ φ.
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p].
    - exact (nd_ax i).
    - exact (nd_impI IH).
    - exact (nd_impE IH1 IH2).
    - exact (nd_botE IH).
    - exact (nd_andI IH1 IH2).
    - exact (nd_andE1 IH).
    - exact (nd_andE2 IH).
    - exact (nd_orI1 IH).
    - exact (nd_orI2 IH).
    - exact (nd_orE IH1 IH2 IH3).
    - exact (nd_allI IH).
    - exact (nd_allE t IH).
    - exact (nd_exI t IH).
    - exact (nd_exE IH1 IH2).
    - exact (nd_peirce φ ψ idpath).
  Defined. (* data: the classical derivation is the result *)

  (** Peirce's law at [⊥] eliminates double negation. *)
  Theorem nd_dne {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd clas Γ (fneg (fneg φ))) : nd clas Γ φ.
  Proof.
    refine (nd_impE (nd_peirce φ fbot idpath) (nd_impI _)).
    apply nd_botE.
    refine (nd_impE (nd_weaken clas d _ (ctx_incl_tl _ Γ)) (nd_ax _)).
    exact (inl idpath).
  Defined. (* data: the derivation is the result *)

End Cut.

(** The double negation of excluded middle for [∀x. ∃y. R x y] holds
    in either mode; classically, excluded middle follows. *)
Example nd_rel_total_nnlem (m : ndmode)
  : nd m nil (fneg (fneg (forr rel_total (fneg rel_total)))).
Proof.
  apply nd_impI. refine (nd_impE (nd_ax _) _); [exact (inl idpath) |].
  apply nd_orI2, nd_impI. refine (nd_impE (nd_ax _) _); [exact (inr (inl idpath)) |].
  apply nd_orI1, nd_ax. exact (inl idpath).
Defined. (* data: a derivation *)

Example nd_rel_total_lem : nd clas nil (forr rel_total (fneg rel_total))
  := nd_dne (nd_rel_total_nnlem clas).
