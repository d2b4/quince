(** The classical sequent calculus G3 for first-order logic, with
    multiple succedents: its rules, weakening on both sides,
    substitution of terms, and identity at every formula. A derivation
    [g3c Γ Δ] of the sequent [Γ ⇒ Δ] reads as: some formula of [Δ]
    follows from [Γ]. Every rule keeps its principal formula, on the
    left and on the right, so a sequent may hedge between several
    conclusions; this alone makes the calculus classical, and excluded
    middle at an atom has a cut-free derivation. Cut is admissible in
    [Logic/ClassicalCut], and [Logic/ClassicalNd] shows the calculus
    equivalent to classical natural deduction.

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), section 5 (p. L9.10): multiple succedents, persistent on both
    sides of every rule, with the derivation of excluded middle. The
    rules are written out after Lecture 9's intuitionistic ones
    ([Logic/SequentG3]), with identity at atoms; weakening, substitution
    and identity are this file's.

    Contents:
    1. The rules
    2. Weakening and substitution
    3. Identity

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, CutAdmissible;
    TypeTheory Binding, Substitution; Hierarchy FinSets, List,
    ListLength; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction CutAdmissible.

Local Open Scope list_scope.

(** * 1. The rules *)

Inductive g3c {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> list (form Sg n) -> Type :=
| g3c_ax {n} {Γ Δ : list (form Sg n)} P ts
  : InList (fatom P ts) Γ -> InList (fatom P ts) Δ -> g3c Γ Δ
| g3c_botL {n} {Γ Δ : list (form Sg n)} : InList fbot Γ -> g3c Γ Δ
| g3c_andR {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fand φ ψ) Δ -> g3c Γ (φ :: Δ) -> g3c Γ (ψ :: Δ) -> g3c Γ Δ
| g3c_andL {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fand φ ψ) Γ -> g3c (φ :: ψ :: Γ) Δ -> g3c Γ Δ
| g3c_orR1 {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (forr φ ψ) Δ -> g3c Γ (φ :: Δ) -> g3c Γ Δ
| g3c_orR2 {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (forr φ ψ) Δ -> g3c Γ (ψ :: Δ) -> g3c Γ Δ
| g3c_orL {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (forr φ ψ) Γ -> g3c (φ :: Γ) Δ -> g3c (ψ :: Γ) Δ -> g3c Γ Δ
| g3c_impR {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fimp φ ψ) Δ -> g3c (φ :: Γ) (ψ :: Δ) -> g3c Γ Δ
| g3c_impL {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fimp φ ψ) Γ -> g3c Γ (φ :: Δ) -> g3c (ψ :: Γ) Δ -> g3c Γ Δ
| g3c_allR {n} {Γ Δ : list (form Sg n)} {φ}
  : InList (fall φ) Δ -> g3c (ctx_shift Γ) (φ :: ctx_shift Δ) -> g3c Γ Δ
| g3c_allL {n} {Γ Δ : list (form Sg n)} {φ} (t : term Sg n)
  : InList (fall φ) Γ -> g3c (finst φ t :: Γ) Δ -> g3c Γ Δ
| g3c_exR {n} {Γ Δ : list (form Sg n)} {φ} (t : term Sg n)
  : InList (fex φ) Δ -> g3c Γ (finst φ t :: Δ) -> g3c Γ Δ
| g3c_exL {n} {Γ Δ : list (form Sg n)} {φ}
  : InList (fex φ) Γ -> g3c (φ :: ctx_shift Γ) (ctx_shift Δ) -> g3c Γ Δ.

Arguments g3c_ax {Sg n Γ Δ} P ts _ _.
Arguments g3c_botL {Sg n Γ Δ} _.
Arguments g3c_andR {Sg n Γ Δ φ ψ} _ _ _.
Arguments g3c_andL {Sg n Γ Δ φ ψ} _ _.
Arguments g3c_orR1 {Sg n Γ Δ φ ψ} _ _.
Arguments g3c_orR2 {Sg n Γ Δ φ ψ} _ _.
Arguments g3c_orL {Sg n Γ Δ φ ψ} _ _ _.
Arguments g3c_impR {Sg n Γ Δ φ ψ} _ _.
Arguments g3c_impL {Sg n Γ Δ φ ψ} _ _ _.
Arguments g3c_allR {Sg n Γ Δ φ} _ _.
Arguments g3c_allL {Sg n Γ Δ φ} t _ _.
Arguments g3c_exR {Sg n Γ Δ φ} t _ _.
Arguments g3c_exL {Sg n Γ Δ φ} _ _.

(** Excluded middle at the atom [R x y], cut-free, as on p. L9.10:
    [∨R₁], then [∨R₂] on the same disjunction, then [→R], closed by the
    atomic identity against the first disjunct. *)
Example g3c_lem_atom
  : g3c nil (forr (rel_atom (n := 2) var0 var1) (fneg (rel_atom var0 var1)) :: nil).
Proof.
  refine (g3c_orR1 (inlist_here _ _) _).
  refine (g3c_orR2 (inlist_there _ (inlist_here _ _)) _).
  refine (g3c_impR (inlist_here _ _) _).
  exact (g3c_ax _ _ (inlist_here _ _) (inlist_there _ (inlist_there _ (inlist_here _ _)))).
Defined. (* data: a derivation *)

(** * 2. Weakening and substitution *)

Section Weakening.

  Context {Sg : FolSig}.

  Definition ctx_incl_refl {n : nat} (Γ : list (form Sg n)) : ctx_incl Γ Γ
    := fun _ i => i.

  Theorem g3c_weaken {n : nat} {Γ Δ : list (form Sg n)} (d : g3c Γ Δ)
    : forall Γ' Δ', ctx_incl Γ Γ' -> ctx_incl Δ Δ' -> g3c Γ' Δ'.
  Proof.
    induction d as [n Γ Δ P ts i j | n Γ Δ i
                   | n Γ Δ φ ψ k d1 IH1 d2 IH2 | n Γ Δ φ ψ i d IH
                   | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ i d1 IH1 d2 IH2
                   | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ i d1 IH1 d2 IH2
                   | n Γ Δ φ k d IH | n Γ Δ φ t i d IH
                   | n Γ Δ φ t k d IH | n Γ Δ φ i d IH];
      intros Γ' Δ' h h'.
    - exact (g3c_ax P ts (h _ i) (h' _ j)).
    - exact (g3c_botL (h _ i)).
    - exact (g3c_andR (h' _ k) (IH1 _ _ h (ctx_incl_cons φ h')) (IH2 _ _ h (ctx_incl_cons ψ h'))).
    - exact (g3c_andL (h _ i) (IH _ _ (ctx_incl_cons φ (ctx_incl_cons ψ h)) h')).
    - exact (g3c_orR1 (h' _ k) (IH _ _ h (ctx_incl_cons φ h'))).
    - exact (g3c_orR2 (h' _ k) (IH _ _ h (ctx_incl_cons ψ h'))).
    - exact (g3c_orL (h _ i) (IH1 _ _ (ctx_incl_cons φ h) h') (IH2 _ _ (ctx_incl_cons ψ h) h')).
    - exact (g3c_impR (h' _ k) (IH _ _ (ctx_incl_cons φ h) (ctx_incl_cons ψ h'))).
    - exact (g3c_impL (h _ i) (IH1 _ _ h (ctx_incl_cons φ h')) (IH2 _ _ (ctx_incl_cons ψ h) h')).
    - exact (g3c_allR (h' _ k) (IH _ _ (ctx_incl_shift h) (ctx_incl_cons φ (ctx_incl_shift h')))).
    - exact (g3c_allL t (h _ i) (IH _ _ (ctx_incl_cons _ h) h')).
    - exact (g3c_exR t (h' _ k) (IH _ _ h (ctx_incl_cons _ h'))).
    - exact (g3c_exL (h _ i) (IH _ _ (ctx_incl_cons φ (ctx_incl_shift h)) (ctx_incl_shift h'))).
  Defined. (* data: the weakened derivation is the result *)

End Weakening.

Section G3cSubst.

  Context `{Funext} {Sg : FolSig}.

  Theorem g3c_subst {n : nat} {Γ Δ : list (form Sg n)} (d : g3c Γ Δ)
    : forall {n'} (σ : Fin n -> term Sg n'), g3c (ctx_subst Γ σ) (ctx_subst Δ σ).
  Proof.
    induction d as [n Γ Δ P ts i j | n Γ Δ i
                   | n Γ Δ φ ψ k d1 IH1 d2 IH2 | n Γ Δ φ ψ i d IH
                   | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ i d1 IH1 d2 IH2
                   | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ i d1 IH1 d2 IH2
                   | n Γ Δ φ k d IH | n Γ Δ φ t i d IH
                   | n Γ Δ φ t k d IH | n Γ Δ φ i d IH];
      intros n' σ.
    - exact (g3c_ax _ _ (inlist_map _ Γ _ i) (inlist_map _ Δ _ j)).
    - exact (g3c_botL (inlist_map _ Γ _ i)).
    - exact (g3c_andR (inlist_map _ Δ _ k) (IH1 _ σ) (IH2 _ σ)).
    - exact (g3c_andL (inlist_map _ Γ _ i) (IH _ σ)).
    - exact (g3c_orR1 (inlist_map _ Δ _ k) (IH _ σ)).
    - exact (g3c_orR2 (inlist_map _ Δ _ k) (IH _ σ)).
    - exact (g3c_orL (inlist_map _ Γ _ i) (IH1 _ σ) (IH2 _ σ)).
    - exact (g3c_impR (inlist_map _ Δ _ k) (IH _ σ)).
    - exact (g3c_impL (inlist_map _ Γ _ i) (IH1 _ σ) (IH2 _ σ)).
    - refine (g3c_allR (inlist_map _ Δ _ k) _).
      refine (transport (fun Θ => g3c Θ _) (ctx_shift_fsubst Γ σ) _).
      exact (transport (fun Θ => g3c _ (_ :: Θ)) (ctx_shift_fsubst Δ σ) (IH _ (lift_sub 1 σ))).
    - refine (g3c_allL (subst t σ) (inlist_map _ Γ _ i) _).
      exact (transport (fun ψ => g3c (ψ :: _) _) (fsubst_finst φ t σ) (IH _ σ)).
    - refine (g3c_exR (subst t σ) (inlist_map _ Δ _ k) _).
      exact (transport (fun ψ => g3c _ (ψ :: _)) (fsubst_finst φ t σ) (IH _ σ)).
    - refine (g3c_exL (inlist_map _ Γ _ i) _).
      refine (transport (fun Θ => g3c (_ :: Θ) _) (ctx_shift_fsubst Γ σ) _).
      exact (transport (fun Θ => g3c _ Θ) (ctx_shift_fsubst Δ σ) (IH _ (lift_sub 1 σ))).
  Defined. (* data: the substituted derivation is the result *)

  Corollary g3c_shift {n : nat} {Γ Δ : list (form Sg n)} (d : g3c Γ Δ)
    : g3c (ctx_shift Γ) (ctx_shift Δ).
  Proof.
    exact (g3c_subst d (fun x => tvar (fin_incl x))).
  Defined. (* data: the shifted derivation is the result *)

  (** The new variable instantiated at [t], on the left. *)
  Corollary g3c_inst_l {n : nat} {Γ Δ : list (form Sg n)} {φ : form Sg (S n)}
    (t : term Sg n) (d : g3c (φ :: ctx_shift Γ) (ctx_shift Δ)) : g3c (finst φ t :: Γ) Δ.
  Proof.
    refine (transport (fun Θ => g3c (_ :: Θ) _) (ctx_subst_shift_inst Γ t) _).
    exact (transport (g3c _) (ctx_subst_shift_inst Δ t) (g3c_subst d (inst_sub t))).
  Defined. (* data: the instantiated derivation is the result *)

  (** The new variable instantiated at [t], on the right. *)
  Corollary g3c_inst_r {n : nat} {Γ Δ : list (form Sg n)} {φ : form Sg (S n)}
    (t : term Sg n) (d : g3c (ctx_shift Γ) (φ :: ctx_shift Δ)) : g3c Γ (finst φ t :: Δ).
  Proof.
    refine (transport (fun Θ => g3c Θ _) (ctx_subst_shift_inst Γ t) _).
    exact (transport (fun Θ => g3c _ (_ :: Θ)) (ctx_subst_shift_inst Δ t)
             (g3c_subst d (inst_sub t))).
  Defined. (* data: the instantiated derivation is the result *)

End G3cSubst.

(** * 3. Identity *)

Section Identity.

  Context `{Funext} {Sg : FolSig}.

  Theorem g3c_id {n : nat} (φ : form Sg n)
    : forall (Γ Δ : list (form Sg n)), InList φ Γ -> InList φ Δ -> g3c Γ Δ.
  Proof.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intros Γ Δ h k.
    - exact (g3c_botL h).
    - exact (g3c_ax P ts h k).
    - refine (g3c_impR k (g3c_impL (inlist_there φ h) _ _)).
      + exact (IHφ _ _ (inlist_here _ _) (inlist_here _ _)).
      + exact (IHψ _ _ (inlist_here _ _) (inlist_here _ _)).
    - refine (g3c_andL h (g3c_andR k _ _)).
      + exact (IHφ _ _ (inlist_here _ _) (inlist_here _ _)).
      + exact (IHψ _ _ (inlist_there φ (inlist_here _ _)) (inlist_here _ _)).
    - refine (g3c_orL h _ _).
      + exact (g3c_orR1 k (IHφ _ _ (inlist_here _ _) (inlist_here _ _))).
      + exact (g3c_orR2 k (IHψ _ _ (inlist_here _ _) (inlist_here _ _))).
    - refine (g3c_allR k (g3c_allL (tvar var0) (inlist_map fshift Γ (fall φ) h) _)).
      apply IH; [exact (inl (finst_lift_fshift φ)) | exact (inlist_here _ _)].
    - refine (g3c_exL h (g3c_exR (tvar var0) (inlist_map fshift Δ (fex φ) k) _)).
      apply IH; [exact (inlist_here _ _) | exact (inl (finst_lift_fshift φ))].
  Defined. (* data: the derivation is the result *)

End Identity.
