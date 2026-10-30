(** Classical natural deduction and the classical sequent calculus G3
    of [Logic/ClassicalG3] derive the same sequents with one succedent.
    A classical natural deduction gives a derivation of [Γ ⇒ φ]:
    introductions are right rules, each elimination is a cut
    ([Logic/ClassicalCut]) against a left rule, and Peirce's law hedges
    between its conclusion and the antecedent of its premise. A
    derivation of [Γ ⇒ Δ] gives a natural deduction of [⊥] from [Γ] and
    the negations of [Δ], each right rule closing by contradiction; at
    one succedent this is a natural deduction of [φ] from [Γ].

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), section 5 (p. L9.10), which derives excluded middle in the
    classical calculus and states no translation; both translations
    are this file's, the first after Lecture 10's Theorem 2 (natural
    deduction into the sequent calculus, p. L10.6) as
    [Logic/CutAdmissible] has it.

    Contents:
    1. From classical natural deduction to G3
    2. From G3 to classical natural deduction

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, CutAdmissible,
    ClassicalG3, ClassicalCut; TypeTheory Binding, Substitution;
    Hierarchy FinSets, List, ListLength; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction CutAdmissible ClassicalG3 ClassicalCut.

Local Open Scope list_scope.

(** * 1. From classical natural deduction to G3 *)

Section NdG3c.

  Context `{Funext} {Sg : FolSig}.

  (** The single succedent beside further ones. *)
  Let one {n : nat} (φ : form Sg n) (Δ : list (form Sg n)) : ctx_incl (φ :: nil) (φ :: Δ)
    := ctx_incl_cons φ (fun ψ (i : InList ψ nil) => Empty_rec i).

  (** Introductions are right rules, eliminations are cuts against left
      rules, and Peirce's law hedges between its conclusion and the
      antecedent of its premise. *)
  Theorem nd_g3c {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd clas Γ φ)
    : g3c Γ (φ :: nil).
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p].
    - exact (g3c_id φ Γ _ i (inlist_here _ _)).
    - exact (g3c_impR (inlist_here _ _) (g3c_weaken IH _ _ (ctx_incl_refl _) (one ψ _))).
    - refine (g3c_cut (g3c_weaken IH1 _ _ (ctx_incl_refl Γ) (one _ (ψ :: nil))) _).
      refine (g3c_impL (inlist_here _ _) _ _).
      + exact (g3c_weaken IH2 _ _ (ctx_incl_tl _ Γ) (one φ _)).
      + exact (g3c_id ψ _ _ (inlist_here _ _) (inlist_here _ _)).
    - refine (g3c_cut (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one _ (φ :: nil))) _).
      exact (g3c_botL (inlist_here _ _)).
    - refine (g3c_andR (inlist_here _ _) _ _).
      + exact (g3c_weaken IH1 _ _ (ctx_incl_refl Γ) (one φ _)).
      + exact (g3c_weaken IH2 _ _ (ctx_incl_refl Γ) (one ψ _)).
    - refine (g3c_cut (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one _ (φ :: nil))) _).
      exact (g3c_andL (inlist_here _ _) (g3c_id φ _ _ (inlist_here _ _) (inlist_here _ _))).
    - refine (g3c_cut (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one _ (ψ :: nil))) _).
      refine (g3c_andL (inlist_here _ _) (g3c_id ψ _ _ _ (inlist_here _ _))).
      exact (inlist_there φ (inlist_here _ _)).
    - exact (g3c_orR1 (inlist_here _ _) (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one φ _))).
    - exact (g3c_orR2 (inlist_here _ _) (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one ψ _))).
    - refine (g3c_cut (g3c_weaken IH1 _ _ (ctx_incl_refl Γ) (one _ (χ :: nil))) _).
      refine (g3c_orL (inlist_here _ _) _ _).
      + exact (g3c_weaken IH2 _ _ (ctx_incl_cons φ (ctx_incl_tl _ Γ)) (ctx_incl_refl _)).
      + exact (g3c_weaken IH3 _ _ (ctx_incl_cons ψ (ctx_incl_tl _ Γ)) (ctx_incl_refl _)).
    - exact (g3c_allR (inlist_here _ _) (g3c_weaken IH _ _ (ctx_incl_refl _) (one φ _))).
    - refine (g3c_cut (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one _ (finst φ t :: nil))) _).
      refine (g3c_allL t (inlist_here _ _) _).
      exact (g3c_id _ _ _ (inlist_here _ _) (inlist_here _ _)).
    - exact (g3c_exR t (inlist_here _ _) (g3c_weaken IH _ _ (ctx_incl_refl Γ) (one _ _))).
    - refine (g3c_cut (g3c_weaken IH1 _ _ (ctx_incl_refl Γ) (one _ (ψ :: nil))) _).
      refine (g3c_exL (inlist_here _ _) _).
      exact (g3c_weaken IH2 _ _ (ctx_incl_cons φ (ctx_incl_shift (ctx_incl_tl _ Γ)))
               (ctx_incl_refl _)).
    - refine (g3c_impR (inlist_here _ _) _).
      refine (g3c_impL (inlist_here _ _) _ _).
      + refine (g3c_impR (inlist_here _ _) _).
        refine (g3c_id φ _ _ (inlist_here _ _) _).
        exact (inlist_there _ (inlist_there _ (inlist_here _ _))).
      + exact (g3c_id φ _ _ (inlist_here _ _) (inlist_here _ _)).
  Defined. (* data: the sequent derivation is the result *)

End NdG3c.

(** * 2. From G3 to classical natural deduction *)

(** The negation of each succedent of [Δ] is a hypothesis in [Θ]. *)
Definition negs_in {Sg : FolSig} {n : nat} (Δ Θ : list (form Sg n)) : Type
  := forall ψ, InList ψ Δ -> InList (fneg ψ) Θ.

Example negs_in_one {Sg : FolSig} {n : nat} (φ : form Sg n)
  : negs_in (φ :: nil) (fneg φ :: nil)
  := fun ψ i => match i with
                | inl p => inl (ap fneg p)
                | inr j => match j with end
                end.

Section G3cNd.

  Context {Sg : FolSig}.

  Lemma negs_in_tl {n : nat} (χ : form Sg n) {Δ Θ : list (form Sg n)} (h : negs_in Δ Θ)
    : negs_in Δ (χ :: Θ).
  Proof.
    intros ψ i. exact (inr (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  Lemma negs_in_cons {n : nat} (φ : form Sg n) {Δ Θ : list (form Sg n)} (h : negs_in Δ Θ)
    : negs_in (φ :: Δ) (fneg φ :: Θ).
  Proof.
    intros ψ [p | i].
    - exact (inl (ap fneg p)).
    - exact (inr (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  Lemma negs_in_shift {n : nat} {Δ Θ : list (form Sg n)} (h : negs_in Δ Θ)
    : negs_in (ctx_shift Δ) (ctx_shift Θ).
  Proof.
    intros ψ i. destruct (inlist_map' fshift Δ ψ i) as [φ [p j]].
    destruct p. exact (inlist_map fshift Θ _ (h φ j)).
  Defined. (* data: membership is proof-relevant *)

  (** Proof by contradiction, from Peirce's law. *)
  Lemma nd_by_contra {n : nat} {Θ : list (form Sg n)} {φ : form Sg n}
    (d : nd clas (fneg φ :: Θ) fbot) : nd clas Θ φ.
  Proof.
    exact (nd_dne (nd_impI d)).
  Defined. (* data: the derivation is the result *)

  (** [Γ ⇒ Δ] gives [⊥] from [Γ] and the negations of [Δ]. *)
  Theorem g3c_nd_bot {n : nat} {Γ Δ : list (form Sg n)} (d : g3c Γ Δ)
    : forall Θ, ctx_incl Γ Θ -> negs_in Δ Θ -> nd clas Θ fbot.
  Proof.
    induction d as [n Γ Δ P ts i j | n Γ Δ i
                   | n Γ Δ φ ψ k d1 IH1 d2 IH2 | n Γ Δ φ ψ i d IH
                   | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ i d1 IH1 d2 IH2
                   | n Γ Δ φ ψ k d IH | n Γ Δ φ ψ i d1 IH1 d2 IH2
                   | n Γ Δ φ k d IH | n Γ Δ φ t i d IH
                   | n Γ Δ φ t k d IH | n Γ Δ φ i d IH];
      intros Θ h hN.
    - exact (nd_impE (nd_ax (hN _ j)) (nd_ax (h _ i))).
    - exact (nd_ax (h _ i)).
    - refine (nd_impE (nd_ax (hN _ k)) (nd_andI _ _)); apply nd_by_contra.
      + exact (IH1 _ (ctx_incl_trans h (ctx_incl_tl _ Θ)) (negs_in_cons φ hN)).
      + exact (IH2 _ (ctx_incl_trans h (ctx_incl_tl _ Θ)) (negs_in_cons ψ hN)).
    - refine (nd_cut clas (nd_andE2 (nd_ax (h _ i))) _).
      refine (nd_cut clas (nd_andE1 (nd_ax (inlist_there ψ (h _ i)))) _).
      exact (IH _ (ctx_incl_cons φ (ctx_incl_cons ψ h)) (negs_in_tl φ (negs_in_tl ψ hN))).
    - refine (nd_impE (nd_ax (hN _ k)) (nd_orI1 (nd_by_contra _))).
      exact (IH _ (ctx_incl_trans h (ctx_incl_tl _ Θ)) (negs_in_cons φ hN)).
    - refine (nd_impE (nd_ax (hN _ k)) (nd_orI2 (nd_by_contra _))).
      exact (IH _ (ctx_incl_trans h (ctx_incl_tl _ Θ)) (negs_in_cons ψ hN)).
    - refine (nd_orE (nd_ax (h _ i)) _ _).
      + exact (IH1 _ (ctx_incl_cons φ h) (negs_in_tl φ hN)).
      + exact (IH2 _ (ctx_incl_cons ψ h) (negs_in_tl ψ hN)).
    - refine (nd_impE (nd_ax (hN _ k)) (nd_impI (nd_by_contra _))).
      exact (IH _ (ctx_incl_trans (ctx_incl_cons φ h) (ctx_incl_tl _ _))
               (negs_in_cons ψ (negs_in_tl φ hN))).
    - refine (nd_cut clas (nd_impE (nd_ax (h _ i)) (nd_by_contra _)) _).
      + exact (IH1 _ (ctx_incl_trans h (ctx_incl_tl _ Θ)) (negs_in_cons φ hN)).
      + exact (IH2 _ (ctx_incl_cons ψ h) (negs_in_tl ψ hN)).
    - refine (nd_impE (nd_ax (hN _ k)) (nd_allI (nd_by_contra _))).
      exact (IH _ (ctx_incl_trans (ctx_incl_shift h) (ctx_incl_tl _ _))
               (negs_in_cons φ (negs_in_shift hN))).
    - refine (nd_cut clas (nd_allE t (nd_ax (h _ i))) _).
      exact (IH _ (ctx_incl_cons _ h) (negs_in_tl _ hN)).
    - refine (nd_impE (nd_ax (hN _ k)) (nd_exI t (nd_by_contra _))).
      exact (IH _ (ctx_incl_trans h (ctx_incl_tl _ Θ)) (negs_in_cons _ hN)).
    - refine (nd_exE (nd_ax (h _ i)) _).
      exact (IH _ (ctx_incl_cons φ (ctx_incl_shift h)) (negs_in_tl φ (negs_in_shift hN))).
  Defined. (* data: the natural deduction is the result *)

  Theorem g3c_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : g3c Γ (φ :: nil))
    : nd clas Γ φ.
  Proof.
    apply nd_by_contra.
    refine (g3c_nd_bot d _ (ctx_incl_tl _ Γ) _).
    intros ψ [p | []]. exact (inl (ap fneg p)).
  Defined. (* data: the natural deduction is the result *)

  (** Classical natural deduction and classical G3 derive the same
      sequents with one succedent. *)
  Corollary nd_iff_g3c `{Funext} {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    : iff (nd clas Γ φ) (g3c Γ (φ :: nil)).
  Proof.
    exact (nd_g3c, g3c_nd).
  Defined. (* data: both translations are results *)

End G3cNd.

(** Excluded middle at [R x y] in classical natural deduction, read
    off the cut-free derivation of p. L9.10. *)
Example nd_lem_atom
  : nd clas nil (forr (rel_atom (n := 2) var0 var1) (fneg (rel_atom var0 var1)))
  := g3c_nd g3c_lem_atom.
