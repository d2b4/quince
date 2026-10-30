(** Verifications ([Logic/NormalDeduction]) and the intuitionistic
    sequent calculus G3 derive the same sequents, so every natural
    deduction has a normal one. A left rule of G3 is an elimination
    applied to a hypothesis, so a G3 derivation gives a verification of
    the same sequent, the left rules substituting a use for the formula
    they add. With natural deduction into G3 ([Logic/CutAdmissible]),
    every natural deduction has a normal one with the same hypotheses
    and conclusion: weak normalisation, as the existence of a normal
    form. Conversely a verification gives a G3 derivation without cut,
    a use of [φ] turning a derivation from [φ] into one from its
    hypotheses.

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), section 2 (pp. L9.2-L9.5), which reads the correspondence
    off the rules set side by side; the proofs, both ways, are this
    file's.

    Contents:
    1. From G3 to verifications, and normal forms
    2. From verifications to G3

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction,
    SequentG3, G3Structural, CutAdmissible, NormalDeduction; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List, ListLength; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction SequentG3 G3Structural
  CutAdmissible NormalDeduction.

Local Open Scope list_scope.

(** * 1. From G3 to verifications, and normal forms *)

Section G3Nf.

  Context `{Funext} {Sg : FolSig}.

  (** A right rule is an introduction; a left rule is an elimination
      applied to its hypothesis, the use replacing the formula the rule
      adds. *)
  Theorem g3i_nf_up {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : g3i Γ φ)
    : nf_up Γ φ.
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH].
    - exact (nfu_down P ts (ned_ax i)).
    - exact (nfu_botE (ned_ax i)).
    - exact (nfu_andI IH1 IH2).
    - refine (nf_up_use (ned_andE2 (ned_ax i)) (nf_up_use _ IH)).
      exact (ned_andE1 (ned_ax (inlist_there ψ i))).
    - exact (nfu_orI1 IH).
    - exact (nfu_orI2 IH).
    - exact (nfu_orE (ned_ax i) IH1 IH2).
    - exact (nfu_impI IH).
    - exact (nf_up_use (ned_impE (ned_ax i) IH1) IH2).
    - exact (nfu_allI IH).
    - exact (nf_up_use (ned_allE t (ned_ax i)) IH).
    - exact (nfu_exI t IH).
    - exact (nfu_exE (ned_ax i) IH).
  Defined. (* data: the verification is the result *)

  (** Every natural deduction has a normal form with the same
      hypotheses and conclusion. *)
  Corollary nd_normalise {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd intu Γ φ) : nf_up Γ φ.
  Proof.
    exact (g3i_nf_up (nd_g3i d)).
  Defined. (* data: the normal deduction is the result *)

End G3Nf.

(** The detour [(R x y → R x y) applied to R x y], normalised to the
    use of the hypothesis. *)
Example nd_normalise_detour `{Funext}
  : nf_up (rel_atom (n := 2) var0 var1 :: nil) (rel_atom var0 var1)
  := nd_normalise (nd_impE (nd_impI (nd_ax (inlist_here _ _))) (nd_ax (inlist_here _ _))).

(** * 2. From verifications to G3 *)

Section NfG3.

  Context {Sg : FolSig}.

  (** A verification gives a cut-free derivation; a use of [φ] turns a
      derivation from [φ] into one from the hypotheses. *)
  Fixpoint nf_up_g3i {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : nf_up Γ χ)
    {struct d} : g3i Γ χ
  with ne_down_g3i {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (e : ne_down Γ φ)
    {struct e} : forall χ, g3i (φ :: Γ) χ -> g3i Γ χ.
  Proof.
    - destruct d as [n Γ P ts e | n Γ φ ψ d | n Γ φ ψ d1 d2 | n Γ φ ψ d | n Γ φ ψ d
                    | n Γ φ ψ χ e d1 d2 | n Γ χ e | n Γ φ d | n Γ φ t d | n Γ φ χ e d].
      + exact (ne_down_g3i _ _ _ e _ (g3_ax P ts (inlist_here _ _))).
      + exact (g3_impR (nf_up_g3i _ _ _ d)).
      + exact (g3_andR (nf_up_g3i _ _ _ d1) (nf_up_g3i _ _ _ d2)).
      + exact (g3_orR1 (nf_up_g3i _ _ _ d)).
      + exact (g3_orR2 (nf_up_g3i _ _ _ d)).
      + refine (ne_down_g3i _ _ _ e _ (g3_orL (inlist_here _ _) _ _)).
        * exact (g3i_weaken (nf_up_g3i _ _ _ d1) _ (ctx_incl_cons φ (ctx_incl_tl _ Γ))).
        * exact (g3i_weaken (nf_up_g3i _ _ _ d2) _ (ctx_incl_cons ψ (ctx_incl_tl _ Γ))).
      + exact (ne_down_g3i _ _ _ e _ (g3_botL (inlist_here _ _))).
      + exact (g3_allR (nf_up_g3i _ _ _ d)).
      + exact (g3_exR t (nf_up_g3i _ _ _ d)).
      + refine (ne_down_g3i _ _ _ e _ (g3_exL (inlist_here _ _) _)).
        exact (g3i_weaken (nf_up_g3i _ _ _ d) _ (ctx_incl_cons φ (ctx_incl_tl _ _))).
    - destruct e as [n Γ φ i | n Γ φ ψ e d | n Γ φ ψ e | n Γ φ ψ e | n Γ φ t e];
        intros χ k.
      + exact (g3i_weaken k _ (ctx_incl_absorb i)).
      + refine (ne_down_g3i _ _ _ e _ (g3_impL (inlist_here _ _) _ _)).
        * exact (g3i_weaken (nf_up_g3i _ _ _ d) _ (ctx_incl_tl _ Γ)).
        * exact (g3i_weaken k _ (ctx_incl_cons ψ (ctx_incl_tl _ Γ))).
      + refine (ne_down_g3i _ _ _ e _ (g3_andL (inlist_here _ _) _)).
        exact (g3i_weaken k _ (ctx_incl_cons φ (ctx_incl_trans (ctx_incl_tl _ Γ)
                                                  (ctx_incl_tl ψ _)))).
      + refine (ne_down_g3i _ _ _ e _ (g3_andL (inlist_here _ _) _)).
        exact (g3i_weaken k _ (ctx_incl_trans (ctx_incl_cons ψ (ctx_incl_tl _ Γ))
                                 (ctx_incl_tl φ _))).
      + refine (ne_down_g3i _ _ _ e _ (g3_allL t (inlist_here _ _) _)).
        exact (g3i_weaken k _ (ctx_incl_cons _ (ctx_incl_tl _ Γ))).
  Defined. (* data: the sequent derivation is the result *)

  (** Verifications and G3 derive the same sequents. *)
  Corollary nf_up_iff_g3i `{Funext} {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    : iff (nf_up Γ φ) (g3i Γ φ).
  Proof.
    exact (nf_up_g3i, g3i_nf_up).
  Defined. (* data: both translations are results *)

End NfG3.

(** [⊥ ⊢ ∀x. ∃y. R x y], by [⊥E] on the use of the hypothesis, read
    back as the left rule for [⊥]. *)
Example nf_up_g3i_bot
  : g3i (fbot :: nil) rel_total
  := nf_up_g3i (nfu_botE (ned_ax (inlist_here _ _))).
