(** The infinitary calculus [PA_ω] in Tait's one-sided form, over the
    closed formulas of [Logic/ArithNnf]. [pw ρ α Γ] is a derivation of
    the sequent [Γ], a list read as a disjunction, with height bound
    [α] and cut bound [ρ]: each rule's premises have heights below [α],
    and every cut formula has rank below [ρ]. The axioms are the
    sequents containing a true closed literal. A rule's main formula
    stays in its conclusion, so exchange and contraction are not rules
    but cases of weakening ([pw_weaken]) along an inclusion of
    sequents. The ω-rule derives [∀x. A] from the instances [A(k̄)] for
    every numeral, each at its own height below [α]; the [∃]-rule
    takes one numeral. A derivation stays one under a larger height
    bound ([pw_raise]) and a larger cut bound ([pw_cut_bound]). The
    heights are terms of [Logic/CantorNormalForm], not necessarily in
    normal form; the laws used of them are those of [Logic/CantorArith],
    which hold on all terms.

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 2.3: the rules
    of [PA_ω], Definition 12, p. 12, their decorations by degree and
    height, Definition 13, pp. 11-13, and [PA_omega_theorem],
    Definition 14, p. 13. Their sequents are single formulas whose
    side formulas are disjuncts, their heights are exact
    ([sup{αᵢ} + 1]), and their degree is the largest [|φ| + 1] over
    cut formulas [φ]; here sequents are lists, a height only bounds
    the premises' heights, and [ρ] bounds the cut ranks the same way.
    Their [|φ|] counts all connectives; a rank counts those along the
    longest branch ([nrank]).
    Their weakening is a rule that raises the height; here weakening
    is [pw_weaken], which keeps it.
    Their ω-rule in Coq ranges over closed terms; here, as in their
    Definition 12, over numerals.

    Contents:
    1. Inclusion of sequents
    2. Derivations
    3. Weakening, height and cut bound

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith ArithNnf.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Inclusion of sequents *)

Definition seq_incl (Γ Δ : list (nform 0)) : Type
  := forall A, InList A Γ -> InList A Δ.

Definition seq_incl_refl (Γ : list (nform 0)) : seq_incl Γ Γ := fun _ i => i.

Definition seq_incl_cons {Γ Δ : list (nform 0)} (A : nform 0) (h : seq_incl Γ Δ)
  : seq_incl (A :: Γ) (A :: Δ)
  := fun B i => match i with inl p => inl p | inr j => inr (h B j) end.

Definition seq_incl_tl (A : nform 0) (Γ : list (nform 0)) : seq_incl Γ (A :: Γ)
  := fun B i => inr i.

(** * 2. Derivations *)

Inductive pw (ρ : nat) : cnf -> list (nform 0) -> Type :=
| pw_lit {α Γ} (b : Bool) (s t : term pa_sig 0)
  : InList (nlit b s t) Γ -> nlit_true b s t -> pw ρ α Γ
| pw_and {α Γ} (A B : nform 0) (β γ : cnf)
  : InList (nand A B) Γ
    -> cnf_lt β α -> pw ρ β (A :: Γ) -> cnf_lt γ α -> pw ρ γ (B :: Γ) -> pw ρ α Γ
| pw_orl {α Γ} (A B : nform 0) (β : cnf)
  : InList (nor A B) Γ -> cnf_lt β α -> pw ρ β (A :: Γ) -> pw ρ α Γ
| pw_orr {α Γ} (A B : nform 0) (β : cnf)
  : InList (nor A B) Γ -> cnf_lt β α -> pw ρ β (B :: Γ) -> pw ρ α Γ
| pw_all {α Γ} (A : nform 1) (β : nat -> cnf)
  : InList (nall A) Γ
    -> (forall k, cnf_lt (β k) α) -> (forall k, pw ρ (β k) (ninst A k :: Γ)) -> pw ρ α Γ
| pw_ex {α Γ} (A : nform 1) (k : nat) (β : cnf)
  : InList (nex A) Γ -> cnf_lt β α -> pw ρ β (ninst A k :: Γ) -> pw ρ α Γ
| pw_cut {α Γ} (C : nform 0) (β γ : cnf)
  : nrank C < ρ
    -> cnf_lt β α -> pw ρ β (C :: Γ) -> cnf_lt γ α -> pw ρ γ (nneg C :: Γ) -> pw ρ α Γ.

Arguments pw_lit {ρ α Γ} b s t _ _.
Arguments pw_and {ρ α Γ} A B β γ _ _ _ _ _.
Arguments pw_orl {ρ α Γ} A B β _ _ _.
Arguments pw_orr {ρ α Γ} A B β _ _ _.
Arguments pw_all {ρ α Γ} A β _ _ _.
Arguments pw_ex {ρ α Γ} A k β _ _ _.
Arguments pw_cut {ρ α Γ} C β γ _ _ _ _ _.

(** [∀x. x = x] by the ω-rule over the axioms [k̄ = k̄], at height 1
    without cuts. *)
Example pw_all_refl : pw 0 (cnf_fin 0) [nall (nlit true v0 v0)]
  := pw_all (α := cnf_fin 0) (nlit true v0 v0) (fun _ => cnf_zero) (inlist_here _ _)
       (fun _ => idpath)
       (fun k => pw_lit true (num k) (num k) (inlist_here _ _) idpath).

(** [∃x. x ≠ 0]: the witness 1 makes [1 ≠ 0] an axiom. *)
Example pw_ex_ne_zero : pw 0 (cnf_fin 0) [nex (nlit false v0 tzero)].
Proof.
  refine (pw_ex (α := cnf_fin 0) (nlit false v0 tzero) 1 cnf_zero
            (inlist_here _ _) idpath _).
  refine (pw_lit false (num 1) _ (inlist_here _ _) _).
  intro p. exact (neq_nat_zero_succ 0 p^).
Defined. (* data: a derivation is a tree, kept inspectable *)

(** * 3. Weakening, height and cut bound *)

Lemma pw_weaken {ρ : nat} {α : cnf} {Γ Δ : list (nform 0)}
  : pw ρ α Γ -> seq_incl Γ Δ -> pw ρ α Δ.
Proof.
  intros d; revert Δ;
  induction d as [α Γ b s t i h|α Γ A B β γ i l d1 IH1 l' d2 IH2|α Γ A B β i l d IH|α Γ A B β i l d IH|α Γ A β i l d IH|α Γ A k β i l d IH|α Γ C β γ r l d1 IH1 l' d2 IH2];
    intros Δ e.
  - exact (pw_lit b s t (e _ i) h).
  - exact (pw_and A B β γ (e _ i) l (IH1 _ (seq_incl_cons A e))
             l' (IH2 _ (seq_incl_cons B e))).
  - exact (pw_orl A B β (e _ i) l (IH _ (seq_incl_cons A e))).
  - exact (pw_orr A B β (e _ i) l (IH _ (seq_incl_cons B e))).
  - exact (pw_all A β (e _ i) l (fun k => IH k _ (seq_incl_cons _ e))).
  - exact (pw_ex A k β (e _ i) l (IH _ (seq_incl_cons _ e))).
  - exact (pw_cut C β γ r l (IH1 _ (seq_incl_cons _ e)) l' (IH2 _ (seq_incl_cons _ e))).
Qed.

(** Only the last rule sees the height bound. *)
Lemma pw_raise {ρ : nat} {α α' : cnf} {Γ : list (nform 0)}
  : cnf_le α α' -> pw ρ α Γ -> pw ρ α' Γ.
Proof.
  intros e d.
  destruct d as [α Γ b s t i h|α Γ A B β γ i l d1 l' d2|α Γ A B β i l d|α Γ A B β i l d
                |α Γ A β i l d|α Γ A k β i l d|α Γ C β γ r l d1 l' d2].
  - exact (pw_lit b s t i h).
  - exact (pw_and A B β γ i (cnf_lt_le_trans l e) d1 (cnf_lt_le_trans l' e) d2).
  - exact (pw_orl A B β i (cnf_lt_le_trans l e) d).
  - exact (pw_orr A B β i (cnf_lt_le_trans l e) d).
  - exact (pw_all A β i (fun k => cnf_lt_le_trans (l k) e) d).
  - exact (pw_ex A k β i (cnf_lt_le_trans l e) d).
  - exact (pw_cut C β γ r (cnf_lt_le_trans l e) d1 (cnf_lt_le_trans l' e) d2).
Qed.

Lemma pw_cut_bound {ρ ρ' : nat} {α : cnf} {Γ : list (nform 0)}
  : ρ <= ρ' -> pw ρ α Γ -> pw ρ' α Γ.
Proof.
  intros e d.
  induction d as [α Γ b s t i h|α Γ A B β γ i l d1 IH1 l' d2 IH2|α Γ A B β i l d IH|α Γ A B β i l d IH|α Γ A β i l d IH|α Γ A k β i l d IH|α Γ C β γ r l d1 IH1 l' d2 IH2].
  - exact (pw_lit b s t i h).
  - exact (pw_and A B β γ i l IH1 l' IH2).
  - exact (pw_orl A B β i l IH).
  - exact (pw_orr A B β i l IH).
  - exact (pw_all A β i l IH).
  - exact (pw_ex A k β i l IH).
  - exact (pw_cut C β γ (lt_lt_leq_trans r e) l IH1 l' IH2).
Qed.

Definition pw_weaken_cons {ρ : nat} {α : cnf} {Γ : list (nform 0)} (A : nform 0)
  (d : pw ρ α Γ) : pw ρ α (A :: Γ)
  := pw_weaken d (seq_incl_tl A Γ).
