(** Inversion in [PA_ω] ([Logic/PAOmega]): a derivation of a sequent
    containing [A ∧ B], or [∀x. A], or a false closed literal, becomes
    one with [A] (or [B]), or [A(k̄)] for any numeral, in its place, or
    the literal dropped, at the same height and cut bound. Main
    formulas stay in their sequents, so a derivation of [Δ] may use the
    inverted formula at many places; the general statements therefore
    take any [Δ] lying within [Γ] up to occurrences of that formula
    ([seq_within]), and need no decidable equality on formulas. A rule
    whose main formula is the inverted one is replaced by its premise,
    contracted; any other rule is kept.

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), Theorem 12, p. 24: the
    De Morgan and ω inversions. Their negation inversion has no
    counterpart, as formulas here are in negation normal form; their
    false atoms are erased from a cut's premise inside the proof of
    Theorem 13, p. 30, and here by [pw_inv_false]. Their inversions
    keep the height by raising it at a skipped rule; here a height is
    only a bound, so nothing is raised.

    Contents:
    1. Sequents within others
    2. Inversion

    Layer: Logic.
    Dependencies: ArithNnf, CantorNormalForm, CantorWellFounded,
    CantorArith, PAOmega, Syntax, NaturalDeduction, Robinson,
    RobinsonLeibniz; Hierarchy List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Sequents within others *)

(** Every formula of [Δ] satisfies [P] or lies in [Γ]. *)
Definition seq_within (P : nform 0 -> Type) (Δ Γ : list (nform 0)) : Type
  := forall D, InList D Δ -> P D + InList D Γ.

Example seq_within_example (A B : nform 0)
  : seq_within (fun D => D = A) [A, B] [B]
  := fun D i => match i with
                | inl p => inl p^
                | inr (inl p) => inr (inl p)
                | inr (inr j) => Empty_rec j
                end.

Definition seq_within_cons {P : nform 0 -> Type} {Δ Γ : list (nform 0)} {A A' : nform 0}
  (q : A = A') (h : seq_within P Δ Γ) : seq_within P (A' :: Δ) (A :: Γ)
  := fun D i => match i with
                | inl p => inr (inl (q @ p))
                | inr j => match h D j with inl x => inl x | inr k => inr (inr k) end
                end.

Definition seq_within_head {P : nform 0 -> Type} {C : nform 0} (Γ : list (nform 0))
  (h : P C) : seq_within P (C :: Γ) Γ
  := fun D i => match i with inl p => inl (transport P p h) | inr j => inr j end.

Definition seq_incl_dup (X : nform 0) (Γ : list (nform 0))
  : seq_incl (X :: X :: Γ) (X :: Γ)
  := fun D i => match i with inl p => inl p | inr j => j end.

Definition seq_incl_swap (X Y : nform 0) (Γ : list (nform 0))
  : seq_incl (X :: Y :: Γ) (Y :: X :: Γ)
  := fun D i => match i with
                | inl p => inr (inl p)
                | inr (inl p) => inl p
                | inr (inr j) => inr (inr j)
                end.

(** The parts of a formula, read with a default for the other forms. *)
Definition nform_left (F A : nform 0) : nform 0
  := match F in nform m return nform m -> nform m with
     | @nand _ A _ | @nor _ A _ => fun _ => A
     | _ => fun d => d
     end A.

Definition nform_right (F B : nform 0) : nform 0
  := match F in nform m return nform m -> nform m with
     | @nand _ _ B | @nor _ _ B => fun _ => B
     | _ => fun d => d
     end B.

Definition nform_body (F : nform 0) (A : nform 1) : nform 1
  := match F in nform m return nform (S m) -> nform (S m) with
     | @nall _ A | @nex _ A => fun _ => A
     | _ => fun d => d
     end A.

Definition is_nand (F : nform 0) : Type := match F with @nand _ _ _ => Unit | _ => Empty end.
Definition is_nall (F : nform 0) : Type := match F with @nall _ _ => Unit | _ => Empty end.

Example nform_parts_example (A B : nform 0) (C : nform 1)
  : (nform_left (nor A B) B = A) * (nform_right (nand A B) A = B)
    * (nform_body (nex C) (nlit true v0 v0) = C) * is_nand (nand A B) * is_nall (nall C)
  := (idpath, idpath, idpath, tt, tt).

(** A false closed literal. The index of [A] is moved to [0] along [e]
    so that the terms are closed. *)
Definition nfalse_at {n : nat} (A : nform n) : n = 0 -> Type
  := match A in nform m return m = 0 -> Type with
     | @nlit _ b s t => fun e =>
         nlit_true b (transport (term pa_sig) e s) (transport (term pa_sig) e t) -> Empty
     | _ => fun _ => Empty
     end.

Definition nfalse (A : nform 0) : Type := nfalse_at A idpath.

Example nfalse_example : nfalse (nlit true (num 0) (num 1))
  := fun p => neq_nat_zero_succ 0 p.

(** * 2. Inversion *)

Lemma pw_inv_and_gen {ρ : nat} {α : cnf} {Δ : list (nform 0)} (d : pw ρ α Δ)
  {A B X : nform 0} (hX : (A = X) + (B = X))
  : forall Γ, seq_within (fun D => D = nand A B) Δ Γ -> pw ρ α (X :: Γ).
Proof.
  induction d as [α Δ b s t i hl|α Δ A' B' β γ i l d1 IH1 l' d2 IH2|α Δ A' B' β i l d IH|α Δ A' B' β i l d IH|α Δ A' β i l d IH|α Δ A' k β i l d IH|α Δ C β γ r l d1 IH1 l' d2 IH2];
    intros Γ h.
  all: try (destruct (h _ i) as [p|j]; [try exact (Empty_rec (transport is_nand p^ tt))|]).
  - exact (pw_lit b s t (inr j : InList _ (_ :: Γ)) hl).
  - pose (pA := ap (fun F => nform_left F A) p).
    pose (pB := ap (fun F => nform_right F B) p).
    destruct hX as [q|q].
    + refine (pw_raise (inl l) (pw_weaken (IH1 (X :: Γ) _) (seq_incl_dup X Γ))).
      exact (seq_within_cons (pA @ q)^ h).
    + refine (pw_raise (inl l') (pw_weaken (IH2 (X :: Γ) _) (seq_incl_dup X Γ))).
      exact (seq_within_cons (pB @ q)^ h).
  - exact (pw_and A' B' β γ (inr j : InList _ (_ :: Γ))
             l (pw_weaken (IH1 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))
             l' (pw_weaken (IH2 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_orl A' B' β (inr j : InList _ (_ :: Γ)) l
             (pw_weaken (IH _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_orr A' B' β (inr j : InList _ (_ :: Γ)) l
             (pw_weaken (IH _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_all A' β (inr j : InList _ (_ :: Γ)) l
             (fun k => pw_weaken (IH k _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_ex A' k β (inr j : InList _ (_ :: Γ)) l
             (pw_weaken (IH _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_cut C β γ r
             l (pw_weaken (IH1 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))
             l' (pw_weaken (IH2 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
Qed.

Lemma pw_inv_andl {ρ : nat} {α : cnf} {Γ : list (nform 0)} {A B : nform 0}
  : pw ρ α (nand A B :: Γ) -> pw ρ α (A :: Γ).
Proof.
  intros d; exact (pw_inv_and_gen d (inl idpath) Γ (seq_within_head Γ idpath)).
Qed.

Lemma pw_inv_andr {ρ : nat} {α : cnf} {Γ : list (nform 0)} {A B : nform 0}
  : pw ρ α (nand A B :: Γ) -> pw ρ α (B :: Γ).
Proof.
  intros d; exact (pw_inv_and_gen d (inr idpath) Γ (seq_within_head Γ idpath)).
Qed.

Lemma pw_inv_all_gen {ρ : nat} {α : cnf} {Δ : list (nform 0)} (d : pw ρ α Δ)
  {A : nform 1} (m : nat)
  : forall Γ, seq_within (fun D => D = nall A) Δ Γ -> pw ρ α (ninst A m :: Γ).
Proof.
  induction d as [α Δ b s t i hl|α Δ A' B' β γ i l d1 IH1 l' d2 IH2|α Δ A' B' β i l d IH|α Δ A' B' β i l d IH|α Δ A' β i l d IH|α Δ A' k β i l d IH|α Δ C β γ r l d1 IH1 l' d2 IH2];
    intros Γ h.
  all: try (destruct (h _ i) as [p|j]; [try exact (Empty_rec (transport is_nall p^ tt))|]).
  - exact (pw_lit b s t (inr j : InList _ (_ :: Γ)) hl).
  - exact (pw_and A' B' β γ (inr j : InList _ (_ :: Γ))
             l (pw_weaken (IH1 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))
             l' (pw_weaken (IH2 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_orl A' B' β (inr j : InList _ (_ :: Γ)) l
             (pw_weaken (IH _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_orr A' B' β (inr j : InList _ (_ :: Γ)) l
             (pw_weaken (IH _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - pose (pA := ap (fun F => nform_body F A) p).
    refine (pw_raise (inl (l m))
              (pw_weaken (IH m (ninst A m :: Γ) _) (seq_incl_dup _ Γ))).
    exact (seq_within_cons (ap (fun F => ninst F m) pA)^ h).
  - exact (pw_all A' β (inr j : InList _ (_ :: Γ)) l
             (fun k => pw_weaken (IH k _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_ex A' k β (inr j : InList _ (_ :: Γ)) l
             (pw_weaken (IH _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
  - exact (pw_cut C β γ r
             l (pw_weaken (IH1 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))
             l' (pw_weaken (IH2 _ (seq_within_cons idpath h)) (seq_incl_swap _ _ _))).
Qed.

Lemma pw_inv_all {ρ : nat} {α : cnf} {Γ : list (nform 0)} {A : nform 1} (m : nat)
  : pw ρ α (nall A :: Γ) -> pw ρ α (ninst A m :: Γ).
Proof.
  intros d; exact (pw_inv_all_gen d m Γ (seq_within_head Γ idpath)).
Qed.

Lemma pw_inv_false_gen {ρ : nat} {α : cnf} {Δ : list (nform 0)} (d : pw ρ α Δ)
  : forall Γ, seq_within nfalse Δ Γ -> pw ρ α Γ.
Proof.
  induction d as [α Δ b s t i hl|α Δ A' B' β γ i l d1 IH1 l' d2 IH2|α Δ A' B' β i l d IH|α Δ A' B' β i l d IH|α Δ A' β i l d IH|α Δ A' k β i l d IH|α Δ C β γ r l d1 IH1 l' d2 IH2];
    intros Γ h.
  all: try (destruct (h _ i) as [p|j]; [try exact (Empty_rec p)|]).
  - exact (Empty_rec (p hl)).
  - exact (pw_lit b s t j hl).
  - exact (pw_and A' B' β γ j l (IH1 _ (seq_within_cons idpath h))
             l' (IH2 _ (seq_within_cons idpath h))).
  - exact (pw_orl A' B' β j l (IH _ (seq_within_cons idpath h))).
  - exact (pw_orr A' B' β j l (IH _ (seq_within_cons idpath h))).
  - exact (pw_all A' β j l (fun k => IH k _ (seq_within_cons idpath h))).
  - exact (pw_ex A' k β j l (IH _ (seq_within_cons idpath h))).
  - exact (pw_cut C β γ r l (IH1 _ (seq_within_cons idpath h))
             l' (IH2 _ (seq_within_cons idpath h))).
Qed.

Lemma pw_inv_false {ρ : nat} {α : cnf} {Γ : list (nform 0)} {L : nform 0}
  : nfalse L -> pw ρ α (L :: Γ) -> pw ρ α Γ.
Proof.
  intros f d; exact (pw_inv_false_gen d Γ (seq_within_head Γ f)).
Qed.
