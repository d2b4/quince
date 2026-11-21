(** Normal forms of the free unityped category with families. The
    variable [i] of [n] is the term [q[p]⋯[p]], and a renaming
    [ρ : Fin m -> Fin n] is quoted as the substitution
    [⟨⟨⟨⟩, v_ρ(1)⟩, ..., v_ρ(m)⟩]. Evaluation inverts quotation on the
    nose, and every raw substitution and term is related, by the ucwf
    equations, to the quotation of its evaluation: two raw
    substitutions or terms are related exactly when they evaluate to the
    same renaming or variable.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Remark 3 (page 11), where a substitution [m -> n] of
    a contextual ucwf is a tuple [⟨a₁, ..., aₙ⟩] and variables are
    "obtained indirectly through sequences of projections", toward
    Proposition 1 (page 12): Construction 1's initial ucwf against
    Construction 2's.

    Contents:
    1. Variables and quotation
    2. Equations on normal forms
    3. Normalization

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import UcwfSyntax.

(** * 1. Variables and quotation *)

(** The variable [i] of [n]: [q] for the last, [v[p]] for the others. *)
Fixpoint fut_var (n : nat) : Fin n -> futm n
  := match n return Fin n -> futm n with
     | O => fun i => match i with end
     | S n => fun i => match i with inl j => fut_sub (fut_var n j) (fus_p n) | inr _ => fut_q n end
     end.

Example fut_var_incl_last (n : nat)
  : fut_var (S (S n)) (fin_incl fin_last) = fut_sub (fut_q n) (fus_p (S n))
  := idpath.

(** A renaming [Fin m -> Fin n] as the tuple of its variables. *)
Fixpoint fus_quote {n : nat} (m : nat) : (Fin m -> Fin n) -> fusub n m
  := match m return (Fin m -> Fin n) -> fusub n m with
     | O => fun _ => fus_bang n
     | S m => fun r => fus_pair (fus_quote m (fun j => r (inl j))) (fut_var n (r (inr tt)))
     end.

Example fus_quote_one {n : nat} (r : Fin 1 -> Fin n)
  : fus_quote 1 r = fus_pair (fus_bang n) (fut_var n (r fin_last))
  := idpath.

Lemma fut_ev_var (n : nat) (i : Fin n) : fut_ev (fut_var n i) = i.
Proof.
  induction n as [|n IH]; [destruct i|].
  destruct i as [j|[]]; [exact (ap fin_incl (IH j))|reflexivity].
Qed.

Lemma fus_ev_quote {n : nat} (m : nat) (r : Fin m -> Fin n) : fus_ev (fus_quote m r) == r.
Proof.
  induction m as [|m IH]; intro i; [destruct i|].
  destruct i as [j|[]]; [exact (IH _ j)|exact (fut_ev_var n _)].
Qed.

(** * 2. Equations on normal forms *)

(** [v_i[⟨v_ρ(1), ..., v_ρ(m)⟩] ≈ v_ρ(i)]. *)
Lemma fteq_var_quote {n : nat} (m : nat) (r : Fin m -> Fin n) (i : Fin m)
  : fteq (fut_sub (fut_var m i) (fus_quote m r)) (fut_var n (r i)).
Proof.
  induction m as [|m IH]; [destruct i|]. destruct i as [j|[]].
  - exact (fteq_trans (fteq_sym (fteq_comp _ _ _))
             (fteq_trans (fteq_sub (fteq_refl _) (fseq_p_pair _ _)) (IH _ j))).
  - exact (fteq_q_pair _ _).
Qed.

Lemma fseq_quote_p {n : nat} (m : nat) (r : Fin m -> Fin n)
  : fseq (fus_comp (fus_quote m r) (fus_p n)) (fus_quote m (fun i => fin_incl (r i))).
Proof.
  induction m as [|m IH]; [exact (fseq_bang _)|].
  exact (fseq_trans (fseq_pair_comp _ _ _) (fseq_pair (IH _) (fteq_refl _))).
Qed.

Lemma fseq_id_quote (n : nat) : fseq (fus_id n) (fus_quote n (fun i => i)).
Proof.
  induction n as [|n IH]; [exact (fseq_bang _)|].
  refine (fseq_trans (fseq_eta _) (fseq_pair _ (fteq_id _))).
  exact (fseq_trans (fseq_idr _) (fseq_trans (fseq_sym (fseq_idl _))
           (fseq_trans (fseq_comp IH (fseq_refl _)) (fseq_quote_p n (fun i => i))))).
Qed.

Lemma fseq_quote_comp {k n : nat} (m : nat) (r : Fin m -> Fin n) (s : Fin n -> Fin k)
  : fseq (fus_comp (fus_quote m r) (fus_quote n s)) (fus_quote m (fun i => s (r i))).
Proof.
  induction m as [|m IH]; [exact (fseq_bang _)|].
  exact (fseq_trans (fseq_pair_comp _ _ _) (fseq_pair (IH _) (fteq_var_quote n s _))).
Qed.

Lemma fseq_p_quote (n : nat) : fseq (fus_p n) (fus_quote n (fun i => fin_incl i)).
Proof.
  exact (fseq_trans (fseq_sym (fseq_idl _))
           (fseq_trans (fseq_comp (fseq_id_quote n) (fseq_refl _)) (fseq_quote_p n (fun i => i)))).
Qed.

(** * 3. Normalization *)

(** Every raw substitution and term is related to the quotation of its
    evaluation. *)
Fixpoint fus_norm {n m : nat} (g : fusub n m) {struct g} : fseq g (fus_quote m (fus_ev g))
  := match g in fusub n m return fseq g (fus_quote m (fus_ev g)) with
     | fus_id n => fseq_id_quote n
     | fus_comp _ _ _ g d =>
         fseq_trans (fseq_comp (fus_norm g) (fus_norm d)) (fseq_quote_comp _ (fus_ev g) (fus_ev d))
     | fus_bang n => fseq_refl _
     | fus_p n => fseq_p_quote n
     | fus_pair _ _ g a => fseq_pair (fus_norm g) (fut_norm a)
     end
with fut_norm {n : nat} (a : futm n) {struct a} : fteq a (fut_var n (fut_ev a))
  := match a in futm n return fteq a (fut_var n (fut_ev a)) with
     | fut_q n => fteq_refl _
     | fut_sub _ _ a g =>
         fteq_trans (fteq_sub (fut_norm a) (fus_norm g)) (fteq_var_quote _ (fus_ev g) (fut_ev a))
     end.

Example fut_norm_q (n : nat) : fut_norm (fut_q n) = fteq_refl (fut_q n) := idpath.

(** Raw substitutions with the same evaluation are related. *)
Theorem fseq_of_ev {n m : nat} (g g' : fusub n m) (h : fus_ev g == fus_ev g') : fseq g g'.
Proof.
  refine (fseq_trans (fus_norm g) (fseq_trans _ (fseq_sym (fus_norm g')))).
  enough (e : forall r r' : Fin m -> Fin n, r == r' -> fseq (fus_quote m r) (fus_quote m r'))
    by exact (e _ _ h).
  clear g g' h. induction m as [|m IH]; intros r r' h; [exact (fseq_refl _)|].
  refine (fseq_pair (IH _ _ (fun j => h (inl j))) _).
  destruct (h (inr tt)). exact (fteq_refl _).
Qed.

(** Raw terms with the same evaluation are related. *)
Theorem fteq_of_ev {n : nat} (a a' : futm n) (h : fut_ev a = fut_ev a') : fteq a a'.
Proof.
  refine (fteq_trans (fut_norm a) (fteq_trans _ (fteq_sym (fut_norm a')))).
  destruct h. exact (fteq_refl _).
Qed.
