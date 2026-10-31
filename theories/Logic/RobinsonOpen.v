(** Q on open formulas. The axioms of Q, closed formulas, are put at
    every scope ([qctx n]); a context containing them ([qin Γ]) stays
    so under weakening, substitution and shifting
    ([qin_cons], [qin_subst], [qin_shift]), and a closed derivation
    from them is a derivation in Q ([tprv_of_nd]). Each axiom becomes
    a rule on derivations from such a context: symmetry, transitivity
    and the congruences of equality, injectivity of the successor and
    its distinctness from zero, the equations of addition and
    multiplication, and case distinction ([qd_sym] to [qd_cases]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, proof of Lemma 32, p. 30:12, which reasons in Q
    about open formulas.

    Contents:
    1. Q's axioms at every scope
    2. Contexts containing them
    3. The axioms as rules

    Layer: Logic.
    Dependencies: Logic Robinson, Syntax, NaturalDeduction,
    ContextIncl, NdcTheoryLaws, TarskiOpen; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List, ListLength; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction ContextIncl NdcTheoryLaws
  TarskiOpen Robinson.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Q's axioms at every scope *)

Definition q_axs : list q_ax
  := q_refl_ax :: q_sym_ax :: q_trans_ax :: q_succ_cong_ax :: q_plus_cong_ax
     :: q_mult_cong_ax :: q_succ_inj_ax :: q_succ_zero_ax :: q_plus_zero_ax
     :: q_plus_succ_ax :: q_mult_zero_ax :: q_mult_succ_ax :: q_cases_ax :: nil.

Definition q_axs_in (a : q_ax) : InList a q_axs.
Proof.
  destruct a; cbn; repeat (first [exact (inl idpath) | right]).
Defined. (* data: the position in the list *)

(** A closed formula at scope [n]. *)
Definition fclose {n : nat} (φ : form pa_sig 0) : form pa_sig n
  := fsubst φ (fun x => Empty_rec x).

Definition qctx (n : nat) : list (form pa_sig n)
  := list_map (fun a => fclose (q_axiom a)) q_axs.

(** A context containing Q's axioms. *)
Definition qin {n : nat} (Γ : list (form pa_sig n)) : Type := ctx_incl (qctx n) Γ.

Example qctx_length : length (qctx 0) = 13 := idpath.

Example fclose_fbot : fclose (n := 2) fbot = fbot := idpath.

Example q_axs_in_sym : q_axs_in q_sym_ax = inr (inl idpath) := idpath.

Section Open.

  Context `{Funext}.

  Lemma fsubst_fclose {m n : nat} (φ : form pa_sig 0) (σ : Fin m -> term pa_sig n)
    : fsubst (fclose φ) σ = fclose φ.
  Proof.
    unfold fclose. refine (fsubst_fsubst _ _ _ @ _). apply fsubst_ext. intros [].
  Qed.

  Lemma qctx_subst {m n : nat} (σ : Fin m -> term pa_sig n)
    : ctx_subst (qctx m) σ = qctx n.
  Proof.
    unfold ctx_subst, qctx. induction q_axs as [|a l IH].
    - reflexivity.
    - exact (ap011 cons (fsubst_fclose _ σ) IH).
  Qed.

  Lemma fclose_closed (φ : form pa_sig 0) : fclose (n := 0) φ = φ.
  Proof.
    unfold fclose. refine (_ @ fsubst_var φ). apply fsubst_ext. intros [].
  Qed.

  (** * 2. Contexts containing them *)

  Definition qd_ax {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ) (a : q_ax)
    : nd clas Γ (fclose (q_axiom a))
    := nd_ax (hQ _ (inlist_map (fun a => fclose (q_axiom a)) q_axs a (q_axs_in a))).

  Definition qin_qctx (n : nat) : qin (qctx n) := ctx_incl_refl _.

  Definition qin_cons {n : nat} {Γ : list (form pa_sig n)} (φ : form pa_sig n)
    (hQ : qin Γ) : qin (φ :: Γ)
    := fun ψ i => inr (hQ ψ i).

  Definition qin_subst {m n : nat} {Γ : list (form pa_sig m)} (hQ : qin Γ)
    (σ : Fin m -> term pa_sig n) : qin (ctx_subst Γ σ).
  Proof.
    intros ψ i. rewrite <- (qctx_subst σ) in i. unfold ctx_subst in *.
    destruct (inlist_map' _ _ _ i) as [χ [e j]]. destruct e.
    exact (inlist_map _ _ _ (hQ χ j)).
  Defined. (* data: membership *)

  Definition qin_shift {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    : qin (ctx_shift Γ)
    := qin_subst hQ (fun x => tvar (fin_incl x)).

  (** A closed derivation from Q's axioms is a derivation in Q. *)
  Lemma tprv_of_nd {φ : form pa_sig 0} (d : nd clas (qctx 0) φ) : tprv robinson φ.
  Proof.
    apply tr. exists (qctx 0). split; [| exact d].
    intros ψ i. destruct (inlist_map' _ _ _ i) as [a [e _]]. destruct e.
    exact (tr (a; (fclose_closed _)^)).
  Qed.

  Definition subst_tsucc {m k : nat} (t : term pa_sig m) (σ : Fin m -> term pa_sig k)
    : subst (tsucc t) σ = tsucc (subst t σ)
    := idpath.

  Lemma subst_tplus {m k : nat} (s t : term pa_sig m) (σ : Fin m -> term pa_sig k)
    : subst (tplus s t) σ = tplus (subst s σ) (subst t σ).
  Proof.
    unfold tplus. cbn. apply ap. apply path_forall. intros [[] | []]; reflexivity.
  Qed.

  Lemma subst_tmult {m k : nat} (s t : term pa_sig m) (σ : Fin m -> term pa_sig k)
    : subst (tmult s t) σ = tmult (subst s σ) (subst t σ).
  Proof.
    unfold tmult. cbn. apply ap. apply path_forall. intros [[] | []]; reflexivity.
  Qed.

  (** * 3. The axioms as rules *)

  (** An axiom with [k] universal quantifiers, at any terms. *)
  Definition qd_inst {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ) (a : q_ax)
    (k : nat) (φ : form pa_sig k) (e : q_axiom a = fall_close k φ)
    (σ : Fin k -> term pa_sig n) : nd clas Γ (fsubst φ σ)
    := nd_fall_close clas φ (fun x => Empty_rec x)
         (transport (fun ψ => nd clas Γ (fclose ψ)) e (qd_ax hQ a)) σ.

  Context {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ).

  Definition sub3 (a b c : term pa_sig n) : Fin 3 -> term pa_sig n
    := fun i => match i with inl (inl _) => a | inl (inr _) => b | inr _ => c end.

  Definition sub4 (a b c d : term pa_sig n) : Fin 4 -> term pa_sig n
    := fun i => match i with
                | inl (inl (inl _)) => a | inl (inl (inr _)) => b
                | inl (inr _) => c | inr _ => d
                end.

  Example sub3_last (a b c : term pa_sig n) : sub3 a b c (inr tt) = c := idpath.

  Example sub4_first (a b c d : term pa_sig n)
    : sub4 a b c d (inl (inl (inl (inr tt)))) = a := idpath.

  Lemma qd_refl (t : term pa_sig n) : nd clas Γ (feq t t).
  Proof.
    pose proof (qd_inst hQ q_refl_ax 1 _ idpath (fun _ => t)) as d.
    rewrite fsubst_feq in d. exact d.
  Qed.

  Lemma qd_sym {s t : term pa_sig n} : nd clas Γ (feq s t) -> nd clas Γ (feq t s).
  Proof.
    pose proof (qd_inst hQ q_sym_ax 2 _ idpath (sub2 s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d. exact (nd_impE d).
  Qed.

  Lemma qd_trans {r s t : term pa_sig n}
    : nd clas Γ (feq r s) -> nd clas Γ (feq s t) -> nd clas Γ (feq r t).
  Proof.
    pose proof (qd_inst hQ q_trans_ax 3 _ idpath (sub3 r s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d.
    intros p q. exact (nd_impE (nd_impE d p) q).
  Qed.

  Lemma qd_succ_cong {s t : term pa_sig n}
    : nd clas Γ (feq s t) -> nd clas Γ (feq (tsucc s) (tsucc t)).
  Proof.
    pose proof (qd_inst hQ q_succ_cong_ax 2 _ idpath (sub2 s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d. exact (nd_impE d).
  Qed.

  Lemma qd_plus_cong {a b c d : term pa_sig n}
    : nd clas Γ (feq a b) -> nd clas Γ (feq c d) -> nd clas Γ (feq (tplus a c) (tplus b d)).
  Proof.
    pose proof (qd_inst hQ q_plus_cong_ax 4 _ idpath (sub4 a b c d)) as e.
    cbn [fsubst] in e. rewrite !fsubst_feq, !subst_tplus in e.
    intros p q. exact (nd_impE (nd_impE e p) q).
  Qed.

  Lemma qd_mult_cong {a b c d : term pa_sig n}
    : nd clas Γ (feq a b) -> nd clas Γ (feq c d) -> nd clas Γ (feq (tmult a c) (tmult b d)).
  Proof.
    pose proof (qd_inst hQ q_mult_cong_ax 4 _ idpath (sub4 a b c d)) as e.
    cbn [fsubst] in e. rewrite !fsubst_feq, !subst_tmult in e.
    intros p q. exact (nd_impE (nd_impE e p) q).
  Qed.

  Lemma qd_succ_inj {s t : term pa_sig n}
    : nd clas Γ (feq (tsucc s) (tsucc t)) -> nd clas Γ (feq s t).
  Proof.
    pose proof (qd_inst hQ q_succ_inj_ax 2 _ idpath (sub2 s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d. exact (nd_impE d).
  Qed.

  Lemma qd_succ_zero (t : term pa_sig n) : nd clas Γ (fneg (feq (tsucc t) tzero)).
  Proof.
    pose proof (qd_inst hQ q_succ_zero_ax 1 _ idpath (fun _ => t)) as d.
    cbn [fsubst fneg] in d. rewrite fsubst_feq, subst_tzero in d. exact d.
  Qed.

  Lemma qd_plus_zero (t : term pa_sig n) : nd clas Γ (feq (tplus tzero t) t).
  Proof.
    pose proof (qd_inst hQ q_plus_zero_ax 1 _ idpath (fun _ => t)) as d.
    rewrite fsubst_feq, subst_tplus, subst_tzero in d. exact d.
  Qed.

  Lemma qd_plus_succ (s t : term pa_sig n)
    : nd clas Γ (feq (tplus (tsucc s) t) (tsucc (tplus s t))).
  Proof.
    pose proof (qd_inst hQ q_plus_succ_ax 2 _ idpath (sub2 s t)) as d.
    rewrite fsubst_feq, !subst_tsucc, !subst_tplus in d. exact d.
  Qed.

  Lemma qd_mult_zero (t : term pa_sig n) : nd clas Γ (feq (tmult tzero t) tzero).
  Proof.
    pose proof (qd_inst hQ q_mult_zero_ax 1 _ idpath (fun _ => t)) as d.
    rewrite fsubst_feq, subst_tmult, !subst_tzero in d. exact d.
  Qed.

  Lemma qd_mult_succ (s t : term pa_sig n)
    : nd clas Γ (feq (tmult (tsucc s) t) (tplus t (tmult s t))).
  Proof.
    pose proof (qd_inst hQ q_mult_succ_ax 2 _ idpath (sub2 s t)) as d.
    rewrite fsubst_feq, subst_tplus, !subst_tmult in d. exact d.
  Qed.

  Lemma qd_cases (t : term pa_sig n)
    : nd clas Γ (forr (feq t tzero) (fex (feq (rename t fin_incl) (tsucc v0)))).
  Proof.
    pose proof (qd_inst hQ q_cases_ax 1 _ idpath (fun _ => t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq, subst_tzero in d. exact d.
  Qed.

End Open.
