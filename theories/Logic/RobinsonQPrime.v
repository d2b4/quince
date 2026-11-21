(** [Q′], the four defining equations of addition and multiplication,
    and what they derive. The syntax has no built-in equality, so [Q′]
    ([qprime]) carries the equality axioms of Q (reflexivity, symmetry,
    transitivity, congruence for the three operations) beside the four;
    it lacks Q's injectivity, disjointness and case distinction
    ([qprime_robinson]). From [Q′]'s axioms alone, as a context
    ([qpctx]), numerals add and multiply ([qpd_num_plus],
    [qpd_num_mult]) and a term with numerals for its variables equals
    the numeral of its value ([qpd_teval]), intuitionistically. The
    reduction of [H10] built on them is [Logic/QPrimeH10].

    Original, following Kirst and Hermes, "Synthetic undecidability and
    incompleteness of first-order axiom systems in Coq", ITP 2021,
    LIPIcs 193, 23:1-23:20, section 4: the list [Q′] (p. 23:7) and
    Lemma 22 (p. 23:9). The extended version, J. Autom. Reason. 67:13
    (2023), read later in its rendered pp. 9 and 11, gives [Q′] on
    p. 9 and numbers Lemma 22 as Lemma 23 (p. 11). Derivations are
    [nd intu] from [qpctx] at scope 0: once numerals are substituted
    every term is closed.

    Contents:
    1. The axioms of [Q′]
    2. Derivations from them

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiModel TarskiOpen Robinson
  RobinsonModel RobinsonOpen RobinsonLeibniz SigmaCompletenessFull.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The axioms of [Q′] *)

Inductive qp_ax :=
| qp_refl_ax | qp_sym_ax | qp_trans_ax
| qp_succ_cong_ax | qp_plus_cong_ax | qp_mult_cong_ax
| qp_plus_zero_ax | qp_plus_succ_ax | qp_mult_zero_ax | qp_mult_succ_ax.

(** Each axiom of [Q′] is one of Q. *)
Definition qp_q (a : qp_ax) : q_ax
  := match a with
     | qp_refl_ax => q_refl_ax
     | qp_sym_ax => q_sym_ax
     | qp_trans_ax => q_trans_ax
     | qp_succ_cong_ax => q_succ_cong_ax
     | qp_plus_cong_ax => q_plus_cong_ax
     | qp_mult_cong_ax => q_mult_cong_ax
     | qp_plus_zero_ax => q_plus_zero_ax
     | qp_plus_succ_ax => q_plus_succ_ax
     | qp_mult_zero_ax => q_mult_zero_ax
     | qp_mult_succ_ax => q_mult_succ_ax
     end.

Definition qp_axiom (a : qp_ax) : form pa_sig 0 := q_axiom (qp_q a).

Definition qprime : theory := fun φ => hexists (fun a => qp_axiom a = φ).

Definition qp_axs : list qp_ax
  := qp_refl_ax :: qp_sym_ax :: qp_trans_ax :: qp_succ_cong_ax :: qp_plus_cong_ax
     :: qp_mult_cong_ax :: qp_plus_zero_ax :: qp_plus_succ_ax :: qp_mult_zero_ax
     :: qp_mult_succ_ax :: nil.

Definition qp_axs_in (a : qp_ax) : InList a qp_axs.
Proof.
  destruct a; cbn; repeat (first [exact (inl idpath) | right]).
Defined. (* data: the position in the list *)

(** [Q′]'s axioms as a context. *)
Definition qpctx : list (form pa_sig 0) := list_map qp_axiom qp_axs.

Example qpctx_length : length qpctx = 10 := idpath.

Example qp_axiom_plus_zero : qp_axiom qp_plus_zero_ax = fall (feq (tplus tzero v0) v0)
  := idpath.

Lemma qprime_robinson (φ : form pa_sig 0) : qprime φ -> robinson φ.
Proof.
  apply Trunc_functor. intros [a e]. exact (qp_q a; e).
Qed.

(** * 2. Derivations from them *)

Section Derive.

  Context `{Funext}.

  Definition qpd_ax (a : qp_ax) : nd intu qpctx (qp_axiom a)
    := nd_ax (inlist_map qp_axiom qp_axs a (qp_axs_in a)).

  (** An axiom with [k] universal quantifiers, at any closed terms. *)
  Definition qpd_inst (a : qp_ax) (k : nat) (φ : form pa_sig k)
    (e : qp_axiom a = fall_close k φ) (σ : Fin k -> term pa_sig 0)
    : nd intu qpctx (fsubst φ σ)
    := nd_fall_close intu φ (fun x => Empty_rec x)
         (transport (fun ψ => nd intu qpctx ψ) ((fclose_closed _)^ @ ap fclose e)
            (qpd_ax a)) σ.

  Lemma qpd_refl (t : term pa_sig 0) : nd intu qpctx (feq t t).
  Proof.
    pose proof (qpd_inst qp_refl_ax 1 _ idpath (fun _ => t)) as d.
    rewrite fsubst_feq in d. exact d.
  Qed.

  Lemma qpd_sym {s t : term pa_sig 0} : nd intu qpctx (feq s t) -> nd intu qpctx (feq t s).
  Proof.
    pose proof (qpd_inst qp_sym_ax 2 _ idpath (sub2 s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d. exact (nd_impE d).
  Qed.

  Lemma qpd_trans {r s t : term pa_sig 0}
    : nd intu qpctx (feq r s) -> nd intu qpctx (feq s t) -> nd intu qpctx (feq r t).
  Proof.
    pose proof (qpd_inst qp_trans_ax 3 _ idpath (sub3 r s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d.
    intros p q. exact (nd_impE (nd_impE d p) q).
  Qed.

  Lemma qpd_succ_cong {s t : term pa_sig 0}
    : nd intu qpctx (feq s t) -> nd intu qpctx (feq (tsucc s) (tsucc t)).
  Proof.
    pose proof (qpd_inst qp_succ_cong_ax 2 _ idpath (sub2 s t)) as d.
    cbn [fsubst] in d. rewrite !fsubst_feq in d. exact (nd_impE d).
  Qed.

  Lemma qpd_plus_cong {a b c d : term pa_sig 0}
    : nd intu qpctx (feq a b) -> nd intu qpctx (feq c d)
      -> nd intu qpctx (feq (tplus a c) (tplus b d)).
  Proof.
    pose proof (qpd_inst qp_plus_cong_ax 4 _ idpath (sub4 a b c d)) as e.
    cbn [fsubst] in e. rewrite !fsubst_feq, !subst_tplus in e.
    intros p q. exact (nd_impE (nd_impE e p) q).
  Qed.

  Lemma qpd_mult_cong {a b c d : term pa_sig 0}
    : nd intu qpctx (feq a b) -> nd intu qpctx (feq c d)
      -> nd intu qpctx (feq (tmult a c) (tmult b d)).
  Proof.
    pose proof (qpd_inst qp_mult_cong_ax 4 _ idpath (sub4 a b c d)) as e.
    cbn [fsubst] in e. rewrite !fsubst_feq, !subst_tmult in e.
    intros p q. exact (nd_impE (nd_impE e p) q).
  Qed.

  Lemma qpd_plus_zero (t : term pa_sig 0) : nd intu qpctx (feq (tplus tzero t) t).
  Proof.
    pose proof (qpd_inst qp_plus_zero_ax 1 _ idpath (fun _ => t)) as d.
    rewrite fsubst_feq, subst_tplus, subst_tzero in d. exact d.
  Qed.

  Lemma qpd_plus_succ (s t : term pa_sig 0)
    : nd intu qpctx (feq (tplus (tsucc s) t) (tsucc (tplus s t))).
  Proof.
    pose proof (qpd_inst qp_plus_succ_ax 2 _ idpath (sub2 s t)) as d.
    rewrite fsubst_feq, !subst_tsucc, !subst_tplus in d. exact d.
  Qed.

  Lemma qpd_mult_zero (t : term pa_sig 0) : nd intu qpctx (feq (tmult tzero t) tzero).
  Proof.
    pose proof (qpd_inst qp_mult_zero_ax 1 _ idpath (fun _ => t)) as d.
    rewrite fsubst_feq, subst_tmult, !subst_tzero in d. exact d.
  Qed.

  Lemma qpd_mult_succ (s t : term pa_sig 0)
    : nd intu qpctx (feq (tmult (tsucc s) t) (tplus t (tmult s t))).
  Proof.
    pose proof (qpd_inst qp_mult_succ_ax 2 _ idpath (sub2 s t)) as d.
    rewrite fsubst_feq, subst_tplus, !subst_tmult in d. exact d.
  Qed.

  (** Lemma 22: numerals add and multiply in [Q′]. *)
  Lemma qpd_num_plus (a b : nat)
    : nd intu qpctx (feq (tplus (num a) (num b)) (num (a + b))).
  Proof.
    induction a as [|a IH].
    - exact (qpd_plus_zero _).
    - exact (qpd_trans (qpd_plus_succ _ _) (qpd_succ_cong IH)).
  Qed.

  Lemma qpd_num_mult (a b : nat)
    : nd intu qpctx (feq (tmult (num a) (num b)) (num (a * b))).
  Proof.
    induction a as [|a IH].
    - exact (qpd_mult_zero _).
    - refine (qpd_trans (qpd_mult_succ _ _) _).
      exact (qpd_trans (qpd_plus_cong (qpd_refl _) IH) (qpd_num_plus _ _)).
  Qed.

  (** A term with numerals for its variables is equal in [Q′] to the
      numeral of its value. *)
  Lemma qpd_teval {m : nat} (t : term pa_sig m) (ρ : Fin m -> nat)
    : nd intu qpctx (feq (subst t (fun x => num (ρ x)))
                         (num (teval nat_model (Build_HProp Empty) t ρ))).
  Proof.
    induction t as [m x | m c ts IH].
    - exact (qpd_refl _).
    - destruct c; cbn.
      + rewrite top_zero_eta. exact (qpd_refl _).
      + rewrite top_succ_eta. exact (qpd_succ_cong (IH _ ρ)).
      + rewrite top_plus_eta.
        exact (qpd_trans (qpd_plus_cong (IH _ ρ) (IH _ ρ)) (qpd_num_plus _ _)).
      + rewrite top_mult_eta.
        exact (qpd_trans (qpd_mult_cong (IH _ ρ) (IH _ ρ)) (qpd_num_mult _ _)).
  Qed.

  (** A derivation from [qpctx] is one from [Q′]. *)
  Lemma iprv_of_qpd {φ : form pa_sig 0} (d : nd intu qpctx φ) : iprv qprime φ.
  Proof.
    apply tr. exists qpctx. split; [| exact d].
    intros ψ i. destruct (inlist_map' _ _ _ i) as [a [e _]]. exact (tr (a; e)).
  Qed.

End Derive.
