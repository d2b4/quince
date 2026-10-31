(** Formal systems and the abstract incompleteness theorem without
    Church's thesis. A formal system is a type of sentences with a
    negation and a semi-decidable, consistent provability
    ([IsFormalSystem]). Running the semi-decider on [φ] and on [¬φ]
    together is a deterministic partial decider that returns [true]
    exactly on the provable sentences and [false] exactly on the
    refutable ones ([partial_decider]); a complete system is therefore
    decidable ([complete_decidable]), and a complete extension of a
    system that weakly represents [P], sound for [P], decides [P]
    ([weak_incompleteness]). The booleans with [negb] are a complete
    formal system whose decider computes ([fs_decide_bool]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18: Definitions 7, 8 and 11, Lemma 9,
    Fact 10 and Theorem 12, pp. 30:6-30:7.

    Contents:
    1. Formal systems and the partial decider
    2. Weak incompleteness
    3. A formal system of booleans

    Layer: Logic.
    Dependencies: SyntheticComputability; Combinatorics BoundedSearch;
    HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Logic Require Import SyntheticComputability.

Local Open Scope nat_scope.

(** * 1. Formal systems and the partial decider *)

(** Definition 7: sentences [S], a negation, and a semi-decidable,
    consistent provability. *)
Class IsFormalSystem (S : Type) (neg : S -> S) (prv : S -> HProp) := {
  fs_semidec : {f : S -> nat -> Bool & semi_decider (fun φ => prv φ) f} ;
  fs_consistent : forall φ, prv φ -> prv (neg φ) -> Empty }.

Section FormalSystem.

  Context {S : Type} (neg : S -> S) (prv : S -> HProp) `{!IsFormalSystem S neg prv}.

  (** Definition 8. *)
  Definition fs_complete : Type := forall φ, prv φ + prv (neg φ).

  Definition fs_independent (φ : S) : Type := (prv φ -> Empty) * (prv (neg φ) -> Empty).

  Definition fs_semi : S -> nat -> Bool := (@fs_semidec S neg prv _).1.

  Definition fs_semi_spec (φ : S) : prv φ <-> hexists (fun k => fs_semi φ k = true)
    := (@fs_semidec S neg prv _).2 φ.

  (** Lemma 9: [φ] and [¬φ] tested at the same stage. *)
  Definition fs_pdec : pfun S Bool
    := fun φ k => if fs_semi φ k then Some true
                  else if fs_semi (neg φ) k then Some false else None.

  Lemma fs_pdec_true (φ : S) (k : nat) (h : fs_pdec φ k = Some true) : fs_semi φ k = true.
  Proof.
    unfold fs_pdec in h. destruct (fs_semi φ k); [reflexivity |].
    destruct (fs_semi (neg φ) k).
    - destruct (false_ne_true (some_inj h)).
    - destruct (none_ne_some h).
  Qed.

  Lemma fs_pdec_false (φ : S) (k : nat) (h : fs_pdec φ k = Some false)
    : fs_semi (neg φ) k = true.
  Proof.
    unfold fs_pdec in h. destruct (fs_semi φ k).
    - destruct (false_ne_true (some_inj h)^).
    - destruct (fs_semi (neg φ) k); [reflexivity | destruct (none_ne_some h)].
  Qed.

  Lemma fs_pdec_deterministic : pf_deterministic fs_pdec.
  Proof.
    intros φ k k' [|] [|] h h'.
    - reflexivity.
    - destruct (fs_consistent φ (snd (fs_semi_spec φ) (tr (k; fs_pdec_true φ k h)))
        (snd (fs_semi_spec (neg φ)) (tr (k'; fs_pdec_false φ k' h')))).
    - destruct (fs_consistent φ (snd (fs_semi_spec φ) (tr (k'; fs_pdec_true φ k' h')))
        (snd (fs_semi_spec (neg φ)) (tr (k; fs_pdec_false φ k h)))).
    - reflexivity.
  Qed.

  Lemma fs_pdec_returns_true (φ : S) : prv φ <-> pf_returns fs_pdec φ true.
  Proof.
    split.
    - intro p. refine (Trunc_functor (-1) _ (fst (fs_semi_spec φ) p)). intros [k hk].
      exists k. unfold fs_pdec. rewrite hk. reflexivity.
    - intro h. apply (snd (fs_semi_spec φ)). revert h. refine (Trunc_functor (-1) _).
      intros [k hk]. exact (k; fs_pdec_true φ k hk).
  Defined. (* computes: [fs_decide_bool] reduces through it *)

  Lemma fs_pdec_returns_false (φ : S) : prv (neg φ) <-> pf_returns fs_pdec φ false.
  Proof.
    split.
    - intro p. refine (Trunc_functor (-1) _ (fst (fs_semi_spec (neg φ)) p)). intros [k hk].
      exists k. unfold fs_pdec. recall (fs_semi φ k) as b eqn:E. rewrite E. destruct b.
      + destruct (fs_consistent φ (snd (fs_semi_spec φ) (tr (k; E))) p).
      + rewrite hk. reflexivity.
    - intro h. apply (snd (fs_semi_spec (neg φ))). revert h. refine (Trunc_functor (-1) _).
      intros [k hk]. exact (k; fs_pdec_false φ k hk).
  Defined. (* computes: [fs_decide_bool] reduces through it *)

  Theorem partial_decider
    : {d : pfun S Bool & (pf_deterministic d
        * forall φ, (prv φ <-> pf_returns d φ true) * (prv (neg φ) <-> pf_returns d φ false))%type}.
  Proof.
    exact (fs_pdec; (fs_pdec_deterministic,
                     fun φ => (fs_pdec_returns_true φ, fs_pdec_returns_false φ))).
  Defined. (* data: its first component is the partial decider *)

  (** Fact 10: completeness makes the partial decider total. *)
  Lemma fs_pdec_total (hc : fs_complete) : pf_total fs_pdec.
  Proof.
    intro φ. destruct (hc φ) as [p | p].
    - exact (tr (true; fst (fs_pdec_returns_true φ) p)).
    - exact (tr (false; fst (fs_pdec_returns_false φ) p)).
  Defined. (* computes: [fs_decide_bool] reduces through it *)

  Definition fs_decide (hc : fs_complete) : S -> Bool
    := pf_total_fun fs_pdec (fs_pdec_total hc).

  Theorem complete_decidable (hc : fs_complete) : decider (fun φ => prv φ) (fs_decide hc).
  Proof.
    intro φ. split.
    - intro p. exact (pf_returns_unique fs_pdec fs_pdec_deterministic φ _ _
                        (pf_total_fun_spec fs_pdec _ φ) (fst (fs_pdec_returns_true φ) p)).
    - intro e. apply (snd (fs_pdec_returns_true φ)).
      exact (transport (pf_returns fs_pdec φ) e (pf_total_fun_spec fs_pdec _ φ)).
  Qed.

End FormalSystem.

(** * 2. Weak incompleteness *)

(** Definition 11: [r] weakly represents [P] in [prv]. *)
Definition weakly_represents {S X : Type} (prv : S -> HProp) (P : X -> Type) (r : X -> S)
  : Type := reduction P (fun φ => prv φ) r.

(** Theorem 12: a complete extension [prv'] of a system weakly
    representing [P], sound for [P] and [r], decides [P]. *)
Theorem weak_incompleteness {S X : Type} (neg : S -> S) (prv prv' : S -> HProp)
  `{!IsFormalSystem S neg prv'} (P : X -> Type) (r : X -> S)
  (hr : weakly_represents prv P r) (ext : forall φ, prv φ -> prv' φ)
  (sound : forall x, prv' (r x) -> P x) (hc : fs_complete neg prv')
  : {d : X -> Bool & decider P d}.
Proof.
  exists (fun x => fs_decide neg prv' hc (r x)).
  refine (decider_reduction P (fun φ => prv' φ) r _ _ (complete_decidable neg prv' hc)).
  intro x. exact (fun px => ext _ (fst (hr x) px), sound x).
Defined. (* data: its first component is the decider *)

(** * 3. A formal system of booleans *)

(** The booleans, [b] provable when it is [true], negation [negb]. It is
    complete, and its decider computes. *)

Definition bool_prv (b : Bool) : HProp := Build_HProp (b = true).

Global Instance isformalsystem_bool : IsFormalSystem Bool negb bool_prv.
Proof.
  constructor.
  - exists (fun b _ => b). intro b. split.
    + intro p. exact (tr (0; p)).
    + apply Trunc_rec. exact pr2.
  - intros [|] p q; [destruct (false_ne_true q) | destruct (false_ne_true p)].
Defined. (* computes: the Examples below reduce through its semi-decider *)

Definition bool_complete : fs_complete negb bool_prv
  := fun b => match b with true => inl idpath | false => inr idpath end.

Example fs_pdec_bool : fs_pdec negb bool_prv false 0 = Some false := idpath.

Example fs_decide_bool : fs_decide negb bool_prv bool_complete false = false := idpath.
