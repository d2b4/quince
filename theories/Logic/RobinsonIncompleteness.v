(** Essential incompleteness and undecidability of Robinson arithmetic
    under Church's thesis for Q. [CTQ] says that every deterministic
    partial function [f] on [nat] is captured by a formula [φ(x, y)]:
    [f x ↓ y] exactly when Q proves [∀y'. φ(x̄, y') ↔ y' = ȳ]. Two
    disjoint semi-decidable predicates on [nat] are then strongly
    separated in Q by [φ(x̄, 1̄)], for [φ] capturing their partial
    decider ([strongly_separable]). With [EPF] the two halves of the
    self-halting problem are such a pair, so every consistent theory
    containing Q with a semi-decidable derivability has an independent
    sentence ([robinson_essentially_incomplete]), and no consistent
    theory containing Q is decidable
    ([robinson_essentially_undecidable]).

    [CTQ] is taken without the paper's condition that the capturing
    formula be [Σ₁], which no theorem here uses; the hypothesis is
    weaker for it. [EPF] is assumed beside it here; [RobinsonChurch]
    derives it from [CTQ] (Fact 25) by enumerating Q's derivations.
    Both are hypotheses, never axioms.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18: Axiom 24, Definition 27, Theorem 28
    (2), Theorems 29 and 30, pp. 30:10-30:11.

    Contents:
    1. Church's thesis for Q
    2. Strong separability
    3. Essential incompleteness and undecidability

    Layer: Logic.
    Dependencies: Robinson, Undecidability, FormalSystem,
    SyntheticComputability, Syntax, NaturalDeduction; TypeTheory
    Binding, Substitution; HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction.
From Quince.Logic Require Import SyntheticComputability FormalSystem Undecidability Robinson.

Local Open Scope nat_scope.

(** * 1. Church's thesis for Q *)

(** The formula Q must prove when [f x ↓ y]. *)
Definition ctq_capture (φ : form pa_sig 2) (x y : nat) : form pa_sig 0
  := fall (fiff (fsubst φ (sub2 (num x) v0)) (feq v0 (num y))).

(** Axiom 24, without the [Σ₁] condition. *)
Definition CTQ : Type
  := forall f : pfun nat nat, pf_deterministic f ->
     hexists (fun φ : form pa_sig 2 =>
       forall x y, pf_returns f x y <-> tprv robinson (ctq_capture φ x y)).

(** [φ(x̄, 1̄)], the separating sentence of Theorem 28 (2). *)
Definition ctq_sep (φ : form pa_sig 2) (x : nat) : form pa_sig 0
  := fsubst φ (sub2 (num x) (num 1)).

Example ctq_capture_bot (x y : nat)
  : ctq_capture fbot x y = fall (fiff fbot (feq v0 (num y))) := idpath.

Section Capture.

  Context `{Funext}.

  Example ctq_sep_feq : ctq_sep (feq v1 v0) 3 = feq (num 3) (num 1).
  Proof.
    exact (fsubst_feq _ _ _).
  Qed.

  (** The instance of [ctq_capture φ x y] at [z̄]. *)
  Lemma ctq_capture_inst (φ : form pa_sig 2) (x y z : nat)
    : finst (n := 0) (fiff (fsubst φ (sub2 (num x) v0)) (feq v0 (num y))) (num z)
      = fiff (fsubst φ (sub2 (num x) (num z))) (feq (num z) (num y)).
  Proof.
    change (fiff (n := 0) (fsubst (fsubst φ (sub2 (n := 1) (num x) v0)) (inst_sub (num z)))
                 (fsubst (feq (n := 1) v0 (num y)) (inst_sub (num z)))
            = fiff (fsubst φ (sub2 (num x) (num z))) (feq (num z) (num y))).
    rewrite fsubst_feq, subst_num, fsubst_fsubst.
    apply (ap (fun χ => fiff χ (feq (num z) (num y)))). apply fsubst_ext.
    intros [[[] | []] | []].
    - exact (subst_num x _).
    - reflexivity.
  Qed.

  Lemma tprv_capture_inst (T : theory) (φ : form pa_sig 2) (x y z : nat)
    (p : tprv T (ctq_capture φ x y))
    : tprv T (fiff (fsubst φ (sub2 (num x) (num z))) (feq (num z) (num y))).
  Proof.
    exact (transport (fun χ => tprv T χ) (ctq_capture_inst φ x y z) (tprv_allE T (num z) p)).
  Qed.

End Capture.

(** * 2. Strong separability *)

(** The partial decider of two semi-decided predicates, [1] for the
    first and [0] for the second, as in Lemma 9. *)
Definition sep_pdec (f f' : nat -> nat -> Bool) : pfun nat nat
  := fun x k => if f x k then Some 1 else if f' x k then Some 0 else None.

Example sep_pdec_even_odd
  : (sep_pdec (fun x k => if dec_paths x (k + k) then true else false)
              (fun x k => if dec_paths x (S (k + k)) then true else false) 4 2,
     sep_pdec (fun x k => if dec_paths x (k + k) then true else false)
              (fun x k => if dec_paths x (S (k + k)) then true else false) 5 2)
    = (Some 1, Some 0) := idpath.

Section Separation.

  Context (P P' : nat -> Type) (f f' : nat -> nat -> Bool)
    (hf : semi_decider P f) (hf' : semi_decider P' f')
    (disj : forall x, P x -> P' x -> Empty).

  Lemma sep_pdec_one (x : nat) (k : nat) (h : sep_pdec f f' x k = Some 1) : f x k = true.
  Proof.
    revert h. unfold sep_pdec. destruct (f x k); intro h; [reflexivity |].
    destruct (f' x k).
    - destruct (neq_nat_zero_succ _ (some_inj h)).
    - destruct (none_ne_some h).
  Qed.

  Lemma sep_pdec_zero (x : nat) (k : nat) (h : sep_pdec f f' x k = Some 0) : f' x k = true.
  Proof.
    revert h. unfold sep_pdec. destruct (f x k); intro h.
    - destruct (neq_nat_zero_succ _ (some_inj h)^).
    - destruct (f' x k); [reflexivity | destruct (none_ne_some h)].
  Qed.

  Lemma sep_pdec_values (x k : nat) (y : nat) (h : sep_pdec f f' x k = Some y)
    : (y = 1) + (y = 0).
  Proof.
    revert h. unfold sep_pdec. destruct (f x k); intro h.
    - exact (inl (some_inj h)^).
    - destruct (f' x k); [exact (inr (some_inj h)^) | destruct (none_ne_some h)].
  Qed.

  Lemma sep_pdec_deterministic : pf_deterministic (sep_pdec f f').
  Proof.
    intros x k k' y y' h h'.
    destruct (sep_pdec_values x k y h) as [e | e], (sep_pdec_values x k' y' h') as [e' | e'];
      destruct e^, e'^.
    - reflexivity.
    - destruct (disj x (snd (hf x) (tr (k; sep_pdec_one x k h)))
                  (snd (hf' x) (tr (k'; sep_pdec_zero x k' h')))).
    - destruct (disj x (snd (hf x) (tr (k'; sep_pdec_one x k' h')))
                  (snd (hf' x) (tr (k; sep_pdec_zero x k h)))).
    - reflexivity.
  Qed.

  Lemma sep_pdec_returns_one (x : nat) : P x -> pf_returns (sep_pdec f f') x 1.
  Proof.
    intro p. refine (Trunc_functor (-1) _ (fst (hf x) p)). intros [k hk].
    exists k. unfold sep_pdec. rewrite hk. reflexivity.
  Qed.

  Lemma sep_pdec_returns_zero (x : nat) : P' x -> pf_returns (sep_pdec f f') x 0.
  Proof.
    intro p. refine (Trunc_functor (-1) _ (fst (hf' x) p)). intros [k hk].
    exists k. unfold sep_pdec. recall (f x k) as b eqn:E. rewrite E. destruct b.
    - destruct (disj x (snd (hf x) (tr (k; E))) p).
    - rewrite hk. reflexivity.
  Qed.

  (** Theorem 28 (2), with Definition 17 for Definition 27: two
      disjoint semi-decidable predicates are strongly separated in Q. *)
  Theorem strongly_separable `{Funext} (ct : CTQ)
    : hexists (fun r : nat -> form pa_sig 0 => strongly_separates fneg (tprv robinson) P P' r).
  Proof.
    refine (Trunc_functor (-1) _ (ct _ sep_pdec_deterministic)). intros [φ hφ].
    exists (ctq_sep φ). intro x. split; intro p.
    - pose proof (tprv_capture_inst robinson φ x 1 1 (fst (hφ x 1) (sep_pdec_returns_one x p)))
        as q.
      exact (tprv_mp robinson (tprv_rule1 robinson (fun Γ => nd_andE2) q)
               (q_refl robinson (fun _ a => a) (num 1))).
    - pose proof (tprv_capture_inst robinson φ x 0 1 (fst (hφ x 0) (sep_pdec_returns_zero x p)))
        as q.
      exact (tprv_contra robinson (tprv_rule1 robinson (fun Γ => nd_andE1) q)
               (q_succ_neq_zero robinson (fun _ a => a) 0)).
  Qed.

End Separation.

(** * 3. Essential incompleteness and undecidability *)

Section Essential.

  Context `{Funext} `{EPF} (ct : CTQ).

  Lemma self_halt_val_disjoint (x : nat)
    : self_halt_val epf_theta 1 x -> self_halt_val epf_theta 0 x -> Empty.
  Proof.
    intros p q.
    exact (neq_nat_zero_succ _ (pf_returns_unique _ (epf_theta_det x) x 1%nat 0%nat p q)^).
  Qed.

  Lemma robinson_separates_halves
    : hexists (fun r : nat -> form pa_sig 0 =>
        strongly_separates fneg (tprv robinson)
          (self_halt_val epf_theta 1) (self_halt_val epf_theta 0) r).
  Proof.
    exact (strongly_separable _ _ _ _ (semi_decider_self_halt_val epf_theta 1)
             (semi_decider_self_halt_val epf_theta 0) self_halt_val_disjoint ct).
  Qed.

  (** Theorem 29: a consistent theory containing Q, with a
      semi-decidable derivability, has an independent sentence. *)
  Theorem robinson_essentially_incomplete (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (hsemi : {f : form pa_sig 0 -> nat -> Bool & semi_decider (fun φ => tprv T φ) f})
    : hexists (fun φ => fs_independent fneg (tprv T) φ).
  Proof.
    pose proof (isformalsystem_theory T hcons hsemi) as hT.
    refine (Trunc_rec _ robinson_separates_halves). intros [r hr].
    exact (goedel_rosser fneg (tprv robinson) (tprv T) r hr (fun φ => tprv_mono robinson T hQ)).
  Qed.

  (** Theorem 30: no consistent theory containing Q is decidable. *)
  Theorem robinson_essentially_undecidable (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (d : form pa_sig 0 -> Bool) (hd : decider (fun φ => tprv T φ) d) : Empty.
  Proof.
    assert (hsemi : semi_decider (fun φ => tprv T φ) (fun φ _ => d φ)).
    { intro φ. split.
      - intro p. exact (tr (0; fst (hd φ) p)).
      - apply Trunc_rec. intros [_ e]. exact (snd (hd φ) e). }
    pose proof (isformalsystem_theory T hcons (_; hsemi)) as hT.
    refine (Trunc_rec _ robinson_separates_halves). intros [r hr].
    exact (essential_undecidability fneg (tprv robinson) (tprv T) r hr
             (fun φ => tprv_mono robinson T hQ) d hd).
  Qed.

End Essential.
