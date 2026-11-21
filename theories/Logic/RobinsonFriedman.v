(** Q's classical derivations of positive sentences are true in ℕ.
    [tprv] is classical, and [robinson_sound_ggn] reaches ℕ only
    through the Gödel–Gentzen translation, which gives a positive
    sentence's truth only doubly negated. Friedman's translation reads
    [⊥] as an arbitrary proposition [A]: ℕ with each equation read as
    [x = y ∨ A] ([nat_fmodel]) is an exploding model for [A]
    ([fmodel_texploding]) in which Q's axioms hold translated
    ([tsat_fggn_q_axiom]), so whatever Q derives holds translated there
    ([robinson_sound_friedman]). For a positive formula the translation
    gives [(ℕ ⊨ φ → A) → A] ([fggn_positive]), and [A := ℕ ⊨ φ] gives
    [ℕ ⊨ φ] ([sigma1_sound_positive]).

    Original, following Kirst and Hermes, "Synthetic undecidability
    and incompleteness of first-order axiom systems in Coq", J. Autom.
    Reason. 67:13 (2023), section 5, Definition 29 to Theorem 34,
    pp. 12-13, where the translation adds a predicate [F] for [⊥];
    here [⊥] is read as [A] in the model ([tsat]'s second argument).
    Theorem 34 takes any axiomatisation extending [Q'] whose
    translation holds in ℕ; here Q alone, and only the step from a
    classical derivation to truth in ℕ; the reduction from [H10] and
    the consequence for completeness are in [Logic/QPrimeH10].

    Contents:
    1. ℕ with equations up to [A]
    2. Q's axioms hold, translated
    3. Soundness for positive sentences

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets ListLength.
From Quince.Logic Require Import Syntax TarskiModel TarskiSound TarskiFull
  NegativeFragment Robinson RobinsonModel SigmaCompleteness.

Local Open Scope nat_scope.

(** * 1. ℕ with equations up to [A] *)

(** The functions of [nat_model]; an equation holds when its sides
    are equal or [A] holds. *)
Definition nat_fmodel (A : HProp) : TarskiStructure pa_sig nat
  := Build_TarskiStructure pa_sig nat (sfunc nat_model)
       (fun P xs => Build_HProp (hor (xs (inl (inr tt)) = xs (inr tt)) A)).

(** Terms denote as in [nat_model]. *)
Example teval_fmodel (A B : HProp) {m : nat} (t : term pa_sig m) (ρ : Fin m -> nat)
  : teval (nat_fmodel A) A t ρ = teval nat_model B t ρ
  := idpath.

Example tsat_fmodel_bot (A : HProp) (ρ : Fin 0 -> nat)
  : tsat (nat_fmodel A) A fbot ρ = A
  := idpath.

Lemma fmodel_texploding (A : HProp) : TExploding (nat_fmodel A) A.
Proof.
  intros m φ. induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                             | m φ IH | m φ IH]; intros ρ a; cbn.
  - exact a.
  - exact (tr (inr a)).
  - intros _. exact (IHψ ρ a).
  - exact (IHφ ρ a, IHψ ρ a).
  - exact (tr (inl (IHφ ρ a))).
  - intro d. exact (IH _ a).
  - exact (tr (0; IH _ a)).
Qed.

(** * 2. Q's axioms hold, translated *)

(** [X] doubly negated, with [A] for [⊥]. *)
Definition fdn (A : HProp) (X : Type) : Type := (hor X A -> A) -> A.

Example fdn_atom (A : HProp) (ρ : Fin 0 -> nat)
  : tsat (nat_fmodel A) A (fneg (fneg (feq (n := 0) tzero tzero))) ρ = fdn A (0 = 0)
  := idpath.

Lemma fdn_ret (A : HProp) {X : Type} (x : X) : fdn A X.
Proof.
  intro k. exact (k (tr (inl x))).
Qed.

Lemma fdn_map (A : HProp) {X Y : Type} (f : X -> Y) : fdn A X -> fdn A Y.
Proof.
  intros h k. apply h. intro m. strip_truncations. destruct m as [x | a].
  - exact (k (tr (inl (f x)))).
  - exact a.
Qed.

Lemma fdn_map2 (A : HProp) {X Y Z : Type} (f : X -> Y -> Z)
  : fdn A X -> fdn A Y -> fdn A Z.
Proof.
  intros h1 h2 k. apply h1. intro m1. strip_truncations. destruct m1 as [x | a]; [| exact a].
  exact (fdn_map A (f x) h2 k).
Qed.

Lemma tsat_fggn_q_axiom (A : HProp) (a : q_ax) (ρ : Fin 0 -> nat)
  : tsat (nat_fmodel A) A (ggn (q_axiom a)) ρ.
Proof.
  destruct a; cbn.
  - intro x. exact (fdn_ret A idpath).
  - intros x y. exact (fdn_map A (fun p => p^)).
  - intros x y z. exact (fdn_map2 A (fun p q => p @ q)).
  - intros x y. exact (fdn_map A (ap S)).
  - intros w x y z. exact (fdn_map2 A (ap011 nat_add)).
  - intros w x y z. exact (fdn_map2 A (ap011 nat_mul)).
  - intros x y. exact (fdn_map A (ap nat_pred)).
  - intros x h. apply h. intro m. strip_truncations. destruct m as [p | a]; [| exact a].
    exact (Empty_rec (transport (fun j => match j with 0 => Empty | S _ => Unit end) p tt)).
  - intro x. exact (fdn_ret A idpath).
  - intros x y. exact (fdn_ret A idpath).
  - intro x. exact (fdn_ret A idpath).
  - intros x y. exact (fdn_ret A idpath).
  - intros x [h1 h2]. destruct x as [|x].
    + exact (h1 (fdn_ret A idpath)).
    + exact (h2 (fun f => f x (fdn_ret A idpath))).
Qed.

(** * 3. Soundness for positive sentences *)

Section Sound.

  Context `{Funext}.

  (** What Q derives holds translated, for every reading [A] of [⊥]. *)
  Theorem robinson_sound_friedman (A : HProp) (φ : form pa_sig 0) (p : tprv robinson φ)
    (ρ : Fin 0 -> nat)
    : merely (tsat (nat_fmodel A) A (ggn φ) ρ).
  Proof.
    strip_truncations. destruct p as [Γ [hΓ d]].
    pose proof (inlist_merely_choice (fun ψ => {a : q_ax & q_axiom a = ψ}) Γ hΓ) as hc.
    strip_truncations. apply tr.
    refine (tarski_sound_intu (nat_fmodel A) A (fmodel_texploding A)
              (fst (ggn_correct Γ φ) d) ρ _).
    intros ψ i. destruct (inlist_map' ggn Γ ψ i) as [χ [e j]]. destruct e.
    destruct (hc χ j) as [a q]. destruct q.
    exact (tsat_fggn_q_axiom A a ρ).
  Qed.

  (** A positive formula's translation gives its truth, up to [A]. *)
  Lemma fggn_positive (A : HProp) {m : nat} (φ : form pa_sig m) (h : fpositive φ)
    (ρ : Fin m -> nat)
    : tsat (nat_fmodel A) A (ggn φ) ρ -> (nsat φ ρ -> A) -> A.
  Proof.
    revert ρ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros ρ s k; cbn in h, s |- *.
    - exact s.
    - apply s. intro e. strip_truncations. destruct e as [e | a]; [exact (k e) | exact a].
    - destruct h.
    - exact (IHφ (fst h) ρ (fst s) (fun a => IHψ (snd h) ρ (snd s) (fun b => k (a, b)))).
    - apply s. split.
      + intro g. exact (IHφ (fst h) ρ g (fun a => k (tr (inl a)))).
      + intro g. exact (IHψ (snd h) ρ g (fun b => k (tr (inr b)))).
    - destruct h.
    - apply s. intros d g. exact (IH h _ g (fun a => k (tr (d; a)))).
  Qed.

  (** A positive sentence Q derives is true in ℕ. *)
  Theorem sigma1_sound_positive (φ : form pa_sig 0) (h : fpositive φ) (p : tprv robinson φ)
    (ρ : Fin 0 -> nat)
    : nsat φ ρ.
  Proof.
    pose (A := @Build_HProp (nsat φ ρ) (ishprop_tsat _ _ φ ρ)).
    exact (Trunc_rec (X := A) (fun s => fggn_positive A φ h ρ s idmap)
             (robinson_sound_friedman A φ p ρ)).
  Qed.

End Sound.
