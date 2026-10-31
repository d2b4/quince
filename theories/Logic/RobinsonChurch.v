(** Church's thesis for Q with its [Σ₁] condition, and [EPF] from it.
    A formula is [Δ₁] when Q proves or refutes each of its closed
    instances, and [Σ₁] when it is a block of existential quantifiers
    over a [Δ₁] formula (Definition 23); [CTQ_sigma1] is Axiom 24 as
    stated, and gives the [CTQ] of [RobinsonIncompleteness]. From
    [CTQ], the partial function [ctq_theta c] that searches Q's
    derivations for [∀y'. φ_c(x̄, y') ↔ y' = ȳ], with [φ_c] the [c]-th
    formula, is universal (Fact 25, [epf_of_ctq]); it is deterministic
    because Q is consistent ([RobinsonModel]). So Theorems 29 and 30
    need [CTQ] alone, and Q itself is incomplete and undecidable under
    [CTQ] ([robinson_incomplete_ctq], [robinson_undecidable_ctq]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18: Definition 23, Axiom 24 and Fact 25,
    p. 30:10, and Theorems 29 and 30, p. 30:11.

    Contents:
    1. [Δ₁] and [Σ₁] formulas, and [CTQ] with its condition
    2. Fact 25: [EPF] from [CTQ]
    3. Essential incompleteness under [CTQ] alone

    Layer: Logic.
    Dependencies: Robinson, RobinsonModel, RobinsonEnum,
    RobinsonIncompleteness, Undecidability, FormalSystem,
    SyntheticComputability, NdCheck, FormEnum, NaturalDeduction, Syntax;
    Combinatorics Maybe; Hierarchy FinSets, DiagonalSum; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets DiagonalSum.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax NaturalDeduction SyntheticComputability FormalSystem.
From Quince.Logic Require Import FormEnum Undecidability Robinson RobinsonIncompleteness.
From Quince.Logic Require Import NdCheck RobinsonModel RobinsonEnum.

Local Open Scope nat_scope.

(** * 1. [Δ₁] and [Σ₁] formulas, and [CTQ] with its condition *)

(** Q proves or refutes every closed instance. *)
Definition delta1 {n : nat} (φ : form pa_sig n) : Type
  := forall σ : Fin n -> term pa_sig 0,
       hor (tprv robinson (fsubst φ σ)) (tprv robinson (fneg (fsubst φ σ))).

(** [∃ … ∃ φ], with [k] quantifiers. *)
Fixpoint fexs (k : nat) {n : nat} : form pa_sig (k + n) -> form pa_sig n
  := match k return form pa_sig (k + n) -> form pa_sig n with
     | 0 => fun φ => φ
     | S k => fun φ => fexs k (fex φ)
     end.

Example fexs_one : fexs 1 (n := 0) (feq v0 tzero) = fex (feq v0 tzero) := idpath.

(** Definition 23. *)
Definition sigma1 {n : nat} (φ : form pa_sig n) : Type
  := {k : nat & {ψ : form pa_sig (k + n) & (delta1 ψ * (fexs k ψ = φ))%type}}.

Definition sigma1_delta1 {n : nat} (φ : form pa_sig n) (h : delta1 φ) : sigma1 φ
  := (0; (φ; (h, idpath))).

(** Axiom 24, as stated. *)
Definition CTQ_sigma1 : Type
  := forall f : pfun nat nat, pf_deterministic f ->
     hexists (fun φ : form pa_sig 2 =>
       (sigma1 φ * forall x y, pf_returns f x y <-> tprv robinson (ctq_capture φ x y))%type).

Definition ctq_of_ctq_sigma1 (ct : CTQ_sigma1) : CTQ
  := fun f hf => Trunc_functor (-1) (fun w => (w.1; snd w.2)) (ct f hf).

(** * 2. Fact 25: [EPF] from [CTQ] *)

Lemma if_some_true {b : Bool} {y y' : nat} (e : (if b then Some y' else None) = Some y)
  : (b = true) * (y' = y).
Proof.
  destruct b.
  - exact (idpath, some_inj e).
  - exact (Empty_rec (none_ne_some e)).
Qed.

Section Fact25.

  Context `{Funext}.

  (** Two captured values at the same input agree, since Q is
      consistent. *)
  Lemma capture_functional (φ : form pa_sig 2) (x y y' : nat)
    (p : tprv robinson (ctq_capture φ x y)) (p' : tprv robinson (ctq_capture φ x y'))
    : y' = y.
  Proof.
    pose proof (tprv_capture_inst robinson φ x y y' p) as c1.
    pose proof (tprv_capture_inst robinson φ x y' y' p') as c2.
    pose proof (tprv_mp robinson (tprv_rule1 robinson (fun Γ => nd_andE2) c2)
                  (q_refl robinson (fun _ h => h) (num y'))) as holds.
    exact (robinson_num_eq y' y
             (tprv_mp robinson (tprv_rule1 robinson (fun Γ => nd_andE1) c1) holds)).
  Qed.

  Definition q_semi : form pa_sig 0 -> nat -> Bool
    := (tprv_semi_decidable robinson robinson_enum robinson_enumerator).1.

  Definition q_semi_spec : semi_decider (fun φ => tprv robinson φ) q_semi
    := (tprv_semi_decidable robinson robinson_enum robinson_enumerator).2.

  (** On [x], a step [⟨y, s⟩] returns [y] when step [s] of Q's
      semi-decider accepts [∀y'. φ_c(x̄, y') ↔ y' = ȳ]. *)
  Definition ctq_theta (c : nat) : pfun nat nat
    := fun x k =>
         match fenum pa_fe pa_pe (m := 2) c with
         | inl φ => let '(y, s) := diag_pair k in
                    if q_semi (ctq_capture φ x y) s then Some y else None
         | inr _ => None
         end.

  Example ctq_theta_zero (x : nat) : ctq_theta 0 x 0 = None := idpath.

  Lemma ctq_theta_det (c : nat) : pf_deterministic (ctq_theta c).
  Proof.
    intros x k k' y y' e e'. unfold ctq_theta in e, e'.
    destruct (fenum pa_fe pa_pe c) as [φ|u].
    - destruct (diag_pair k) as [z s], (diag_pair k') as [z' s'].
      destruct (if_some_true e) as [hb ez], (if_some_true e') as [hb' ez'].
      destruct ez, ez'.
      exact (capture_functional φ x z' z (snd (q_semi_spec _) (tr (s'; hb')))
               (snd (q_semi_spec _) (tr (s; hb)))).
    - exact (Empty_rec (none_ne_some e)).
  Qed.

  Lemma ctq_theta_returns (c : nat) (φ : form pa_sig 2) (hc : fenum pa_fe pa_pe c = just φ)
    (x y : nat) : pf_returns (ctq_theta c) x y <-> tprv robinson (ctq_capture φ x y).
  Proof.
    split.
    - apply Trunc_rec. intros [k e]. unfold ctq_theta in e. rewrite hc in e.
      destruct (diag_pair k) as [z s]. destruct (if_some_true e) as [hb ez]. destruct ez.
      exact (snd (q_semi_spec _) (tr (s; hb))).
    - intro p. pose proof (fst (q_semi_spec _) p) as h. strip_truncations.
      destruct h as [s hs]. apply tr. exists (pair_code y s).
      unfold ctq_theta. rewrite hc, diag_pair_code.
      exact (ap (fun b : Bool => if b then Some y else None) hs).
  Qed.

  (** Fact 25. *)
  Definition epf_of_ctq (ct : CTQ) : EPF.
  Proof.
    refine (Build_EPF ctq_theta ctq_theta_det _).
    intros f hf. pose proof (ct f hf) as h. strip_truncations. destruct h as [φ hφ].
    pose proof (fenum_hits pa_fe pa_pe pa_fe_hits pa_pe_hits φ) as hc.
    strip_truncations. destruct hc as [c hc].
    apply tr. exists c. intros x y. split.
    - intro p. exact (snd (hφ x y) (fst (ctq_theta_returns c φ hc x y) p)).
    - intro p. exact (snd (ctq_theta_returns c φ hc x y) (fst (hφ x y) p)).
  Defined. (* data: the universal function is the result *)

End Fact25.

(** * 3. Essential incompleteness under [CTQ] alone *)

Section UnderCTQ.

  Context `{Funext} (ct : CTQ).

  (** Theorem 29 under [CTQ]. *)
  Theorem robinson_essentially_incomplete_ctq (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (e : nat -> option (form pa_sig 0)) (he : enumerator (fun φ => T φ) e)
    : hexists (fun φ => fs_independent fneg (tprv T) φ).
  Proof.
    exact (@robinson_essentially_incomplete_enum _ (epf_of_ctq ct) ct T hQ hcons e he).
  Qed.

  (** Theorem 30 under [CTQ]. *)
  Theorem robinson_essentially_undecidable_ctq (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (d : form pa_sig 0 -> Bool) (hd : decider (fun φ => tprv T φ) d) : Empty.
  Proof.
    exact (@robinson_essentially_undecidable _ (epf_of_ctq ct) ct T hQ hcons d hd).
  Qed.

  Corollary robinson_incomplete_ctq : hexists (fun φ => fs_independent fneg (tprv robinson) φ).
  Proof.
    exact (@robinson_incomplete _ (epf_of_ctq ct) ct robinson_consistent).
  Qed.

  Corollary robinson_undecidable_ctq (d : form pa_sig 0 -> Bool)
    (hd : decider (fun φ => tprv robinson φ) d) : Empty.
  Proof.
    exact (robinson_essentially_undecidable_ctq robinson (fun _ h => h) robinson_consistent d hd).
  Qed.

End UnderCTQ.
