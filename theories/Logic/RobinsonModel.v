(** The standard model of arithmetic, and the consistency of Robinson
    arithmetic. [nat_model] interprets the symbols of [pa_sig] on
    [nat], with equality as paths; since HoTT's addition and
    multiplication recur on their first argument, Q's defining
    equations hold by computation. Derivations are classical, and
    [nat] satisfies Peirce's law only for decidable formulas, so
    soundness goes through the Gödel–Gentzen translation [ggn]: every
    axiom of Q holds translated ([tsat_ggn_q_axiom]), so whatever Q
    derives holds translated ([robinson_sound_ggn]). Hence Q does not
    derive [⊥] ([robinson_consistent]), and an equation of numerals Q
    derives is true ([robinson_num_eq]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, p. 30:5, where the standard model is named and
    Q's axioms are given in prose.

    Contents:
    1. The standard model
    2. Q's axioms hold, translated
    3. Soundness and consistency

    Layer: Logic.
    Dependencies: Robinson, TarskiModel, TarskiSound, NegativeFragment,
    NaturalDeduction, Syntax; TypeTheory Binding; Hierarchy FinSets,
    List, ListLength; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiModel TarskiSound.
From Quince.Logic Require Import NegativeFragment Robinson.

Local Open Scope nat_scope.

(** * 1. The standard model *)

Definition nat_model : TarskiStructure pa_sig nat
  := Build_TarskiStructure pa_sig nat
       (fun f => match f return (Fin (@fol_func_arity pa_sig f) -> nat) -> nat with
                 | pa_zero => fun _ => 0
                 | pa_succ => fun xs => S (xs (inr tt))
                 | pa_plus => fun xs => xs (inl (inr tt)) + xs (inr tt)
                 | pa_mult => fun xs => xs (inl (inr tt)) * xs (inr tt)
                 end)
       (fun P xs => Build_HProp (xs (inl (inr tt)) = xs (inr tt))).

Example nat_model_two_plus_two (ρ : Fin 0 -> nat)
  : teval nat_model (Build_HProp Empty) (tplus (num 2) (num 2)) ρ = 4
  := idpath.

Lemma teval_num (A : HProp) {m : nat} (k : nat) (ρ : Fin m -> nat)
  : teval nat_model A (num k) ρ = k.
Proof.
  induction k as [|k IH]; [reflexivity | exact (ap S IH)].
Qed.

(** * 2. Q's axioms hold, translated *)

Lemma tsat_ggn_q_axiom (a : q_ax) (ρ : Fin 0 -> nat)
  : tsat nat_model (Build_HProp Empty) (ggn (q_axiom a)) ρ.
Proof.
  destruct a; cbn.
  - intros x k. exact (k idpath).
  - intros x y h k. exact (h (fun p => k p^)).
  - intros x y z h1 h2 k. exact (h1 (fun p => h2 (fun q => k (p @ q)))).
  - intros x y h k. exact (h (fun p => k (ap S p))).
  - intros w x y z h1 h2 k. exact (h1 (fun p => h2 (fun q => k (ap011 nat_add p q)))).
  - intros w x y z h1 h2 k. exact (h1 (fun p => h2 (fun q => k (ap011 nat_mul p q)))).
  - intros x y h k. exact (h (fun p => k (ap nat_pred p))).
  - intros x h. apply h. intro p.
    exact (transport (fun j => match j with 0 => Empty | S _ => Unit end) p tt).
  - intros x k. exact (k idpath).
  - intros x y k. exact (k idpath).
  - intros x k. exact (k idpath).
  - intros x y k. exact (k idpath).
  - intros x [h1 h2]. destruct x as [|x].
    + exact (h1 (fun k => k idpath)).
    + exact (h2 (fun f => f x (fun k => k idpath))).
Qed.

(** * 3. Soundness and consistency *)

(** A list's members each merely have a witness, so merely all at once. *)
Lemma inlist_merely_choice {X : Type} (P : X -> Type) (l : list X)
  (h : forall x, InList x l -> merely (P x)) : merely (forall x, InList x l -> P x).
Proof.
  induction l as [|x l IH].
  - exact (tr (fun y (i : Empty) => Empty_rec i)).
  - pose proof (h x (inl idpath)) as hx. pose proof (IH (fun y i => h y (inr i))) as hl.
    strip_truncations. apply tr. intros y [p|i].
    + exact (transport P p hx).
    + exact (hl y i).
Qed.

Section Sound.

  Context `{Funext}.

  Theorem robinson_sound_ggn (φ : form pa_sig 0) (p : tprv robinson φ) (ρ : Fin 0 -> nat)
    : merely (tsat nat_model (Build_HProp Empty) (ggn φ) ρ).
  Proof.
    strip_truncations. destruct p as [Γ [hΓ d]].
    pose proof (inlist_merely_choice (fun ψ => {a : q_ax & q_axiom a = ψ}) Γ hΓ) as hc.
    strip_truncations. apply tr.
    refine (tarski_sound_intu nat_model (Build_HProp Empty) (standard_texploding _ _ idmap)
              (fst (ggn_correct Γ φ) d) ρ _).
    intros ψ i. destruct (inlist_map' ggn Γ ψ i) as [χ [e j]]. destruct e.
    destruct (hc χ j) as [a q]. destruct q.
    exact (tsat_ggn_q_axiom a ρ).
  Qed.

  (** Q is consistent. *)
  Theorem robinson_consistent : tprv robinson fbot -> Empty.
  Proof.
    intro p. exact (Trunc_rec idmap (robinson_sound_ggn fbot p (fun i => Empty_rec i))).
  Qed.

  (** An equation of numerals that Q derives is true. *)
  Theorem robinson_num_eq (a b : nat) (p : tprv robinson (feq (num a) (num b))) : a = b.
  Proof.
    destruct (dec_paths a b) as [e|ne]; [exact e|].
    refine (Trunc_rec _ (robinson_sound_ggn _ p (fun i => Empty_rec i))).
    intro h. apply Empty_rec, h. intro q. cbn in q.
    exact (ne ((teval_num _ a _)^ @ q @ teval_num _ b _)).
  Qed.

End Sound.
