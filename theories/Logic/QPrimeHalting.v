(** Theorem 34 of Kirst and Hermes to the halting problem. For a
    theory [T] containing [Q′] whose axioms hold in ℕ under Friedman's
    translation ([FriedmanSound]), µ-recursive self-halting reduces to
    derivability in [T] ([self_halt_theory]), through [H10]
    ([Logic/H10Undecidable]) and [Logic/QPrimeH10]'s [h10_reduction];
    so under [EPF_mu] no function decides [T]'s derivability
    ([theory_undecidable]). If [T]'s derivability is semi-decidable and
    [T] is complete, self-halting is decidable
    ([complete_decides_self_halt]), and so is the halting of Minsky
    machines ([complete_decides_mm]); under [EPF_mu] no such [T] is
    complete ([theory_incomplete]). Q is such a theory
    ([robinson_incomplete_mu]).

    Original, following Kirst and Hermes, "Synthetic undecidability and
    incompleteness of first-order axiom systems in Coq (extended
    version)", J. Autom. Reason. 67:13 (2023), Theorem 34, p. 13: "Any
    axiomatisation [A ⊇ Q′] with [ℕ ⊨ A^F] witnesses [H10 ⪯ A^{⊢c}].
    Hence, its completeness would imply the decidability of the
    halting problem." Differences: the halting problem is µ-recursive
    self-halting, undecidable under the synthetic hypothesis [EPF_mu],
    and the halting of Minsky machines, where the source means that of
    Turing machines, reduced to [H10] in works it cites; the source's
    Fact 9 asks [A] to be enumerable, here [T]'s derivability is
    semi-decidable, which an enumeration of [T] gives
    ([tprv_semi_decidable]). The incompleteness corollary
    [theory_incomplete] is the theorem's contrapositive under
    [EPF_mu].

    Contents:
    1. Self-halting to derivability
    2. Completeness decides halting

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool.
From Quince.Logic Require Import SyntheticComputability Undecidability FormalSystem Syntax
  Robinson RobinsonQPrime RobinsonEnum MuRecursiveEval MuRecursiveEnum QPrimeH10 H10Chain
  H10Undecidable.

Section Halting.

  Context `{Funext}.

  Context (T : theory) (hQ : forall φ, qprime φ -> T φ) (hF : FriedmanSound T).

(** * 1. Self-halting to derivability *)

  (** Theorem 34's reduction, extended to self-halting: code [x] halts
      on input [x] exactly when [T] derives the sentence of its
      equation. *)
  Theorem self_halt_theory
    : {r : nat -> form pa_sig 0 & reduction mu_self_halt (fun φ => tprv T φ) r}.
  Proof.
    exact (reduction_compose self_halt_h10 (h10_form; h10_reduction T hQ hF)).
  Defined. (* data: the reduction function is read off *)

  (** Under [EPF_mu], no function decides derivability in [T]. *)
  Theorem theory_undecidable (h : EPF_mu) (d : form pa_sig 0 -> Bool)
    (hd : decider (fun φ => tprv T φ) d)
    : Empty.
  Proof.
    exact (self_halt_not_decidable (H := epf_of_epf_mu h) _
             (decider_reduction _ _ _ self_halt_theory.2 d hd)).
  Qed.

(** * 2. Completeness decides halting *)

  Context (hsemi : {f : form pa_sig 0 -> nat -> Bool & semi_decider (fun φ => tprv T φ) f}).

  (** Theorem 34's last step: a complete [T] decides the halting
      problem, here µ-recursive self-halting. *)
  Theorem complete_decides_self_halt (hc : fs_complete fneg (tprv T))
    : {d : nat -> Bool & decider mu_self_halt d}.
  Proof.
    destruct (complete_decides_h10 T hQ hF hsemi hc) as [d hd].
    exact (_; decider_reduction _ _ _ self_halt_h10.2 d hd).
  Qed.

  (** The halting of Minsky machines, likewise. *)
  Theorem complete_decides_mm (hc : fs_complete fneg (tprv T))
    : {d : mm_inst -> Bool & decider mm_problem d}.
  Proof.
    destruct (complete_decides_h10 T hQ hF hsemi hc) as [d hd].
    exact (_; h10_decider_mm d hd).
  Qed.

  (** Under [EPF_mu], [T] is not complete. *)
  Theorem theory_incomplete (h : EPF_mu) (hc : fs_complete fneg (tprv T)) : Empty.
  Proof.
    destruct (complete_decides_h10 T hQ hF hsemi hc) as [d hd].
    exact (h10_undecidable h d hd).
  Qed.

End Halting.

(** Q is such a theory: under [EPF_mu], it is not complete. *)
Example robinson_incomplete_mu `{Funext} (h : EPF_mu)
  (hc : fs_complete fneg (tprv robinson))
  : Empty
  := theory_incomplete robinson qprime_robinson friedmansound_robinson
       (tprv_semi_decidable robinson robinson_enum robinson_enumerator) h hc.
