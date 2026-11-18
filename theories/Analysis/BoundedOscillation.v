(** An interval for a bounded oscillation. A real function bounded
    above whose values lie within [c] of each other takes them in an
    interval [[a, a + c]] ([oscillation_interval]): [a + c] is the
    least upper bound of its values, which the completeness axiom gives
    when the domain is merely inhabited. Probability/McDiarmidIncrement
    uses it to put the increment of the Doob martingale for a fixed past
    in an interval of length [c k], where Hoeffding's lemma applies.

    Original.

    Contents:
    1. An interval for a bounded oscillation

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Completeness.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. An interval for a bounded oscillation *)

(** A real function bounded above whose values lie within [c] of each
    other takes them in an interval [[a, a + c]]: [a + c] is the least
    upper bound of its values. *)
Lemma oscillation_interval {X : Type} (D : X -> R) (B c : R)
  (hB : forall w, D w ≤ B) (hc : forall w w', D w - D w' ≤ c)
  : {a : R & forall w, (a ≤ D w) * (D w ≤ a + c)}.
Proof.
  destruct (LEM (merely X) _) as [i | ni].
  - pose (E := fun v : R => Build_HProp (merely {w : X & D w = v})).
    assert (bE : bound E).
    { refine (tr (B; _)). intros v e. strip_truncations. destruct e as [w p].
      destruct p. exact (hB w). }
    assert (iE : merely {v : R & E v}).
    { strip_truncations. exact (tr (D i; tr (i; idpath))). }
    destruct (completeness E bE iE) as [s [ub lub]].
    exists (s - c). intros w. split.
    + assert (l : s ≤ D w + c).
      { apply lub. intros v e. strip_truncations. destruct e as [w' p]. destruct p.
        pose proof (hc w' w). linarith. }
      linarith.
    + pose proof (ub (D w) (tr (w; idpath))). linarith.
  - exists 0. intros w. destruct (ni (tr w)).
Qed.

Example oscillation_interval_const (c : R) (hc : 0 ≤ c)
  : {a : R & forall w : Unit, (a ≤ 0) * (0 ≤ a + c)}.
Proof.
  refine (oscillation_interval (fun _ : Unit => 0) 0 c (fun _ => Rle_refl 0) _).
  intros w w'. linarith.
Qed.

End Classical.
