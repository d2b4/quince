(** Bounds for Fourier-Motzkin elimination: over an ordered field, a
    point above every element of one list and below every element of
    another when each element of the first is below each element of the
    second, chosen by comparing, so computed from the field's
    trichotomy. The list helpers it uses are Hierarchy/ListPairs'.

    Original, for Optimization/FourierMotzkinStep.

    Contents:
    1. A point between two lists of bounds

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Hierarchy Require Import ListTheory.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import OrderedField.
From Quince.Hierarchy Require Import ListPairs.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A point between two lists of bounds *)

Section Between.

  Context {F : Type} `{IsOrderedField F}.

  (** A point above every lower bound and below every upper bound, when
      each lower bound is below each upper bound. *)
  Lemma between_bounds (lows highs : list F)
    (h : for_all (fun u => for_all (fun l => l ≤ u) lows) highs)
    : {t : F & prod (for_all (fun l => l ≤ t) lows) (for_all (fun u => t ≤ u) highs)}.
  Proof.
    revert highs h. induction lows as [| l lows IH]; intros highs h.
    - induction highs as [| u highs IHh]; [exact (0; (tt, tt)) |].
      destruct (IHh (snd h)) as [t [_ ht]].
      destruct (le_lt_dec t u) as [k | k].
      + exact (t; (tt, (k, ht))).
      + refine (u; (tt, (_, _))); [linarith |].
        refine (for_all_weaken (fun w => t ≤ w) (fun w => u ≤ w) _ highs ht). intros w q. linarith.
    - destruct (IH highs (for_all_weaken _ _ (fun _ q => snd q) highs h)) as [t [hl hu]].
      pose proof (for_all_weaken _ _ (fun _ q => fst q) highs h) as h1. cbn in h1.
      destruct (le_lt_dec l t) as [k | k].
      + exact (t; ((k, hl), hu)).
      + refine (l; ((_, for_all_weaken (fun w => w ≤ t) (fun w => w ≤ l) _ lows hl), h1)).
        * linarith.
        * intros w q. linarith.
  Defined. (* computes: the point is chosen by comparing, so the example reduces *)

  Example between_bounds_nil : (between_bounds nil nil tt).1 = 0 := idpath.

End Between.
