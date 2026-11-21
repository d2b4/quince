(** [positivity]: a tactic for the sign goals [0 < e], [0 ≤ e] and
    [e <> 0] over the reals. It reads the shape of [e]: a product, a
    quotient, an inverse or a sum splits into goals on the parts; any
    other term is closed from the context or by a lemma registered in
    the hint database [positivity]. It proves nothing a chain of
    [Rmult_lt_0_compat], [Rinv_pos], [Rmult_le_pos] and their like
    would not, and replaces writing that chain.

    What closes a part that is not a product, quotient, inverse or sum:
    - a hypothesis, a component of a hypothesis that is a pair, or a
      hypothesis applied to arguments whose premises are hypotheses,
      as [hf : forall k, 0 ≤ f k] for [0 ≤ f n];
    - for a variable that [set] or [pose] defined, its definition;
    - a hint of the database [positivity]. This file registers [Rabs],
      [INR], [pow] and [Rmin]; Analysis/PositivityFunctions registers
      [exp], [sqrt], [Rpower] and the finite sums;
    - for [0 ≤ e], a proof of [0 < e];
    - the last resort, a hint of the database [positivity_last]. This
      file registers none; Analysis/PositivityFunctions registers
      [linarith], which proves [0 < 1 - g] from [g < 1].

    To register a function, add a hint where its sign lemma is proved:
    [Hint Extern 1 (lt zero (exp _)) => simple apply exp_pos : positivity]
    for a lemma with no premise (not [Hint Resolve], section 3 says
    why), and for one with sign premises a [Hint Extern] that applies it
    and calls [positivity] again, as the [pow] hints below do.

    Cost. The last resort is the only slow step, so it runs on a part
    once, after everything else has failed there. A sum is first split
    without it, then given to it whole, then split with it.

    Limits. The tactic fails on a goal that holds an unresolved term
    (an evar), since closing it from the context could choose the term
    wrongly. A product is proved from the signs of both factors only,
    so [0 < a * b] with [a] and [b] both negative is out of reach. A
    term must be written with the hierarchy's operations ([*], [+],
    [/]); a definition other than a local one is not unfolded.

    Contents:
    1. Lemmas the tactic applies
    2. The tactic
    3. Hints for the functions of Reals
    4. Examples

    Original. The task, the name and the way of extending by
    registered lemmas follow Mathlib's [positivity] tactic for Lean
    (Mathlib/Tactic/Positivity/Core.lean at commit 56a00585, by Mario
    Carneiro, Heather Macbeth and Yaël Dillies, Apache-2.0); no code
    is taken from it, which works on Lean's syntax and has no
    counterpart here.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedField.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Pow.
Local Open Scope hierarchy_scope.

(** * 1. Lemmas the tactic applies *)

Lemma Rplus_lt_le_0_compat `{ua : Univalence} (x y : R) : 0 < x -> 0 ≤ y -> 0 < x + y.
Proof. exact (plus_pos_nonneg x y). Qed.

Lemma Rplus_le_lt_0_compat `{ua : Univalence} (x y : R) : 0 ≤ x -> 0 < y -> 0 < x + y.
Proof. exact (plus_nonneg_pos x y). Qed.

Lemma Rle_0_1 `{ua : Univalence} : 0 ≤ (1 : R).
Proof. exact (Rlt_le_incl _ _ Rlt_0_1). Qed.

(** A nonnegative factor times a square, as [a * b * b] parses. *)
Lemma Rmult_sqr_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
  : 0 ≤ a -> 0 ≤ a * b * b.
Proof.
  intro h. refine (transport (fun r => 0 ≤ r) (Rmult_assoc a b b) _).
  exact (Rmult_le_pos _ _ h (Rle_0_sqr b)).
Qed.

(** * 2. The tactic *)

Create HintDb positivity discriminated.
Create HintDb positivity_last discriminated.

(** The goal from the context: a hypothesis, a component of a pair, or
    a hypothesis applied to arguments whose premises are hypotheses. *)

Ltac positivity_hyp :=
  first
    [ assumption
    | match goal with
      | h : prod _ _ |- _ => first [exact (fst h) | exact (snd h)]
      | h : _ |- _ => solve [simple apply h; assumption]
      end ].

(** The goal from one hint of the database. *)

Ltac positivity_hint := solve [auto 1 with positivity nocore].

(** The last resort, when [b] allows it. *)

Ltac positivity_last b :=
  lazymatch b with
  | true => solve [auto 1 with positivity_last nocore]
  | false => fail
  end.

(** [positivity_lt b] proves [0 < e] and [positivity_le b] proves
    [0 ≤ e]; [b] says whether the last resort may run. *)

Ltac positivity_lt b :=
  lazymatch goal with
  | |- lt zero one => exact Rlt_0_1
  | |- lt zero (mult _ (inv _)) =>
      first [positivity_hyp | simple apply Rdiv_pos; positivity_lt b]
  | |- lt zero (mult _ _) =>
      first [positivity_hyp | simple apply Rmult_lt_0_compat; positivity_lt b]
  | |- lt zero (inv _) =>
      first [positivity_hyp | simple apply Rinv_pos; positivity_lt b]
  | |- lt zero (neg _) => first [positivity_hyp | positivity_last b]
  | |- lt zero (plus _ (neg _)) => first [positivity_hyp | positivity_last b]
  | |- lt zero (plus _ _) =>
      first
        [ positivity_hyp
        | positivity_lt_sum false
        | positivity_last b
        | lazymatch b with true => positivity_lt_sum true end ]
  | |- lt zero ?v =>
      first
        [ positivity_hyp
        | is_var v; unfold v; positivity_lt b
        | positivity_hint
        | positivity_last b ]
  end
with positivity_lt_sum b :=
  first
    [ solve [simple apply Rplus_lt_le_0_compat; [positivity_lt b | positivity_le b]]
    | solve [simple apply Rplus_le_lt_0_compat; [positivity_le b | positivity_lt b]] ]
with positivity_le b :=
  lazymatch goal with
  | |- le zero zero => exact (Rle_refl 0)
  | |- le zero one => exact Rle_0_1
  | |- le zero (mult _ _) =>
      first
        [ positivity_hyp
        | exact (Rle_0_sqr _)
        | solve [simple apply Rmult_le_pos; positivity_le b]
        | solve [simple apply Rmult_sqr_nonneg; positivity_le b] ]
  | |- le zero (inv _) =>
      first [positivity_hyp | simple apply Rlt_le_incl; positivity_lt b]
  | |- le zero (neg _) => first [positivity_hyp | positivity_last b]
  | |- le zero (plus _ (neg _)) => first [positivity_hyp | positivity_last b]
  | |- le zero (plus _ _) =>
      first
        [ positivity_hyp
        | solve [simple apply Rplus_le_0_compat; positivity_le false]
        | solve [simple apply Rlt_le_incl; positivity_lt_sum false]
        | positivity_last b
        | lazymatch b with
          | true => solve [simple apply Rplus_le_0_compat; positivity_le true]
          end ]
  | |- le zero ?v =>
      first
        [ positivity_hyp
        | is_var v; unfold v; positivity_le b
        | positivity_hint
        | solve [simple apply Rlt_le_incl; positivity_lt false]
        | positivity_last b ]
  end.

Ltac positivity :=
  lazymatch goal with
  | |- ?g =>
      tryif has_evar g
      then fail "positivity: the goal holds an unresolved term; give it first:" g
      else
        lazymatch g with
        | lt zero _ => positivity_lt true
        | le zero _ => positivity_le true
        | _ <> zero =>
            first
              [ simple apply Rlt_neq; positivity_lt true
              | simple apply Rlt_neq_neg; positivity_last true ]
        | _ => fail "positivity: the goal is not 0 < e, 0 ≤ e or e <> 0:" g
        end
  end.

(** * 3. Hints for the functions of Reals *)

(** As [Hint Extern], not [Hint Resolve]: on the cuts of Reals/Dedekind
    these lemmas take excluded middle and univalence, arguments their
    conclusions do not determine, and [auto] drops such a [Resolve] hint;
    [simple apply] finds them by instance search. *)
#[export] Hint Extern 1 (le zero (Rabs _)) => simple apply Rabs_pos : positivity.
#[export] Hint Extern 1 (le zero (INR _)) => simple apply INR_nonneg : positivity.
#[export] Hint Extern 1 (lt zero (INR (S _))) => simple apply INR_S_pos : positivity.
#[export] Hint Extern 1 (lt zero (pow _ _)) =>
  simple apply pow_lt; positivity : positivity.
#[export] Hint Extern 1 (le zero (pow _ _)) =>
  simple apply pow_le; positivity : positivity.
#[export] Hint Extern 1 (lt zero (Rmin _ _)) =>
  simple apply Rmin_pos; positivity : positivity.

(** * 4. Examples *)

Example positivity_quotient `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 < x) (hy : 0 ≤ y)
  : 0 < 3 * x * / (x + y).
Proof. positivity. Qed.

Example positivity_square `{lem : ExcludedMiddle} `{ua : Univalence} (w : R) : 0 ≤ w * w.
Proof. positivity. Qed.

Example positivity_factor_square `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (hy : 0 ≤ y) (w : R)
  : 0 ≤ y * w * w.
Proof. positivity. Qed.

Example positivity_family `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (hy : 0 ≤ y) (n : nat)
  (f : nat -> R) (hf : forall k, 0 ≤ f k) (w : R) : 0 ≤ y * f n + Rabs w.
Proof. positivity. Qed.

Example positivity_premise `{ua : Univalence} (x : R) (hx : 0 < x) (n : nat) (u : nat -> R)
  (P : nat -> Type) (hu : forall k, P k -> 0 < u k) (hn : P n) : 0 < u n * pow x n.
Proof. positivity. Qed.

Example positivity_pair `{ua : Univalence} (x z : R) (hx : 0 < x) (hz : (0 ≤ z) * (z ≤ 1))
  : 0 ≤ z * x.
Proof. positivity. Qed.

Example positivity_nonzero `{ua : Univalence} (x y : R) (hx : 0 < x) (hy : 0 ≤ y)
  : x * (1 + y) <> 0.
Proof. positivity. Qed.

Example positivity_min `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 < x) (hy : 0 ≤ y) (n : nat)
  : 0 < Rmin x (x + y) / INR (S n).
Proof. positivity. Qed.

Example positivity_set `{ua : Univalence} (x y : R) (hx : 0 < x) (hy : 0 ≤ y)
  : 0 < x * (x + y) -> Unit.
Proof. intros _. set (w := x * (x + y)). assert (0 < w) by positivity. exact tt. Qed.

(** No sign is known for [w]. *)
Example positivity_unknown (w : R) : 0 < w -> Unit.
Proof. intros _. assert_fails (assert (0 < w) by positivity). exact tt. Qed.
