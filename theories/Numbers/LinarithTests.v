(** Tests of [linarith]: lemmas of Reals/Order.v and
    Reals/Inequalities.v re-proved over any ordered field, each by one
    call of the tactic. The names are the Reals names with [R] for the
    field dropped; the axiomatic reals are an instance, so each
    specialises to the lemma it re-proves. The layer table keeps
    [Numbers/] from importing [Reals/], so the statements are copied,
    not the lemmas.

    Original.

    Contents:
    1. Strict order and addition
    2. Opposites
    3. Mixed and non-strict sums; constants and scalars
    4. Inverses of constants
    5. Hypotheses that others depend on

    Layer: Numbers.
    Dependencies: Linarith, Hierarchy Operations, Notations, Orders,
    OrderedRing, HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section Tests.

  Context {F : Type} `{IsOrderedField F}.

  (** * 1. Strict order and addition *)

  Lemma lt_asym (x y : F) : x < y -> y < x -> Empty.
  Proof. intros. linarith. Qed.

  Lemma lt_not_le (x y : F) : x < y -> y ≤ x -> Empty.
  Proof. intros. linarith. Qed.

  Lemma plus_lt_compat_r (x y z : F) : x < y -> x + z < y + z.
  Proof. intros. linarith. Qed.

  Lemma plus_lt_reg_l (x y z : F) : x + y < x + z -> y < z.
  Proof. intros. linarith. Qed.

  Lemma lt_plus_pos (x d : F) : 0 < d -> x < x + d.
  Proof. intros. linarith. Qed.

  Lemma plus_lt_0_compat (x y : F) : 0 < x -> 0 < y -> 0 < x + y.
  Proof. intros. linarith. Qed.

  Lemma lt_minus_pos (x y : F) : x < y -> 0 < y - x.
  Proof. intros. linarith. Qed.

  (** * 2. Opposites *)

  Lemma opp_lt_0 (x : F) : x < 0 -> 0 < - x.
  Proof. intros. linarith. Qed.

  Lemma opp_0_lt (x : F) : 0 < x -> - x < 0.
  Proof. intros. linarith. Qed.

  Lemma opp_lt_contravar (x y : F) : x < y -> - y < - x.
  Proof. intros. linarith. Qed.

  Lemma opp_le_contravar (x y : F) : x ≤ y -> - y ≤ - x.
  Proof. intros. linarith. Qed.

  Lemma opp_le_0 (x : F) : 0 ≤ x -> - x ≤ 0.
  Proof. intros. linarith. Qed.

  Lemma opp_0_le (x : F) : x ≤ 0 -> 0 ≤ - x.
  Proof. intros. linarith. Qed.

  (** * 3. Mixed and non-strict sums; constants and scalars *)

  Lemma plus_le_compat (x y z w : F) : x ≤ y -> z ≤ w -> x + z ≤ y + w.
  Proof. intros. linarith. Qed.

  Lemma plus_lt_le_compat (x y z w : F) : x < y -> z ≤ w -> x + z < y + w.
  Proof. intros. linarith. Qed.

  Lemma plus_lt_compat (x y z w : F) : x < y -> z < w -> x + z < y + w.
  Proof. intros. linarith. Qed.

  Lemma lt_0_1 : (0 : F) < 1.
  Proof. linarith. Qed.

  Lemma lt_0_2 : (0 : F) < 2.
  Proof. linarith. Qed.

  (** Products with a constant factor on either side are linear. *)
  Example linarith_scalars (x y : F) : 0 < x -> x ≤ y -> 2 * x < y * 3.
  Proof. intros. linarith. Qed.

  (** A product of two variables is an atom. *)
  Example linarith_atom_product (x y : F) : 0 < x * y -> x * y < 1 -> 0 < 1 - x * y.
  Proof. intros. linarith. Qed.

  (** * 4. Inverses of constants *)

  (** Halves, as in the epsilon arguments of Analysis/. *)
  Lemma half_pos (e : F) : 0 < e -> 0 < e / 2.
  Proof. intros. linarith. Qed.

  Lemma half_lt (e : F) : 0 < e -> e / 2 < e.
  Proof. intros. linarith. Qed.

  Example linarith_halves (x y e : F) : x - e / 2 < y -> y < x + e / 2 -> y - x < e.
  Proof. intros. linarith. Qed.

  Example linarith_thirds (e : F) : 0 < e -> e / 3 + e / 3 + e / 3 ≤ e.
  Proof. intros. linarith. Qed.

  (** Quarters in several hypotheses. Before the elimination reduced
      its coefficients (Numbers/RationalsReduce), each of these took
      over 6 GB. *)
  Example linarith_quarters (s a b e : F)
    : s ≤ 2 * a + 2 * b -> a ≤ e / 4 -> b ≤ e / 4 -> s ≤ e.
  Proof. intros. linarith. Qed.

  Example linarith_quarters_slack (s a b p q u v e : F)
    : s ≤ 2 * a + 2 * b -> a ≤ p -> b ≤ q -> 0 ≤ u -> 0 ≤ v
      -> p + u ≤ e / 4 -> q + v ≤ e / 4 -> s ≤ e.
  Proof. intros. linarith. Qed.

  (** The inverse of a variable is an atom. *)
  Example linarith_atom_inverse (x : F) : 0 < / x -> 0 < / x + / x.
  Proof. intros. linarith. Qed.

  (** * 5. Hypotheses that others depend on *)

  (** An atom built from a proof: [hx] is mentioned by the hypothesis
      on [f x hx] and by the goal. *)
  Example linarith_dependent (f : forall x : F, 0 < x -> F) (x : F)
    (hx : 0 < x) : 0 ≤ f x hx -> 0 < f x hx + x.
  Proof. intros. linarith. Qed.

  (** The same, where the fact about the proof is not needed. *)
  Example linarith_dependent_unused (f : forall x : F, 0 < x -> F)
    (x y : F) (hx : 0 < x) : 0 ≤ f x hx -> y < 1 -> y < 2.
  Proof. intros. linarith. Qed.

End Tests.
