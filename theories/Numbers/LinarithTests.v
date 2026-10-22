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
    6. Equalities, other goals, atoms up to conversion
    7. Products distributed over sums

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

  (** * 6. Equalities, other goals, atoms up to conversion *)

  (** An equality hypothesis is two inequalities. *)
  Example linarith_eq_hyp (x y z : F) : x - y = z -> 0 < z -> y < x.
  Proof. intros. linarith. Qed.

  Example linarith_eq_hyp_both (a b e : F) : a + a = e -> 0 ≤ a -> b ≤ a -> b + b ≤ e.
  Proof. intros. linarith. Qed.

  (** An equality goal is two non-strict ones. *)
  Example linarith_eq_goal (x y z : F) : x + z ≤ y + z -> y ≤ x -> x = y.
  Proof. intros. linarith. Qed.

  (** [Logic.False], as [exfalso] leaves it, and any other goal. *)
  Example linarith_false (x : F) : x < 0 -> 0 < x -> Logic.False.
  Proof. intros. linarith. Qed.

  Example linarith_other_goal (P : Type) (x : F) : x + 1 ≤ x -> P.
  Proof. intros. linarith. Qed.

  (** A goal [Build_HProp T] is [T]. *)
  Example linarith_hprop (x : F) : 0 < x -> Build_HProp (0 < x + 1).
  Proof. intros. linarith. Qed.

  (** A beta-redex and its reduct are one atom. *)
  Example linarith_beta (f : F -> F) (x : F) : (fun t => f t) x ≤ 1 -> f x < 2.
  Proof. intros. linarith. Qed.

  (** Two convertible atoms with the same head are one atom. *)
  Example linarith_convertible (h : F -> F) (x : F) : h (idmap x) ≤ 1 -> h x < 2.
  Proof. intros. linarith. Qed.

  (** * 7. Products distributed over sums *)

  Example linarith_distribute (g c d : F) : g * c ≤ d -> g * (c - 1) + g ≤ d.
  Proof. intros. linarith. Qed.

  (** A monomial is read up to the order of its factors. *)
  Example linarith_mult_comm (x y : F) : x * y < 1 -> y * x < 2.
  Proof. intros. linarith. Qed.

  (** [2 * b * t] is twice [b * t]. *)
  Example linarith_scalar_monomial (b t : F) : 0 < b * t -> b * t < 2 * b * t.
  Proof. intros. linarith. Qed.

  Example linarith_square (x y : F) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y.
  Proof. linarith. Qed.

  (** An inverse of an atom is an atom, and a factor of a monomial. *)
  Example linarith_inverse_monomial (c l e : F)
    : c * (e / 2 / c) = e / 2 -> c * l ≤ e -> c * (l - e / 2 / c) ≤ e / 2.
  Proof. intros. linarith. Qed.

End Tests.
