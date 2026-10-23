(** Bounds from a locator. In an Archimedean constructive ordered
    field, an element with a locator has, as data rather than as mere
    existence, a rational below it, a rational above it, and for every
    [ε > 0] a rational [u] with [u < x < u + ε]; two located elements
    [x < y] have a rational strictly between them. Each is found by a
    search over [nat] whose test is an answer of the locator, and the
    Archimedean property only proves that the search ends.

    Re-proved from Coq-HoTT Analysis.Locator ([lower_bound],
    [upper_bound], [tight_bound], [archimedean_structure]; the module
    names no author). Coq-HoTT searches enumerations of [Q] and of
    [Q × Q+], given as section hypotheses, and finds the tight bound
    with Sperner's lemma on a finite grid; here the searches run over
    [nat] with [Combinatorics/BoundedSearch], the tight bound is the
    least grid point the locator puts above [x], and the rational
    between is a tight bound at [1 / (n + 1)] for the least [n] that
    the locator of [y] confirms ([qpos_recip_succ] is in
    [Numbers/QPos]).

    Contents:
    1. Lower and upper bounds
    2. Tight bounds
    3. A rational between two located elements

    Layer: Numbers.
    Dependencies: Locator, Int, Rationals, RationalsField, RationalsOrder,
    RationalsOrderedField, RationalsMinMax, RationalsConstructive,
    RationalsTactic, RationalsArchimedean, QPos, OfQConstructive,
    ConstructiveReals, Linarith; Combinatorics BoundedSearch; Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Group, Ring,
    ApartRing, Field, ConstructiveField, PseudoOrder, PseudoOrderedRing,
    LatticeOfOrder, ConstructiveOrderedField, OrderedRing, OrderedField;
    HoTT Basics, Types, Truncations, Spaces.Nat.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder
  ConstructiveOrderedField OrderedRing OrderedField.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Numbers Require Import Int Rationals RationalsField RationalsOrder RationalsOrderedField
  RationalsMinMax RationalsConstructive RationalsTactic RationalsArchimedean QPos
  OfQConstructive ConstructiveReals Linarith Locator.
Local Open Scope hierarchy_scope.

(** * 1. Lower and upper bounds *)

Section Bounds.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}
    (arch : IsCofArchimedean F) {x : F} (l : locator x).

  Local Lemma lower_step (n : nat) : - of_nat n - 1 < - of_nat (A := Q) n.
  Proof. linarith. Qed.

  Local Definition lower_test (n : nat) : Type
    := locates_right (locator_to_bool l) (lower_step n) = true.

  Local Lemma sub_one_lt : x - 1 < x.
  Proof.
    pose proof (pseudo_lt_plus_pos (x - 1) 1 cof_zero_lt_one) as h.
    pose proof (group_inv_op_cancel_r (op := plus) x 1) as e.
    exact (transport (fun w => x - 1 < w) e h).
  Qed.

  (** A rational [s < x] lies above [-m] for some [m]. *)
  Local Lemma lower_test_inhab : hexists lower_test.
  Proof.
    refine (Trunc_rec _ (arch (x - 1) x sub_one_lt)). intros [s [_ sx]].
    refine (Trunc_rec _ (Q_archimedean (- s))). intros [m hm].
    apply tr. exists m. apply locates_right_true_of_lt.
    refine (transitivity (cof_of_Q_lt _ _ _) sx). linarith.
  Qed.

  Definition lower_bound : { q : Q & cof_of_Q q < x }.
  Proof.
    destruct (minimal_n lower_test _ lower_test_inhab) as [n t].
    exists (- of_nat n - 1). exact (locates_right_true (locator_to_bool l) (lower_step n) t).
  Defined. (* data: the bound is the answer of a search *)

  Local Lemma upper_step (n : nat) : of_nat (A := Q) n < of_nat n + 1.
  Proof. linarith. Qed.

  Local Definition upper_test (n : nat) : Type
    := locates_right (locator_to_bool l) (upper_step n) = false.

  Local Lemma upper_test_inhab : hexists upper_test.
  Proof.
    refine (Trunc_rec _ (arch x (x + 1) (pseudo_lt_plus_pos x 1 cof_zero_lt_one))). intros [t [xt _]].
    refine (Trunc_rec _ (Q_archimedean t)). intros [m hm].
    apply tr. exists m. apply locates_right_false_of_lt.
    exact (transitivity xt (cof_of_Q_lt _ _ hm)).
  Qed.

  Definition upper_bound : { r : Q & x < cof_of_Q r }.
  Proof.
    destruct (minimal_n upper_test _ upper_test_inhab) as [n t].
    exists (of_nat n + 1). exact (locates_right_false (locator_to_bool l) (upper_step n) t).
  Defined. (* data: the bound is the answer of a search *)

(** * 2. Tight bounds *)

  Section Tight.

    Context (e : Qpos).

    Local Definition grid (k : nat) : Q := lower_bound.1 + of_nat k * (qpos_half e).1.

    Local Lemma grid_step (k : nat) : grid k < grid (S k).
    Proof.
      unfold grid. pose proof ((qpos_half e).2 : 0 < (qpos_half e).1).
      generalize dependent (qpos_half e).1. generalize lower_bound.1. intros q d hd.
      change (of_nat (S k)) with (1 + of_nat (A := Q) k). linarith.
    Qed.

    Local Definition grid_test (k : nat) : Type
      := locates_right (locator_to_bool l) (grid_step k) = false.

    (** Past the upper bound the grid lies above [x]. *)
    Local Lemma grid_test_inhab : hexists grid_test.
    Proof.
      refine (Trunc_rec _ (Q_archimedean_scaled (upper_bound.1 - lower_bound.1) _
                             (qpos_half e).2)). intros [m hm].
      apply tr. exists m. apply locates_right_false_of_lt.
      refine (transitivity upper_bound.2 (cof_of_Q_lt _ _ _)). unfold grid. linarith.
    Qed.

    Local Lemma grid_two_steps (k : nat) : grid (S (S k)) = grid k + e.1.
    Proof.
      unfold grid. refine (_ @ ap (fun w => _ + w) (ap pr1 (qpos_split2 e))^). cbn. q_ring.
    Qed.

    Local Lemma grid_one_step : grid (S O) < lower_bound.1 + e.1.
    Proof.
      pose proof (ap pr1 (qpos_split2 e)) as h. pose proof (qpos_half e).2.
      unfold grid. cbn in *. linarith.
    Qed.

    (** Below the least grid point above [x] the locator says [x] is
        above the previous point. *)
    Local Lemma grid_test_pred (j : nat)
      (m : merely (is_minimal grid_test (S j)))
      : locates_right (locator_to_bool l) (grid_step j) = true.
    Proof.
      strip_truncations.
      pose proof (fun b : grid_test j => HoTT.Spaces.Nat.Core.lt_irrefl j (m j b)) as n. unfold grid_test in n.
      destruct (locates_right (locator_to_bool l) (grid_step j)).
      - reflexivity.
      - exact (Empty_rec (n idpath)).
    Qed.

    Definition tight_bound : { u : Q & prod (cof_of_Q u < x) (x < cof_of_Q (u + e.1)) }.
    Proof.
      pose proof (minimal_n_is_minimal grid_test _ grid_test_inhab) as m.
      destruct (minimal_n grid_test _ grid_test_inhab) as [[| j] t].
      - refine (lower_bound.1; (lower_bound.2, _)).
        exact (transitivity (locates_right_false (locator_to_bool l) (grid_step O) t)
                 (cof_of_Q_lt _ _ grid_one_step)).
      - refine (grid j; (locates_right_true (locator_to_bool l) (grid_step j)
                           (grid_test_pred j m), _)).
        exact (transport (fun w => x < cof_of_Q w) (grid_two_steps j)
                 (locates_right_false (locator_to_bool l) (grid_step (S j)) t)).
    Defined. (* data: the bound is the answer of a search *)

  End Tight.

End Bounds.

(** * 3. A rational between two located elements *)

Section Between.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}
    (arch : IsCofArchimedean F) {x y : F} (l : locator x) (m : locator y) (p : x < y).

  Local Definition approx (n : nat) : Q := (tight_bound arch l (qpos_recip_succ n)).1.

  Local Lemma approx_step (n : nat)
    : approx n + (qpos_recip_succ n).1
      < approx n + (qpos_recip_succ n).1 + (qpos_recip_succ n).1.
  Proof.
    pose proof ((qpos_recip_succ n).2 : 0 < (qpos_recip_succ n).1).
    generalize dependent (qpos_recip_succ n).1. generalize (approx n). intros a d hd. linarith.
  Qed.

  Local Definition between_test (n : nat) : Type
    := locates_right (locator_to_bool m) (approx_step n) = true.

  (** Rationals [s < t] lie between [x] and [y]; once [2 / (n + 1)]
      is below [t - s], the approximation of [x] at [1 / (n + 1)]
      plus twice its width is below [t]. *)
  Local Lemma between_test_inhab : hexists between_test.
  Proof.
    refine (Trunc_rec _ (arch x y p)). intros [s [xs sy]].
    refine (Trunc_rec _ (arch _ y sy)). intros [t [st ty]].
    pose proof (cof_of_Q_lt_reflect _ _ st) as st'.
    assert (hts : 0 < (t - s) / Q_two).
    { refine (strict_ordered_ring_mult_pos _ _ _ Q_half_pos). linarith. }
    refine (Trunc_rec _ (qpos_recip_succ_lt _ hts)).
    intros [n hn]. apply tr. exists n. apply locates_right_true_of_lt.
    refine (transitivity (cof_of_Q_lt _ t _) ty).
    pose proof (cof_of_Q_lt_reflect _ _
                  (transitivity (fst (tight_bound arch l (qpos_recip_succ n)).2) xs)) as us.
    change (approx n < s) in us.
    generalize dependent (qpos_recip_succ n).1. generalize dependent (approx n).
    intros a us d hn. clear hts. unfold Q_two in hn. linarith.
  Qed.

  Definition rational_between : { q : Q & prod (x < cof_of_Q q) (cof_of_Q q < y) }.
  Proof.
    destruct (minimal_n between_test _ between_test_inhab) as [n t].
    exact (approx n + (qpos_recip_succ n).1; (snd (tight_bound arch l (qpos_recip_succ n)).2,
               locates_right_true (locator_to_bool m) (approx_step n) t)).
  Defined. (* data: the rational is the answer of a search *)

End Between.

(** At [Q], with the locators of rationals. *)
Section Examples.

  Context `{Funext}.
  #[local] Existing Instances recip_Q isconstructiveorderedfield_Q.

  Example tight_bound_Q (e : Qpos)
    : { u : Q & prod (cof_of_Q u < cof_of_Q (frac 1 2 tt)) (cof_of_Q (frac 1 2 tt) < cof_of_Q (u + e.1)) }
    := tight_bound iscofarchimedean_Q (locator_of_Q (frac 1 2 tt)) e.

  Example lower_bound_Q : { q : Q & cof_of_Q q < cof_of_Q (frac 1 2 tt) }
    := lower_bound iscofarchimedean_Q (locator_of_Q (frac 1 2 tt)).

  Example upper_bound_Q : { r : Q & cof_of_Q (frac 1 2 tt) < cof_of_Q r }
    := upper_bound iscofarchimedean_Q (locator_of_Q (frac 1 2 tt)).

  Example rational_between_Q
    : { q : Q & prod (cof_of_Q (frac 1 3 tt) < cof_of_Q q) (cof_of_Q q < cof_of_Q (frac 1 2 tt)) }
    := rational_between iscofarchimedean_Q (locator_of_Q _) (locator_of_Q _)
         (cof_of_Q_lt (frac 1 3 tt) (frac 1 2 tt) idpath).

End Examples.
