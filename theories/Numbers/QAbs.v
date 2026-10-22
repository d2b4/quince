(** The absolute value of a rational, [Q_abs q], the larger of [- q]
    and [q]: its value on each sign, the bounds [- |q| ≤ q ≤ |q|], the
    two-sided characterisations of [|q| ≤ r] and [|q| < r], invariance
    under the opposite and under swapping a difference, the triangle
    inequality and its reverse form [||x| - |y|| ≤ |x - y|],
    multiplicativity, and [|q| + 1] as a positive rational bounding
    [q] on both sides.

    Re-proved from Coq-HoTT Classes.theory.rationals ([Qabs_nonneg],
    [Qabs_nonpos_0], [Qabs_0_or_pos], [Qabs_of_nonneg],
    [Qabs_of_nonpos], [Qabs_le_raw], [Qabs_neg], [Qabs_le_neg_raw],
    [Q_abs_le_pr], [Qabs_is_join], [Q_triangle_le],
    [Qabs_triangle_alt_aux], [Qabs_triangle_alt], [Qabs_neg_flip],
    [pos_of_Q], [Q_abs_plus_1_bounds], [Qabs_mult]) onto
    Numbers/Rationals. Differences: upstream assumes an [Abs]
    operation on an abstract [Q] characterised by its value on each
    sign; here [Q_abs q] is defined as [Q_max (- q) q], so upstream's
    [Qabs_is_join] holds by definition; names put the subject first,
    so [Qabs_le_raw] is [Q_le_abs] and [Q_triangle_le] is
    [Q_abs_triangle]; [Q_abs_lt_iff] is new, for the closeness of [Q];
    [pos_of_Q] is [qpos_of_Q]; the inequalities are by [linarith].

    Contents:
    1. [Q_abs] and its value on each sign
    2. Bounds and characterisations
    3. Triangle inequalities and products
    4. A positive bound

    Layer: Numbers.
    Dependencies: QPos, Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Linarith; Hierarchy Operations, Notations, Orders,
    OrderedRing, OrderedField; HoTT Basics, Types;
    Stdlib Setoid, Field.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith QPos.
From Stdlib Require Import Setoid Field.
Local Open Scope hierarchy_scope.

(** * 1. [Q_abs] and its value on each sign *)

Definition Q_abs (q : Q) : Q := Q_max (- q) q.

Lemma Q_abs_is_max (q : Q) : Q_abs q = Q_max (- q) q.
Proof. reflexivity. Qed.

Lemma Q_abs_of_nonneg (q : Q) : 0 ≤ q -> Q_abs q = q.
Proof. intro h. apply Q_max_eq_r. linarith. Qed.

Lemma Q_abs_of_nonpos (q : Q) : q ≤ 0 -> Q_abs q = - q.
Proof. intro h. apply Q_max_eq_l. linarith. Qed.

Example Q_abs_example : Q_abs (- frac 1 2 tt) = frac 1 2 tt.
Proof.
  refine (Q_abs_of_nonpos _ _ @ _); [| q_ring]. reflexivity.
Qed.

(** * 2. Bounds and characterisations *)

Lemma Q_le_abs (q : Q) : q ≤ Q_abs q.
Proof. exact (Q_le_max_r _ _). Qed.

Lemma Q_neg_le_abs (q : Q) : - q ≤ Q_abs q.
Proof. exact (Q_le_max_l _ _). Qed.

Lemma Q_abs_nonneg (q : Q) : 0 ≤ Q_abs q.
Proof. pose proof (Q_le_abs q). pose proof (Q_neg_le_abs q). linarith. Qed.

Lemma Q_abs_neg (q : Q) : Q_abs (- q) = Q_abs q.
Proof.
  destruct (Q_le_lt_dec 0 q) as [h | h].
  - rewrite (Q_abs_of_nonneg q h), (Q_abs_of_nonpos (- q)) by linarith. q_ring.
  - rewrite (Q_abs_of_nonpos q), (Q_abs_of_nonneg (- q)) by linarith. reflexivity.
Qed.

Lemma Q_abs_minus_sym (q r : Q) : Q_abs (q - r) = Q_abs (r - q).
Proof.
  rewrite <- Q_abs_neg. apply ap. q_ring.
Qed.

Lemma Q_abs_le_iff (q r : Q) : Q_abs q ≤ r <-> prod (- r ≤ q) (q ≤ r).
Proof.
  pose proof (Q_le_abs q). pose proof (Q_neg_le_abs q). split.
  - intro h. split; linarith.
  - intros [a b]. unfold Q_abs. apply Q_max_case; linarith.
Qed.

Lemma Q_abs_lt_iff (q r : Q) : Q_abs q < r <-> prod (- r < q) (q < r).
Proof.
  pose proof (Q_le_abs q). pose proof (Q_neg_le_abs q). split.
  - intro h. split; linarith.
  - intros [a b]. apply Q_max_lt; linarith.
Qed.

Lemma Q_abs_nonpos_0 (q : Q) : Q_abs q ≤ 0 -> q = 0.
Proof.
  intro h. destruct (fst (Q_abs_le_iff q 0) h) as [a b].
  apply Q_le_antisym; linarith.
Qed.

Lemma Q_abs_0_or_pos (q : Q) : (q = 0) + (0 < Q_abs q).
Proof.
  destruct (Q_le_lt_dec (Q_abs q) 0) as [h | h].
  - exact (inl (Q_abs_nonpos_0 q h)).
  - exact (inr h).
Qed.

(** * 3. Triangle inequalities and products *)

Lemma Q_abs_triangle (q r : Q) : Q_abs (q + r) ≤ Q_abs q + Q_abs r.
Proof.
  pose proof (Q_le_abs q). pose proof (Q_neg_le_abs q).
  pose proof (Q_le_abs r). pose proof (Q_neg_le_abs r).
  apply (snd (Q_abs_le_iff _ _)). split; linarith.
Qed.

Lemma Q_abs_sub_le (q r : Q) : Q_abs q - Q_abs r ≤ Q_abs (q - r).
Proof.
  pose proof (Q_abs_triangle (q - r) r) as h.
  assert (e : q - r + r = q) by q_ring. rewrite e in h. linarith.
Qed.

Lemma Q_abs_triangle_alt (q r : Q) : Q_abs (Q_abs q - Q_abs r) ≤ Q_abs (q - r).
Proof.
  pose proof (Q_abs_sub_le q r). pose proof (Q_abs_sub_le r q).
  rewrite (Q_abs_minus_sym r q) in *.
  apply (snd (Q_abs_le_iff _ _)). split; linarith.
Qed.

Lemma Q_abs_mult (q r : Q) : Q_abs (q * r) = Q_abs q * Q_abs r.
Proof.
  destruct (Q_le_lt_dec 0 q) as [hq | hq], (Q_le_lt_dec 0 r) as [hr | hr].
  - rewrite (Q_abs_of_nonneg q hq), (Q_abs_of_nonneg r hr).
    apply Q_abs_of_nonneg. pose proof (Q_mult_le_l q 0 r hq hr). linarith.
  - rewrite (Q_abs_of_nonneg q hq), (Q_abs_of_nonpos r) by linarith.
    rewrite Q_abs_of_nonpos; [q_ring |].
    pose proof (Q_mult_le_l q r 0 hq ltac:(linarith)). linarith.
  - rewrite (Q_abs_of_nonpos q), (Q_abs_of_nonneg r hr) by linarith.
    rewrite Q_abs_of_nonpos; [q_ring |].
    pose proof (Q_mult_le_r r q 0 hr ltac:(linarith)). linarith.
  - rewrite (Q_abs_of_nonpos q), (Q_abs_of_nonpos r) by linarith.
    rewrite Q_abs_of_nonneg; [q_ring |].
    pose proof (Q_mult_le_l_nonpos q r 0 ltac:(linarith) ltac:(linarith)). linarith.
Qed.

(** * 4. A positive bound *)

(** [|q| + 1], a positive rational with [- (|q| + 1) ≤ q ≤ |q| + 1]. *)
Definition qpos_of_Q (q : Q) : Qpos
  := (Q_abs q + 1; plus_nonneg_pos _ _ (Q_abs_nonneg q) strict_ordered_ring_zero_lt_one).

Lemma Q_abs_plus_one_bounds (q : Q)
  : prod (- (qpos_of_Q q).1 ≤ q) (q ≤ (qpos_of_Q q).1).
Proof.
  pose proof (Q_le_abs q). pose proof (Q_neg_le_abs q). cbn. split; linarith.
Qed.

Example qpos_of_Q_example : (qpos_of_Q (- frac 1 2 tt)).1 = frac 1 2 tt + 1.
Proof. exact (ap (fun t => t + 1) Q_abs_example). Qed.
