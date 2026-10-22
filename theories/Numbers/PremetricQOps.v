(** The operations of [Q] as maps of premetric spaces. Closeness on
    [Q] is the absolute value: [q] is within [e] of [r] exactly when
    [|q - r| < e]. Negation, adding a constant on either side, the
    absolute value, and the minimum and maximum with a constant are
    nonexpanding; multiplication by [q] is Lipschitz with constant
    [|q| + 1]; and the inverse, after cutting [Q] off below at a
    positive [e] (the map [x ↦ max x e] into [Qpos_upper e]), is
    Lipschitz with constant [1 / (e * e)].

    Re-proved from Coq-HoTT Classes.theory.premetric (section
    rationals: [Qclose_alt], [Qclose_neg], [Qneg_nonexpanding],
    [Qplus_nonexpanding_l], [Qplus_nonexpanding_r],
    [Qabs_nonexpanding], [Qmeet_nonexpanding_l],
    [Qmeet_nonexpanding_r], [Qjoin_nonexpanding_l],
    [Qjoin_nonexpanding_r], [Qmult_lipschitz], [Qpos_upper_close],
    [Q_recip_lipschitz]) and Classes.theory.rationals ([Qpos_upper],
    [Qpos_upper_inject]) onto Numbers/PremetricQ and Numbers/QAbs.
    Differences: names put the conclusion first, so [Qclose_alt] is
    [within_Q_iff_abs] and [Qneg_nonexpanding] is [nonexpanding_Q_neg];
    the meet and join are [Q_min] and [Q_max], and their cases are
    closed by [linarith] instead of rewriting the absolute value;
    [Qpos_upper e] is [QposUpper e], the carrier of a subset of [Q],
    whose closeness is Numbers/PremetricInterval's for every subspace,
    as upstream's is the first projection's; the inverse's constant is
    [qpos_div qpos_one (qpos_mult e e)], upstream's [/ (e * e)]; its
    proof bounds [|1/a - 1/b| * (a * b) = |b - a|] below by
    [|1/a - 1/b| * (e * e)] rather than multiplying through twice.

    Contents:
    1. Closeness on [Q] by the absolute value
    2. Nonexpanding operations
    3. Multiplication by a constant
    4. The inverse on [[e, ∞)]

    Layer: Numbers.
    Dependencies: QPos, QAbs, Premetric, PremetricQ, PremetricMaps,
    PremetricInterval,
    Int, Rationals, RationalsRing, RationalsField, RationalsOrder,
    RationalsOrderedField, RationalsTactic, RationalsMinMax, Linarith;
    Hierarchy Operations, Notations, Orders, OrderedRing, OrderedField,
    Subsets; HoTT Basics, Types, Universes.TruncType; Stdlib Setoid,
    Field.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField
  Subsets.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith QPos QAbs Premetric
  PremetricQ PremetricMaps PremetricInterval.
From Stdlib Require Import Setoid Field.
Local Open Scope hierarchy_scope.

(** * 1. Closeness on [Q] by the absolute value *)

Lemma within_Q_iff_abs (e : Qpos) (q r : Q) : within e q r <-> Q_abs (q - r) < e.1.
Proof. symmetry. exact (Q_abs_lt_iff (q - r) e.1). Qed.

Lemma within_Q_neg (e : Qpos) (q r : Q) : within e q r <-> within e (- q) (- r).
Proof. split; intros [a b]; split; cbn in *; linarith. Qed.

Example within_Q_abs_example
  : Q_abs (frac 1 3 tt - frac 1 4 tt) < frac 1 2 tt
  := fst (within_Q_iff_abs (frac 1 2 tt; idpath) (frac 1 3 tt) (frac 1 4 tt))
       within_Q_example.

(** * 2. Nonexpanding operations *)

Global Instance nonexpanding_Q_neg : IsNonExpanding (fun q : Q => - q).
Proof. intros e q r. exact (fst (within_Q_neg e q r)). Qed.

Global Instance nonexpanding_Q_plus_r (s : Q) : IsNonExpanding (fun q : Q => q + s).
Proof. intros e q r [a b]. split; cbn in *; linarith. Qed.

Global Instance nonexpanding_Q_plus_l (s : Q) : IsNonExpanding (fun q : Q => s + q).
Proof. intros e q r [a b]. split; cbn in *; linarith. Qed.

Global Instance nonexpanding_Q_abs : IsNonExpanding Q_abs.
Proof.
  intros e q r xi. apply within_Q_iff_abs. apply within_Q_iff_abs in xi.
  exact (le_lt_trans _ _ _ (Q_abs_triangle_alt q r) xi).
Qed.

Global Instance nonexpanding_Q_min_r (s : Q) : IsNonExpanding (fun q : Q => Q_min q s).
Proof.
  intros e q r [a b]. cbn in a, b.
  destruct (Q_le_lt_dec q s) as [h | h], (Q_le_lt_dec r s) as [h' | h'].
  - rewrite (Q_min_eq_l q s h), (Q_min_eq_l r s h'). split; cbn; linarith.
  - rewrite (Q_min_eq_l q s h), (Q_min_eq_r r s) by linarith. split; cbn; linarith.
  - rewrite (Q_min_eq_r q s), (Q_min_eq_l r s h') by linarith. split; cbn; linarith.
  - rewrite (Q_min_eq_r q s), (Q_min_eq_r r s) by linarith. exact (within_Q_refl e s).
Qed.

Global Instance nonexpanding_Q_min_l (s : Q) : IsNonExpanding (fun q : Q => Q_min s q).
Proof.
  intros e q r xi.
  rewrite (Q_min_comm s q), (Q_min_comm s r).
  exact (non_expanding (fun q : Q => Q_min q s) xi).
Qed.

Global Instance nonexpanding_Q_max_r (s : Q) : IsNonExpanding (fun q : Q => Q_max q s).
Proof.
  intros e q r [a b]. cbn in a, b.
  destruct (Q_le_lt_dec q s) as [h | h], (Q_le_lt_dec r s) as [h' | h'].
  - rewrite (Q_max_eq_r q s h), (Q_max_eq_r r s h'). exact (within_Q_refl e s).
  - rewrite (Q_max_eq_r q s h), (Q_max_eq_l r s) by linarith. split; cbn; linarith.
  - rewrite (Q_max_eq_l q s), (Q_max_eq_r r s h') by linarith. split; cbn; linarith.
  - rewrite (Q_max_eq_l q s), (Q_max_eq_l r s) by linarith. split; cbn; linarith.
Qed.

Global Instance nonexpanding_Q_max_l (s : Q) : IsNonExpanding (fun q : Q => Q_max s q).
Proof.
  intros e q r xi.
  rewrite (Q_max_comm s q), (Q_max_comm s r).
  exact (non_expanding (fun q : Q => Q_max q s) xi).
Qed.

(** * 3. Multiplication by a constant *)

Global Instance lipschitz_Q_mult (q : Q) : IsLipschitz (fun x : Q => q * x) (qpos_of_Q q).
Proof.
  intros n x y xi. apply within_Q_iff_abs. apply within_Q_iff_abs in xi.
  assert (r : q * x - q * y = q * (x - y)) by q_ring. rewrite r, Q_abs_mult.
  pose proof (Q_mult_le_l (Q_abs q) _ _ (Q_abs_nonneg q) (Q_lt_le _ _ xi)) as h.
  pose proof n.2 as hn. cbn in *. linarith.
Qed.

Example lipschitz_Q_half
  : IsLipschitz (fun x : Q => frac 1 2 tt * x) (qpos_of_Q (frac 1 2 tt)) := _.

(** * 4. The inverse on [[e, ∞)] *)

(** The rationals at least [e], a subspace of [Q]. *)
Definition QposUpper (e : Qpos) : Type
  := subset_carrier (fun x : Q => Build_HProp (e.1 ≤ x)).

(** Cutting [Q] off below at [e]. *)
Definition qposupper_inject (e : Qpos) (x : Q) : QposUpper e
  := (Q_max x e.1; Q_le_max_r x e.1).

Example qposupper_inject_Q
  : (qposupper_inject (frac 1 2 tt; idpath) (frac 1 3 tt)).1 = frac 1 2 tt
  := Q_max_eq_r _ _ (Q_lt_le (frac 1 3 tt) (frac 1 2 tt) idpath).

Global Instance nonexpanding_qposupper_inject (e : Qpos)
  : IsNonExpanding (qposupper_inject e).
Proof. intros n x y xi. exact (non_expanding (fun q : Q => Q_max q e.1) xi). Qed.

Lemma Q_upper_pos (e : Qpos) (x : QposUpper e) : 0 < x.1.
Proof. pose proof e.2. pose proof x.2. cbn in *. linarith. Qed.

Global Instance lipschitz_Q_recip_upper (e : Qpos)
  : IsLipschitz (fun x : Q => / (qposupper_inject e x).1)
      (qpos_div qpos_one (qpos_mult e e)).
Proof.
  intros n x y xi.
  pose proof (non_expanding (qposupper_inject e) xi) as xi'.
  revert xi'. generalize (qposupper_inject e x) (qposupper_inject e y).
  intros a b xi'. unfold within, closeness_subset in xi'.
  apply within_Q_iff_abs in xi'. apply within_Q_iff_abs.
  pose proof (Q_upper_pos e a) as ha. pose proof (Q_upper_pos e b) as hb.
  pose proof e.2 as he. pose proof a.2 as hae. pose proof b.2 as hbe.
  pose proof n.2 as hn. cbn in *.
  revert ha hb hae hbe xi'. generalize a.1 b.1. clear a b. intros a b ha hb hae hbe xi'.
  set (D := / a - / b).
  assert (hD : D * (a * b) = b - a).
  { unfold D. q_field. split; intro h.
    - exact (match Q_pos_ne_zero _ hb (Qeq_paths _ _ h) with end).
    - exact (match Q_pos_ne_zero _ ha (Qeq_paths _ _ h) with end). }
  assert (hab : 0 < a * b) by exact (strict_ordered_ring_mult_pos _ _ ha hb).
  assert (hD' : Q_abs D * (a * b) = Q_abs (a - b)).
  { rewrite <- (Q_abs_of_nonneg (a * b)) by exact (Q_lt_le _ _ hab).
    rewrite <- Q_abs_mult, hD. apply Q_abs_minus_sym. }
  assert (hee : e.1 * e.1 ≤ a * b).
  { pose proof (Q_mult_le_l e.1 _ _ (Q_lt_le _ _ he) hbe).
    pose proof (Q_mult_le_r b _ _ (Q_lt_le _ _ hb) hae). linarith. }
  pose proof (Q_mult_le_l (Q_abs D) _ _ (Q_abs_nonneg D) hee) as h1.
  assert (h2 : Q_abs D * (e.1 * e.1) < n.1) by linarith.
  pose proof (Q_inv_pos _ (strict_ordered_ring_mult_pos _ _ he he)) as hi.
  pose proof (Q_mult_lt_r _ _ _ hi h2) as h3.
  assert (r : Q_abs D * (e.1 * e.1) * / (e.1 * e.1) = Q_abs D).
  { q_field. intro h. exact (match Q_pos_ne_zero _ he (Qeq_paths _ _ h) with end). }
  rewrite r in h3.
  assert (r' : 1 / (e.1 * e.1) * n.1 = n.1 * / (e.1 * e.1)) by q_ring.
  rewrite r'. exact h3.
Qed.
