(** The rationals are a premetric space: [q] is within [e] of [r]
    when [- e < q - r < e]. The relation is a proposition, reflexive,
    symmetric, separated, triangular and rounded; rounded by taking,
    for [q] within [e] of [r], the index halfway between the larger of
    [q - r] and [r - q] and [e].

    Re-proved from Coq-HoTT Classes.theory.premetric ([Q_close], and of
    section rationals [Q_close_symm], [Q_triangular_one],
    [Q_triangular], [Qclose_separating_not_lt], [Qclose_separating],
    [Qclose_rounded], [Q_premetric]) onto the Quince tower, over
    Numbers/Rationals. Differences: the bound in roundedness is the
    larger of [q - r] and [r - q] by [Q_max], where upstream uses the
    absolute value (Numbers/QAbs' [Q_abs]; upstream's [Qclose_alt] is
    Numbers/PremetricQOps' [within_Q_iff_abs]); separation is by
    trichotomy on [Q] directly, with no apartness; [Q_triangular_one]
    and [Qclose_separating_not_lt] are not lemmas here but steps of
    [istriangular_Q] and [isseparated_Q]; the inequalities are by
    [linarith].

    Contents:
    1. Closeness on [Q]
    2. [Q] is a premetric space [ispremetric_Q]

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.premetric (`Q_close` and
    the rationals' premetric instance); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1054 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField
  CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith QPos Premetric.
Local Open Scope hierarchy_scope.

(** * 1. Closeness on [Q] *)

Global Instance closeness_Q : Closeness Q
  := fun e q r => prod (- e.1 < q - r) (q - r < e.1).

Example within_Q_example
  : within (A := Q) (frac 1 2 tt; idpath) (frac 1 3 tt) (frac 1 4 tt) := (idpath, idpath).

(** * 2. [Q] is a premetric space *)

Lemma within_Q_refl (e : Qpos) (q : Q) : within e q q.
Proof. pose proof e.2 as h. cbn in h. split; cbn; linarith. Qed.

Lemma within_Q_symm (e : Qpos) (q r : Q) : within e q r -> within e r q.
Proof. intros [a b]. split; cbn in *; linarith. Qed.

Global Instance istriangular_Q : IsTriangular Q.
Proof. intros u v w e d [a b] [a' b']. split; cbn in *; linarith. Qed.

Global Instance isseparated_Q : IsSeparated Q.
Proof.
  intros q r E.
  destruct (ordered_field_trichotomy q r) as [[l | p] | l].
  - destruct (E (qpos_diff q r l)) as [a _]. cbn in a. linarith.
  - exact p.
  - destruct (E (qpos_diff r q l)) as [_ b]. cbn in b. linarith.
Qed.

Global Instance isrounded_Q : IsRounded Q.
Proof.
  intros e q r. split.
  - intros [a b]. cbn in a, b. apply tr.
    pose proof (Q_le_max_l (q - r) (r - q)) as m1.
    pose proof (Q_le_max_r (q - r) (r - q)) as m2.
    assert (m3 : Q_max (q - r) (r - q) < e.1) by (apply Q_max_lt; linarith).
    revert m1 m2 m3. generalize (Q_max (q - r) (r - q)). intros m m1 m2 m3.
    assert (pd : 0 < (m + e.1) / Q_two) by (unfold Q_two; linarith).
    assert (pd' : 0 < e.1 - (m + e.1) / Q_two) by (unfold Q_two; linarith).
    exists ((m + e.1) / Q_two; pd), (e.1 - (m + e.1) / Q_two; pd'). split.
    + apply path_qpos. cbn. cring_paths.
    + split; cbn; unfold Q_two; linarith.
  - intro m. strip_truncations. destruct m as [d [d' [p [a b]]]].
    pose proof d'.2 as h. cbn in h, a, b.
    rewrite p. split; cbn; linarith.
Qed.

Global Instance ispremetric_Q : IsPreMetric Q.
Proof.
  constructor.
  - intros e q r. exact _.
  - exact within_Q_refl.
  - exact within_Q_symm.
  - exact _.
  - exact _.
  - exact _.
Qed.

(** The constant approximation has its value as limit. *)
Example isapproxlimit_const_Q (q : Q) : IsApproxLimit (const_approximation q) q
  := fun e d => within_Q_refl _ q.
