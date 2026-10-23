(** The constructive reals as an interface: an Archimedean constructive
    ordered field in which every Cauchy approximation has a limit,
    with no decidable trichotomy. Two elements are [e]-close when each
    is below the other plus [e], the absolute value of their difference
    being below [e] in a field with absolute values; at a positive
    rational this is the closeness [closeness_cof] of a premetric
    space (Numbers/Premetric), whose Cauchy approximations and limits
    the interface uses. A field is Archimedean when a rational lies
    strictly between any two elements one below the other; an
    Archimedean field is a premetric space, separated and rounded by
    rationals between its elements. So a Cauchy approximation has at
    most one limit, Cauchy completeness, which gives the limit itself,
    is a property, and the constant approximation has its value as
    limit. The rationals are Archimedean, and there the closeness is
    Numbers/PremetricQ's.

    Original. HoTT Book (first edition, current online build)
    Definition 11.2.7 (ordered field), the paragraph before Theorem
    11.2.8 (archimedean), Definition 11.2.10 (Cauchy approximation and
    its limit) and section 11.3.4 (Cauchy complete), statements only.
    Closeness is the relation [x ∼ε y] of the Book's Cauchy reals,
    stated as two strict inequalities rather than through an absolute
    value, which the interface does not name.

    Contents:
    1. Closeness
    2. The Archimedean property
    3. An Archimedean field is a premetric space
    4. The interface [IsConstructiveReals]; limits are unique
    5. The rationals

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, RationalsConstructive, OfQConstructive, QPos,
    Linarith, Premetric, PremetricQ; Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Group, Ring, ApartRing,
    Field, ConstructiveField, PseudoOrder, PseudoOrderedRing,
    ConstructiveOrderedField, OrderedRing, OrderedField; HoTT Basics,
    Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring ApartRing
  Field ConstructiveField PseudoOrder PseudoOrderedRing ConstructiveOrderedField OrderedRing
  OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax RationalsConstructive OfQConstructive QPos
  Linarith Premetric PremetricQ.
Local Open Scope hierarchy_scope.

(** * 1. Closeness *)

(** The positive rationals [Qpos] and [qpos_plus] are Numbers/QPos. *)

Section Closeness.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  Definition close (e : Q) (a b : F) : Type
    := prod (a < b + cof_of_Q e) (b < a + cof_of_Q e).

  Definition close_sym (e : Q) (a b : F) (c : close e a b) : close e b a := (snd c, fst c).

  Lemma lt_plus_pos (a c : F) (p : 0 < c) : a < a + c.
  Proof.
    refine (transport (fun w => w < a + c) (monoid_unit_r (op := plus) a) _).
    exact (pseudo_ordered_ring_plus_lt_l a 0 c p).
  Qed.

  Lemma close_refl `{Funext} (e : Q) (p : 0 < e) (a : F) : close e a a.
  Proof.
    pose proof (lt_plus_pos a _ (cof_of_Q_pos e p)) as q. exact (q, q).
  Qed.

  (** Closeness at a positive rational [e] is [close e.1], the
      closeness of a premetric space. At [Q] it is not
      Numbers/PremetricQ's [closeness_Q], which instance search takes
      first; [within_cof_Q] shows that the two agree. *)
  Global Instance closeness_cof : Closeness F | 100 := fun e a b => close e.1 a b.

  (** * 2. The Archimedean property *)

  Definition IsCofArchimedean : Type
    := forall a b : F, a < b -> merely { q : Q & prod (a < cof_of_Q q) (cof_of_Q q < b) }.

End Closeness.

Arguments IsCofArchimedean F {_ _ _ _ _ _ _ _ _ _ _ _}.

(** * 3. An Archimedean field is a premetric space *)

Section PreMetric.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  Lemma lt_plus_of_sub_lt (a b x : F) (p : a - b < x) : a < b + x.
  Proof.
    refine (transport (fun w => w < b + x) (abgroup_op_inv_cancel (op := plus) b a) _).
    exact (pseudo_ordered_ring_plus_lt_l b _ _ p).
  Qed.

  Lemma sub_lt_of_lt_plus (a b x : F) (p : a < b + x) : a - b < x.
  Proof.
    apply (pseudo_plus_lt_cancel_l b).
    exact (transport (fun w => w < b + x) (abgroup_op_inv_cancel (op := plus) b a)^ p).
  Qed.

  Lemma close_lt_mono (d e : Q) (a b : F) (p : d < e) (c : a < b + cof_of_Q d)
    : a < b + cof_of_Q e.
  Proof. exact (HoTT.Basics.Overture.transitivity c (pseudo_ordered_ring_plus_lt_l b _ _ (cof_of_Q_lt d e p))). Qed.

  Lemma close_mono (d e : Q) (a b : F) (p : d < e) (c : close d a b) : close e a b.
  Proof. exact (close_lt_mono d e a b p (fst c), close_lt_mono d e b a p (snd c)). Qed.

  Lemma close_triangular_lt (e d : Q) (u v w : F)
    (p : u < v + cof_of_Q e) (q : v < w + cof_of_Q d)
    : u < w + cof_of_Q (e + d).
  Proof.
    refine (transport (fun t => u < t) _
              (HoTT.Basics.Overture.transitivity p (pseudo_plus_lt_r _ _ (cof_of_Q e) q))).
    refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus w) _).
    exact (abgroup_comm _ _ @ (cof_of_Q_plus e d)^).
  Qed.

  (** Below [b] by every positive rational, [a] is not above [b]: a
      rational [q] below [a - b] would give [a < b + q < a]. *)
  Lemma not_lt_of_close_all (arch : IsCofArchimedean F) (a b : F)
    (c : forall e : Qpos, a < b + cof_of_Q e.1) : ~ (b < a).
  Proof.
    intro lt.
    refine (Trunc_rec _ (arch 0 (a - b) (fst (pseudo_lt_minus_pos b a) lt))).
    intros [q [q0 qa]].
    pose proof (transport (fun w => b + cof_of_Q q < w) (abgroup_op_inv_cancel (op := plus) b a)
                  (pseudo_ordered_ring_plus_lt_l b _ _ qa)) as r.
    exact (pseudo_order_antisym _ _ (c (q; cof_of_Q_pos_reflect q q0), r)).
  Qed.

  Context (arch : IsCofArchimedean F).

  (** For [a] within [e] of [b], rationals [q1] above [a - b] and [q2]
      above [b - a], both below [e]; the larger of [q1], [q2] and
      [e / 2] is a smaller index at which they are close. *)
  Lemma close_rounded (e : Qpos) (a b : F) (c : close e.1 a b)
    : merely { d : Qpos & { d' : Qpos & prod (e = qpos_plus d d') (close d.1 a b) } }.
  Proof.
    destruct c as [c1 c2].
    pose proof (arch _ _ (sub_lt_of_lt_plus _ _ _ c1)) as m1.
    pose proof (arch _ _ (sub_lt_of_lt_plus _ _ _ c2)) as m2.
    strip_truncations. destruct m1 as [q1 [l1 u1]], m2 as [q2 [l2 u2]].
    apply cof_of_Q_lt_reflect in u1, u2.
    set (m := Q_max (Q_max q1 q2) (qpos_half e).1).
    assert (mpos : 0 < m).
    { exact (Q_lt_le_trans _ _ _ (qpos_half e).2 (Q_le_max_r _ _)). }
    assert (me : m < e.1).
    { apply Q_max_lt; [ exact (Q_max_lt _ _ _ u1 u2) | ].
      clear m mpos. destruct e as [e ep]. cbn. unfold Q_two. linarith. }
    apply tr. exists (m; mpos). exists (qpos_diff m e.1 me). split.
    - exact (path_qpos (d := e) (e := qpos_plus (m; mpos) (qpos_diff m e.1 me)) (qpos_diff_pr m e.1 me)).
    - split; apply lt_plus_of_sub_lt; cbn.
      + exact (pseudo_lt_le_trans _ _ _ l1
                 (cof_of_Q_le _ _ (Q_le_trans _ _ _ (Q_le_max_l _ _) (Q_le_max_l _ _)))).
      + exact (pseudo_lt_le_trans _ _ _ l2
                 (cof_of_Q_le _ _ (Q_le_trans _ _ _ (Q_le_max_r _ _) (Q_le_max_l _ _)))).
  Qed.

  Definition ispremetric_cof : IsPreMetric F.
  Proof.
    split.
    - intros e a b. exact _.
    - intros e a. exact (close_refl e.1 e.2 a).
    - intros e a b. exact (close_sym e.1 a b).
    - intros a b c.
      exact (nlt_antisym a b (not_lt_of_close_all arch b a (fun e => snd (c e)))
               (not_lt_of_close_all arch a b (fun e => fst (c e)))).
    - intros u v w e d p q.
      exact (close_triangular_lt _ _ _ _ _ (fst p) (fst q),
             transport (fun t => w < u + cof_of_Q t) (abgroup_comm d.1 e.1)
               (close_triangular_lt _ _ _ _ _ (snd q) (snd p))).
    - intros e u v. split; [ exact (close_rounded e u v) | ].
      intro m. strip_truncations. destruct m as [d [d' [p c]]].
      refine (transport (fun t => close t.1 u v) p^ (close_mono d.1 _ u v _ c)).
      destruct d' as [d' dp]. cbn. linarith.
  Qed.

End PreMetric.

(** * 4. The interface [IsConstructiveReals]; limits are unique *)

Class IsConstructiveReals (F : Type)
  `{Plus F, Mult F, Zero F, One F, Neg F, Apart F} `{!Recip F} `{Le F, Lt F, Meet F, Join F} := {
  cr_field :: IsConstructiveOrderedField F ;
  cr_archimedean : IsCofArchimedean F ;
  cr_limit : forall x : Approximation F, { l : F & IsApproxLimit x l } }.

Global Instance ispremetric_cr `{Funext} {F : Type} `{IsConstructiveReals F}
  : IsPreMetric F
  := ispremetric_cof cr_archimedean.

(** Cauchy completeness gives the limit itself, but the limit is
    unique (Numbers/Premetric's [approx_limit_unique]), so being the
    constructive reals is a property. *)
Global Instance ishprop_isconstructivereals `{Funext} (F : Type)
  `{Plus F, Mult F, Zero F, One F, Neg F, Apart F} `{!Recip F} `{Le F, Lt F, Meet F, Join F}
  : IsHProp (IsConstructiveReals F).
Proof.
  apply hprop_allpath. intros [a1 a2 a3] [b1 b2 b3].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2).
  apply ap. apply path_forall; intro x.
  pose proof (ispremetric_cof a2). pose proof (ishprop_approx_limit x). apply path_ishprop.
Qed.

(** In the constructive reals the limit of a constant approximation
    is its value. *)
Lemma cr_limit_const `{Funext} {F : Type} `{IsConstructiveReals F} (c : F)
  : (cr_limit (const_approximation c)).1 = c.
Proof. exact (approx_limit_unique _ _ _ (cr_limit _).2 (approx_limit_const c)). Qed.

(** * 5. The rationals *)

(** The midpoint of [a < b] lies between them, so the rationals are
    Archimedean as a constructive ordered field. *)
Lemma iscofarchimedean_Q `{Funext}
  : @IsCofArchimedean Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q.
Proof.
  intros a b p. apply tr. exists (Q_mid a b).
  rewrite cof_of_Q_Q. exact (Q_mid_lt_l a b p, Q_mid_lt_r a b p).
Qed.

(** Closeness at [Q] is decided by computation. *)
Example close_Q `{Funext}
  : @close Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q
      (frac 1 2 tt) 0 (frac 1 3 tt)
  := (idpath, idpath).

(** At [Q] the closeness of the ordered field is Numbers/PremetricQ's:
    [q < r + e] and [r < q + e] exactly when [- e < q - r < e]. *)
Lemma within_cof_Q `{Funext} (e : Qpos) (q r : Q)
  : @within Q (@closeness_cof Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join
                 isconstructiveorderedfield_Q) e q r
    <-> within e q r.
Proof.
  unfold within, closeness_cof, close, closeness_Q. rewrite !cof_of_Q_Q.
  split; intros [a b]; split; linarith.
Qed.

(** The constant approximation at [1/3] converges to [1/3]. *)
Example approx_limit_const_Q `{Funext}
  : @IsApproxLimit Q (@closeness_cof Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join
                        isconstructiveorderedfield_Q)
      (@const_approximation Q _ (ispremetric_cof iscofarchimedean_Q) (frac 1 3 tt))
      (frac 1 3 tt)
  := @approx_limit_const Q _ (ispremetric_cof iscofarchimedean_Q) _.
