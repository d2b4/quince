(** The constructive reals as an interface: an Archimedean constructive
    ordered field in which every Cauchy approximation has a limit,
    with no decidable trichotomy. Two elements are [e]-close when each
    is below the other plus [e], the absolute value of their difference
    being below [e] in a field with absolute values. A Cauchy
    approximation is a map [x] from the positive rationals with [x δ]
    and [x ε] [(δ + ε)]-close; [l] is its limit when [x ε] and [l] are
    [(ε + θ)]-close for all [ε], [θ]. A field is Archimedean when a
    rational lies strictly between any two elements one below the
    other. In an Archimedean field a Cauchy approximation has at most
    one limit, so Cauchy completeness, which gives the limit itself,
    is a property; the constant approximation has its value as limit;
    and the rationals are Archimedean.

    Original. HoTT Book (first edition, current online build)
    Definition 11.2.7 (ordered field), the paragraph before Theorem
    11.2.8 (archimedean), Definition 11.2.10 (Cauchy approximation and
    its limit) and section 11.3.4 (Cauchy complete), statements only.
    Closeness is the relation [x ∼ε y] of the Book's Cauchy reals,
    stated here without an absolute value, since a lattice-ordered
    constructive field need not have [x ⊔ y < z] from [x < z] and
    [y < z].

    Contents:
    1. Positive rationals and closeness
    2. Cauchy approximations, limits and the Archimedean property
    3. The interface [IsConstructiveReals]
    4. Limits are unique
    5. The rationals

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, RationalsConstructive, OfQConstructive, Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Ring, ApartRing,
    Field, ConstructiveField, PseudoOrder, PseudoOrderedRing,
    ConstructiveOrderedField, OrderedRing, OrderedField; HoTT Basics,
    Types, Truncations; Stdlib Setoid, Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  Field ConstructiveField PseudoOrder PseudoOrderedRing ConstructiveOrderedField OrderedRing
  OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax RationalsConstructive OfQConstructive.
From Stdlib Require Import Setoid Field.
Local Open Scope hierarchy_scope.

(** * 1. Positive rationals and closeness *)

Definition Qpos : Type := { e : Q & 0 < e }.

Definition qpos_plus (d e : Qpos) : Qpos
  := (d.1 + e.1; plus_pos_nonneg d.1 e.1 d.2 (strict_ordered_ring_lt_le 0 e.1 e.2)).

Example qpos_plus_Q
  : Q_eqb (qpos_plus (frac 1 2 tt; idpath) (frac 1 3 tt; idpath)).1 (frac 1 2 tt + frac 1 3 tt) = true
  := idpath.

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

  (** * 2. Cauchy approximations, limits and the Archimedean property *)

  Definition IsCauchyApprox (x : Qpos -> F) : Type
    := forall d e : Qpos, close (d.1 + e.1) (x d) (x e).

  Definition IsLimit (x : Qpos -> F) (l : F) : Type
    := forall e t : Qpos, close (e.1 + t.1) (x e) l.

  Definition IsCofArchimedean : Type
    := forall a b : F, a < b -> merely { q : Q & prod (a < cof_of_Q q) (cof_of_Q q < b) }.

  Lemma iscauchyapprox_const `{Funext} (c : F) : IsCauchyApprox (fun _ => c).
  Proof. intros d e. exact (close_refl _ (qpos_plus d e).2 c). Qed.

  Lemma islimit_const `{Funext} (c : F) : IsLimit (fun _ => c) c.
  Proof. intros e t. exact (close_refl _ (qpos_plus e t).2 c). Qed.

End Closeness.

Arguments IsCofArchimedean F {_ _ _ _ _ _ _ _ _ _ _ _}.

(** * 3. The interface [IsConstructiveReals] *)

Class IsConstructiveReals (F : Type)
  `{Plus F, Mult F, Zero F, One F, Neg F, Apart F} `{!Recip F} `{Le F, Lt F, Meet F, Join F} := {
  cr_field :: IsConstructiveOrderedField F ;
  cr_archimedean : IsCofArchimedean F ;
  cr_limit : forall x : Qpos -> F, IsCauchyApprox x -> { l : F & IsLimit x l } }.

(** * 4. Limits are unique *)

Lemma Q_quarter_pos (q : Q) (p : 0 < q) : 0 < q / Q_two / Q_two.
Proof.
  exact (strict_ordered_ring_mult_pos _ _ (strict_ordered_ring_mult_pos _ _ p Q_half_pos)
           Q_half_pos).
Qed.

Lemma Q_quarters (q : Q) : let e := q / Q_two / Q_two in (e + e) + (e + e) = q.
Proof. unfold Q_two. apply Qeq_paths. field. exact Q_two_Qneq. Qed.

Section Uniqueness.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  Lemma plus_sub_cancel (a b : F) : a + (b - a) = b.
  Proof.
    refine (ap (plus a) (abgroup_comm _ _) @ sg_assoc (op := plus) _ _ _ @ _).
    refine (ap (fun w => w + b) (group_inv_r (op := plus) (unit := zero) a) @ _).
    exact (monoid_unit_l (op := plus) (unit := zero) b).
  Qed.

  (** If [l < l'], a rational [q] lies between [0] and [l' - l]; at a
      quarter [e] of it, [l' < x e + (e + e) < l + q < l']. *)
  Lemma limit_not_lt (arch : IsCofArchimedean F) (x : Qpos -> F) (l l' : F)
    (p : IsLimit x l) (p' : IsLimit x l')
    : ~ (l < l').
  Proof.
    intro lt.
    refine (Trunc_rec _ (arch 0 (l' - l) (fst (pseudo_lt_minus_pos l l') lt))).
    intros [q [q0 ql]].
    pose (ep := (q / Q_two / Q_two; Q_quarter_pos q (cof_of_Q_pos_reflect q q0)) : Qpos).
    pose proof (fst (p ep ep)) as c1. pose proof (snd (p' ep ep)) as c2. cbn in c1, c2.
    set (c := cof_of_Q (ep.1 + ep.1)) in *.
    pose proof (HoTT.Basics.Overture.transitivity c2 (pseudo_plus_lt_r _ _ c c1)) as r1.
    assert (e2 : l + c + c = l + cof_of_Q q).
    { refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus l) _).
      exact ((cof_of_Q_plus _ _)^ @ ap cof_of_Q (Q_quarters q)). }
    pose proof (transport (fun w => _ < w) (plus_sub_cancel l l')
                  (pseudo_ordered_ring_plus_lt_l l _ _ ql)) as r2.
    exact (pseudo_order_antisym _ _ (transport (fun w => l' < w) e2 r1, r2)).
  Qed.

  Lemma limit_unique (arch : IsCofArchimedean F) (x : Qpos -> F) (l l' : F)
    (p : IsLimit x l) (p' : IsLimit x l')
    : l = l'.
  Proof. exact (nlt_antisym l l' (limit_not_lt arch x l l' p p') (limit_not_lt arch x l' l p' p)). Qed.

  Lemma ishprop_limit (arch : IsCofArchimedean F) (x : Qpos -> F)
    : IsHProp { l : F & IsLimit x l }.
  Proof.
    apply hprop_allpath. intros [l p] [l' p'].
    apply path_sigma_hprop. exact (limit_unique arch x l l' p p').
  Qed.

End Uniqueness.

(** Cauchy completeness gives the limit itself, but the limit is
    unique, so being the constructive reals is a property. *)
Global Instance ishprop_isconstructivereals `{Funext} (F : Type)
  `{Plus F, Mult F, Zero F, One F, Neg F, Apart F} `{!Recip F} `{Le F, Lt F, Meet F, Join F}
  : IsHProp (IsConstructiveReals F).
Proof.
  apply hprop_allpath. intros [a1 a2 a3] [b1 b2 b3].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2).
  apply ap. apply path_forall; intro x. apply path_forall; intro c.
  pose proof (ishprop_limit a2 x). apply path_ishprop.
Qed.

(** In the constructive reals the limit of a constant approximation
    is its value. *)
Lemma cr_limit_const `{Funext} {F : Type} `{IsConstructiveReals F} (c : F)
  : (cr_limit (fun _ => c) (iscauchyapprox_const c)).1 = c.
Proof.
  exact (limit_unique cr_archimedean _ _ _ (cr_limit _ _).2 (islimit_const c)).
Qed.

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

(** A constant approximation is a Cauchy approximation and converges
    to its value. *)
Example iscauchyapprox_const_Q `{Funext}
  : @IsCauchyApprox Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q
      (fun _ => frac 1 3 tt)
  := iscauchyapprox_const _.

Example islimit_const_Q `{Funext}
  : @IsLimit Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q
      (fun _ => frac 1 3 tt) (frac 1 3 tt)
  := islimit_const _.
