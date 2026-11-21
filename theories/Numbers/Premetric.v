(** Premetric spaces: a closeness relation [within e x y], "x is
    within e of y", for each positive rational [e], that is a
    proposition, reflexive, symmetric, separated (points close at
    every [e] are equal), triangular ([within e u v] and [within d v w]
    give [within (e + d) u w]) and rounded ([within e u v] exactly when
    it holds at some [d] with [e = d + d']). A premetric space is a
    set. Cauchy approximations, their limits, and Cauchy completeness;
    a constant approximation converges to its value; closeness at [e]
    gives closeness at any larger [d]; a Cauchy approximation has at
    most one limit, so having one is a proposition; and closeness
    passes through approximations to their limits.

    Re-proved from Coq-HoTT Classes.theory.premetric ([Closeness],
    [Separated], [Triangular], [Rounded], [PreMetric], [premetric_hset],
    [Approximation], [approx_eq], [IsLimit], [Lim], [CauchyComplete],
    [rounded_plus], [rounded_le], and section cauchy: [limit_unique],
    [equiv_through_approx0], [equiv_through_approx], [equiv_lim_lim],
    [lim_same_distance]) onto the Quince tower; HoTT Book section 11.3
    for the notions, there only for the Cauchy reals' relation [∼]
    (Definition 11.3.2, p. 385) and its characterisation (rounded,
    p. 392). Differences: the relation is [within], not
    [close], which Numbers/ConstructiveReals names for ordered fields;
    the classes are [IsSeparated], [IsTriangular], [IsRounded] and
    [IsPreMetric], and reflexivity and symmetry are its fields stated
    directly; sums of positive rationals are [qpos_plus] of
    Numbers/QPos; renamed are [premetric_hset] ([ishset_premetric]),
    [approx_eq] ([path_approximation]), [IsLimit] ([IsApproxLimit]),
    [CauchyComplete] ([IsCauchyComplete]), [rounded_plus] and
    [rounded_le] ([within_plus], [within_le]), [equiv_*] ([within_*])
    and [limit_unique] ([approx_limit_unique]); the lemmas need no
    [Univalence].

    Contents:
    1. The classes
    2. A premetric space is a set
    3. Cauchy approximations, limits and completeness
    4. Rounded closeness grows with its index
    5. Limits are unique, and closeness through limits

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.premetric (the classes,
    approximations, limits, section cauchy); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1054 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsTactic RationalsMinMax QPos.
Local Open Scope hierarchy_scope.

(** * 1. The classes *)

Class Closeness (A : Type) := within : Qpos -> A -> A -> Type.

Class IsSeparated (A : Type) `{Closeness A}
  := within_separated : forall x y : A, (forall e, within e x y) -> x = y.

Class IsTriangular (A : Type) `{Closeness A}
  := within_triangular : forall (u v w : A) (e d : Qpos),
       within e u v -> within d v w -> within (qpos_plus e d) u w.

Class IsRounded (A : Type) `{Closeness A}
  := within_rounded : forall (e : Qpos) (u v : A),
       within e u v <-> merely { d : Qpos & { d' : Qpos & prod (e = qpos_plus d d') (within d u v) } }.

Class IsPreMetric (A : Type) `{Closeness A} := {
  premetric_mere :: forall e (x y : A), IsHProp (within e x y) ;
  premetric_refl : forall e (x : A), within e x x ;
  premetric_symm : forall e (x y : A), within e x y -> within e y x ;
  premetric_separated :: IsSeparated A ;
  premetric_triangular :: IsTriangular A ;
  premetric_rounded :: IsRounded A }.

Arguments premetric_refl {A _ _} e x.
Arguments premetric_symm {A _ _} e {x y} _.

(** * 2. A premetric space is a set *)

Global Instance ishset_premetric `{Funext} {A : Type} `{IsPreMetric A} : IsHSet A.
Proof.
  apply (@ishset_hrel_subpaths _ (fun x y => forall e, within e x y)).
  - intros x e. exact (premetric_refl e x).
  - exact _.
  - exact within_separated.
Qed.

(** * 3. Cauchy approximations, limits and completeness *)

Record Approximation (A : Type) `{Closeness A} := {
  approximate :> Qpos -> A ;
  approx_within : forall d e : Qpos, within (qpos_plus d e) (approximate d) (approximate e) }.

Arguments approximate {A _} _ _.
Arguments approx_within {A _} _ _ _.

(** An approximation is determined by its values. *)
Lemma path_approximation `{Funext} {A : Type} `{Closeness A}
  `{forall e (x y : A), IsHProp (within e x y)} (x y : Approximation A)
  : approximate x = approximate y -> x = y.
Proof.
  destruct x as [x Ex], y as [y Ey]. cbn. intro p. destruct p.
  apply ap. apply path_ishprop.
Qed.

Definition IsApproxLimit {A : Type} `{Closeness A} (x : Approximation A) (l : A) : Type
  := forall e d : Qpos, within (qpos_plus e d) (x d) l.

Class Lim (A : Type) `{Closeness A} := lim : Approximation A -> A.

Class IsCauchyComplete (A : Type) `{Closeness A} `{Lim A}
  := cauchy_complete : forall x : Approximation A, IsApproxLimit x (lim x).

(** The constant approximation, in a reflexive closeness. *)
Definition const_approximation {A : Type} `{IsPreMetric A} (a : A) : Approximation A
  := {| approximate := fun _ => a ; approx_within := fun d e => premetric_refl _ a |}.

Definition approx_limit_const {A : Type} `{IsPreMetric A} (a : A)
  : IsApproxLimit (const_approximation a) a
  := fun e d => premetric_refl _ a.

Example const_approximation_value {A : Type} `{IsPreMetric A} (a : A) (e : Qpos)
  : const_approximation a e = a := idpath.

(** * 4. Rounded closeness grows with its index *)

Section Rounded.

  Context {A : Type} `{Closeness A} `{!IsRounded A}.

  Lemma within_plus (d d' : Qpos) (u v : A) (xi : within d u v)
    : within (qpos_plus d d') u v.
  Proof. apply within_rounded. exact (tr (d; (d'; (idpath, xi)))). Qed.

  Lemma within_le (e : Qpos) (u v : A) (xi : within e u v) (d : Qpos) (p : e.1 ≤ d.1)
    : within d u v.
  Proof.
    destruct (Q_le_lt_dec d.1 e.1) as [q | q].
    - assert (r : e = d) by exact (@path_qpos e d (Q_le_antisym _ _ p q)).
      exact (transport (fun t => within t u v) r xi).
    - assert (r : qpos_plus e (qpos_diff _ _ q) = d)
        by exact (@path_qpos (qpos_plus e (qpos_diff _ _ q)) d (qpos_diff_pr _ _ q)^).
      exact (transport (fun t => within t u v) r (within_plus _ _ u v xi)).
  Qed.

End Rounded.

(** * 5. Limits are unique, and closeness through limits *)

Section Limits.

  Context {A : Type} `{IsPreMetric A}.

  Theorem approx_limit_unique (x : Approximation A) (l1 l2 : A)
    (E1 : IsApproxLimit x l1) (E2 : IsApproxLimit x l2) : l1 = l2.
  Proof.
    apply within_separated. intro e.
    set (q := qpos_half (qpos_half e)).
    assert (r : qpos_plus (qpos_plus q q) (qpos_plus q q) = e).
    { apply path_qpos. cbn. unfold Q_two. cfield_paths. exact Q_two_neq. }
    refine (transport (fun t => within t l1 l2) r _).
    exact (within_triangular _ (x q) _ _ _ (premetric_symm _ (E1 q q)) (E2 q q)).
  Qed.

  (** So having a limit is a proposition. *)
  Lemma ishprop_approx_limit `{Funext} (x : Approximation A)
    : IsHProp { l : A & IsApproxLimit x l }.
  Proof.
    apply hprop_allpath. intros [l1 E1] [l2 E2].
    apply path_sigma_hprop. exact (approx_limit_unique x l1 l2 E1 E2).
  Qed.

  Lemma within_through_approx0 (y : Approximation A) (ly : A) (E1 : IsApproxLimit y ly)
    (u : A) (e d : Qpos) (xi : within e u (y d))
    : within (qpos_plus e d) u ly.
  Proof.
    pose proof (fst (within_rounded _ _ _) xi) as m.
    strip_truncations. destruct m as [d0 [d' [He E2]]].
    assert (r : qpos_plus d0 (qpos_plus d' d) = qpos_plus e d).
    { rewrite He. exact (qpos_plus_assoc _ _ _). }
    exact (transport (fun t => within t u ly) r (within_triangular _ _ _ _ _ E2 (E1 d' d))).
  Qed.

  Context {Alim : Lim A} `{!IsCauchyComplete A}.

  Lemma within_through_approx (u : A) (y : Approximation A) (e d : Qpos)
    (xi : within e u (y d)) : within (qpos_plus e d) u (lim y).
  Proof. exact (within_through_approx0 y _ (cauchy_complete y) u e d xi). Qed.

  Lemma within_lim_lim (x y : Approximation A) (e d n e' : Qpos)
    (He : e = qpos_plus (qpos_plus d n) e') (xi : within e' (x d) (y n))
    : within e (lim x) (lim y).
  Proof.
    assert (r : qpos_plus (qpos_plus e' d) n = e).
    { rewrite He. apply path_qpos. cbn. cring_paths. }
    refine (transport (fun t => within t (lim x) (lim y)) r _).
    apply within_through_approx. apply premetric_symm.
    apply within_through_approx. exact (premetric_symm _ xi).
  Qed.

  Lemma lim_same_distance (x y : Approximation A) (e : Qpos)
    (E : forall d n, within (qpos_plus e d) (x n) (y n))
    (d : Qpos) : within (qpos_plus e d) (lim x) (lim y).
  Proof.
    refine (within_lim_lim x y _ (qpos_third d) (qpos_third d)
      (qpos_plus e (qpos_third d)) _ (E _ _)).
    pose proof (qpos_split3 d) as s.
    apply path_qpos. apply (ap (fun t : Qpos => t.1)) in s. cbn in s |- *.
    refine (ap (plus e.1) s @ _). cring_paths.
  Qed.

End Limits.
