(** Products and function spaces of premetric spaces. A pair is
    within [e] of a pair when both coordinates are; a function [f] is
    within [e] of [g] when, for some [d] and [d'] with [e = d + d'],
    every [f x] is within [d] of [g x], which keeps the balls open.
    Both closenesses make premetric spaces, and both carry limits
    computed coordinatewise and pointwise, with Cauchy completeness
    inherited from the factors.

    Re-proved from Coq-HoTT Classes.theory.premetric (sections
    close_prod: [close_prod], [close_prod_refl], [close_prod_symm],
    [close_prod_separated], [close_prod_triangular],
    [close_prod_rounded], [prod_premetric], [prod_lim],
    [prod_cauchy_complete]; and close_arrow: [close_arrow],
    [close_arrow_apply], [close_arrow_premetric], [arrow_lim],
    [arrow_cauchy_complete]) onto Numbers/Premetric; HoTT Book section
    11.3 for the notions. Differences: the relation is [within];
    roundedness of a product picks the larger of the two coordinates'
    indices by a case split, where upstream takes their join and the
    meet of the remainders, and its converse goes through each
    factor's roundedness, so a product needs no mereness hypothesis;
    upstream's [arrow_lim] is [lim_pointwise], since Categories/ has a
    [lim_arrow]; the lemmas need no [Univalence], and only
    the function space's separation needs [Funext].

    Contents:
    1. Products: closeness, a premetric space, limits, completeness
    2. Function spaces: closeness, a premetric space, limits,
       completeness

    Layer: Numbers.
    Dependencies: QPos, Premetric, PremetricQ and Int (for the
    examples), Rationals, RationalsRing,
    RationalsField, RationalsOrder, RationalsTactic, RationalsMinMax;
    Hierarchy Operations, Notations, Orders; HoTT Basics, Types,
    Truncations; Stdlib Setoid, Field.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsTactic RationalsMinMax QPos Premetric PremetricQ.
From Stdlib Require Import Setoid Field.
Local Open Scope hierarchy_scope.

(** * 1. Products *)

Global Instance closeness_prod {A B : Type} `{Closeness A} `{Closeness B}
  : Closeness (A * B)
  := fun e x y => prod (within e (fst x) (fst y)) (within e (snd x) (snd y)).

Example within_prod_Q
  : within (A := Q * Q) ((frac 1 2 tt; idpath) : Qpos)
      (frac 1 3 tt, frac 1 4 tt) (frac 1 4 tt, frac 1 3 tt)
  := ((idpath, idpath), (idpath, idpath)).

Section Prod.

  Context {A B : Type} `{Closeness A} `{Closeness B}.

  Global Instance isseparated_prod `{!IsSeparated A} `{!IsSeparated B}
    : IsSeparated (A * B).
  Proof.
    intros x y E. apply path_prod; apply within_separated; intro e.
    - exact (fst (E e)).
    - exact (snd (E e)).
  Qed.

  Global Instance istriangular_prod `{!IsTriangular A} `{!IsTriangular B}
    : IsTriangular (A * B).
  Proof.
    intros u v w e d E1 E2.
    exact (within_triangular _ _ _ _ _ (fst E1) (fst E2),
           within_triangular _ _ _ _ _ (snd E1) (snd E2)).
  Qed.

  Global Instance isrounded_prod `{!IsRounded A} `{!IsRounded B}
    : IsRounded (A * B).
  Proof.
    intros e u v. split.
    - intros [E1 E2].
      pose proof (fst (within_rounded _ _ _) E1) as m1.
      pose proof (fst (within_rounded _ _ _) E2) as m2.
      strip_truncations.
      destruct m1 as [d1 [d1' [p1 x1]]], m2 as [d2 [d2' [p2 x2]]].
      destruct (Q_le_lt_dec d1.1 d2.1) as [q | q].
      + exact (tr (d2; (d2'; (p2, (within_le d1 _ _ x1 d2 q, x2))))).
      + exact (tr (d1; (d1'; (p1, (x1, within_le d2 _ _ x2 d1 (Q_lt_le _ _ q)))))).
    - intro m. split; apply within_rounded; refine (Trunc_functor (-1) _ m);
        intros [d [d' [p x]]].
      + exact (d; (d'; (p, fst x))).
      + exact (d; (d'; (p, snd x))).
  Qed.

  Global Instance ispremetric_prod `{!IsPreMetric A} `{!IsPreMetric B}
    : IsPreMetric (A * B).
  Proof.
    split; [exact _ | | | exact _ ..].
    - intros e x. exact (premetric_refl e (fst x), premetric_refl e (snd x)).
    - intros e x y E. exact (premetric_symm e (fst E), premetric_symm e (snd E)).
  Qed.

  Context {Alim : Lim A} {Blim : Lim B}.

  (** The coordinates of an approximation of pairs. *)
  Definition approx_fst (xy : Approximation (A * B)) : Approximation A
    := {| approximate := fun e => fst (xy e) ;
          approx_within := fun d e => fst (approx_within xy d e) |}.

  Definition approx_snd (xy : Approximation (A * B)) : Approximation B
    := {| approximate := fun e => snd (xy e) ;
          approx_within := fun d e => snd (approx_within xy d e) |}.

  Example approx_fst_value (xy : Approximation (A * B)) (e : Qpos)
    : approx_fst xy e = fst (xy e) := idpath.

  Global Instance lim_prod : Lim (A * B)
    := fun xy => (lim (approx_fst xy), lim (approx_snd xy)).

  Example lim_prod_fst (xy : Approximation (A * B))
    : fst (lim xy) = lim (approx_fst xy) := idpath.

  Global Instance iscauchycomplete_prod
    `{!IsCauchyComplete A} `{!IsCauchyComplete B}
    : IsCauchyComplete (A * B).
  Proof.
    intros xy e d.
    exact (cauchy_complete (approx_fst xy) e d, cauchy_complete (approx_snd xy) e d).
  Qed.

End Prod.

(** * 2. Function spaces *)

(** Closeness of every value at [e] itself would give closed balls;
    the slack [d'] keeps them open, as upstream notes. *)
Global Instance closeness_arrow {A B : Type} `{Closeness B} : Closeness (A -> B)
  := fun e f g => merely { d : Qpos & { d' : Qpos &
       prod (e = qpos_plus d d') (forall x, within d (f x) (g x)) } }.

Section Arrow.

  Context {A B : Type} `{Closeness B} `{!IsPreMetric B}.

  Lemma within_arrow_apply (e : Qpos) (f g : A -> B) (E : within e f g) (x : A)
    : within e (f x) (g x).
  Proof.
    strip_truncations. destruct E as [d [d' [p E]]].
    exact (transport (fun t => within t (f x) (g x)) p^ (within_plus d d' _ _ (E x))).
  Qed.

  Global Instance ispremetric_arrow `{Funext} : IsPreMetric (A -> B).
  Proof.
    split.
    - intros e f g. exact _.
    - intros e f.
      exact (tr (qpos_half e; (qpos_half e; (qpos_split2 e, fun x => premetric_refl _ (f x))))).
    - intros e f g E. strip_truncations. destruct E as [d [d' [p E]]].
      exact (tr (d; (d'; (p, fun x => premetric_symm _ (E x))))).
    - intros f g E. apply path_forall. intro x. apply within_separated. intro e.
      exact (within_arrow_apply e f g (E e) x).
    - intros f g h e d E1 E2. strip_truncations.
      destruct E1 as [d1 [d1' [p1 E1]]], E2 as [d2 [d2' [p2 E2]]].
      refine (tr (qpos_plus d1 d2; (qpos_plus d1' d2'; (_, fun x =>
        within_triangular _ (g x) _ _ _ (E1 x) (E2 x))))).
      rewrite p1, p2. apply path_qpos. cbn. q_ring.
    - intros e f g. split.
      + intro E. strip_truncations. destruct E as [d [d' [p E]]].
        refine (tr (qpos_plus d (qpos_half d'); (qpos_half d'; (_,
          tr (d; (qpos_half d'; (idpath, E))))))).
        refine (p @ ap (qpos_plus d) (qpos_split2 d') @ qpos_plus_assoc _ _ _).
      + intro m. strip_truncations. destruct m as [d [d' [p E]]].
        exact (tr (d; (d'; (p, within_arrow_apply d f g E)))).
  Qed.

  Context {Blim : Lim B}.

  (** The values at [x] of an approximation of functions. *)
  Definition approx_at (f : Approximation (A -> B)) (x : A) : Approximation B
    := {| approximate := fun e => f e x ;
          approx_within := fun d e => within_arrow_apply _ _ _ (approx_within f d e) x |}.

  Example approx_at_value (f : Approximation (A -> B)) (x : A) (e : Qpos)
    : approx_at f x e = f e x := idpath.

  Global Instance lim_pointwise : Lim (A -> B) := fun f x => lim (approx_at f x).

  Example lim_arrow_at (f : Approximation (A -> B)) (x : A)
    : lim f x = lim (approx_at f x) := idpath.

  Global Instance iscauchycomplete_arrow `{!IsCauchyComplete B}
    : IsCauchyComplete (A -> B).
  Proof.
    intros f e d.
    refine (tr (qpos_plus (qpos_half e) d; (qpos_half e; (_,
      fun x => cauchy_complete (approx_at f x) (qpos_half e) d)))).
    apply path_qpos. cbn. unfold Q_two. q_field. exact Q_two_Qneq.
  Qed.

End Arrow.

(** Constant functions into [Q] at distance zero are within every [e],
    with the slack split in halves. *)
Example within_arrow_Q (e : Qpos)
  : within (A := Unit -> Q) e (fun _ => frac 1 3 tt) (fun _ => frac 1 3 tt)
  := tr (qpos_half e; (qpos_half e; (qpos_split2 e, fun _ => premetric_refl _ _))).
