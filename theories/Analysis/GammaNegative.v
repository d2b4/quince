(** [Γ] on the negative non-integers. A real [x] is regular when it is
    not [0, -1, -2, ...] ([gamma_regular]). Artin's (2.4) sets
    [Γ x = Γ (x + n) / (x (x + 1) ⋯ (x + n - 1))] for any [n] with
    [x + n > 0]; the value does not depend on [n] ([gamma_shift_indep]),
    and [gamma_all] takes [n = ⌈-x⌉ + 1]. Then [gamma_all] agrees with
    [Γ] on [(0, ∞)], satisfies [Γ (x + 1) = x Γ x] at every regular [x],
    and is the only function that does and is positive and log-convex
    on [(0, ∞)] with [Γ 1 = 1] ([gamma_all_unique]); and Gauss's
    formula [Γ x = lim nˣ n! / (x (x + 1) ⋯ (x + n))] holds at every
    regular [x] ([gauss_formula_all]).

    Original. The statements are E. Artin, The Gamma Function (transl.
    M. Butler, 1964): the definition (2.4), p. 12; Theorem 2.1, p. 14,
    on the whole of [Γ]'s domain, with the recurrence (1) assumed at
    every regular [x]; and (2.7), p. 15, at every [x] where [Γ] is
    defined. The proofs are Artin's: the recurrence carries
    [Analysis/BohrMollerup]'s uniqueness on [(0, ∞)] and
    [Analysis/GaussFormula]'s limit there to the left,
    by [Γₙ x = Γₙ (x + 1) (x + n + 1) / (x n)] (p. 15).

    Contents:
    1. Regular points
    2. [Γ] by (2.4)
    3. The recurrence, and Theorem 2.1 on the whole domain
    4. Gauss's formula at every regular point

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle.
From HoTT.Spaces.Nat Require Import Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Rpower TaylorPoly GammaReal BohrMollerup GaussFormula NatRound
  Sequences LimitAlgebra LimitOrder.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Regular points *)

(** [x] is not [0, -1, -2, ...]. *)
Definition gamma_regular (x : R) : Type := forall k : nat, x <> - INR k.

Lemma gamma_regular_pos (x : R) (hx : 0 < x) : gamma_regular x.
Proof.
  intros k e. pose proof (INR_nonneg k). rewrite e in hx.
  linarith.
Qed.

(** [-1/2] is regular. *)
Example gamma_regular_example : gamma_regular (- / 2).
Proof.
  intros k e. pose proof (INR_nonneg k).
  assert (h : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
  assert (e' : INR k = / 2) by (refine (_ @ ap (fun t => - t) e^ @ _); ring_paths).
  assert (e2 : / 2 + / 2 = 1) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
  destruct k as [| k].
  - cbn in e'. rewrite <- e' in h. exact (Rlt_irrefl 0 h).
  - cbn [INR] in e'. pose proof (INR_nonneg k).
    linarith.
Qed.

Lemma gamma_regular_neq (x : R) (h : gamma_regular x) (k : nat) : x + INR k <> 0.
Proof. intro e. apply (h k). refine (_ @ ap (fun t => t - INR k) e @ _); ring_paths. Qed.

Lemma gamma_regular_succ (x : R) (h : gamma_regular x) : gamma_regular (x + 1).
Proof.
  intros k e. apply (h (S k)). cbn [INR].
  refine (_ @ ap (fun t => t - 1) e @ _); ring_paths.
Qed.

Lemma rising_neq (x : R) (h : gamma_regular x) (n : nat) : rising x n <> 0.
Proof.
  induction n as [| k IH]; cbn [rising].
  - exact (Rlt_neq _ Rlt_0_1).
  - intro e. assert (p : rising x k * (x + INR k) / (x + INR k) = 0)
      by (rewrite e; ring_paths).
    assert (q : rising x k * (x + INR k) / (x + INR k) = rising x k)
      by (field_paths; exact (neq_not_Req _ _ (gamma_regular_neq x h k))).
    exact (IH (q^ @ p)).
Qed.

(** A function with the recurrence at every regular point:
    [f (x + n) = x (x + 1) ⋯ (x + n - 1) f x]. *)
Lemma recurrence_rising (f : R -> R)
  (frec : forall x, gamma_regular x -> f (x + 1) = x * f x)
  (x : R) (h : gamma_regular x) (n : nat)
  : f (x + INR n) = rising x n * f x.
Proof.
  induction n as [| k IH].
  - cbn [rising INR]. rewrite Rplus_0_r. ring_paths.
  - assert (e : x + INR (S k) = (x + INR k) + 1) by (cbn [INR]; ring_paths).
    assert (hk : gamma_regular (x + INR k)).
    { intros j ej. apply (h (k + j)%nat). rewrite INR_add.
      refine (_ @ ap (fun t => t - INR k) ej @ _); ring_paths. }
    rewrite e, (frec _ hk), IH. cbn [rising]. ring_paths.
Qed.

Section GammaNegative.

  Context `{ExcludedMiddle}.

  (** * 2. [Γ] by (2.4) *)

  (** [Γ (x + m) / (x (x + 1) ⋯ (x + m - 1))]. *)
  Definition gamma_shift (x : R) (m : nat) : R := gamma_ext (x + INR m) / rising x m.

  Lemma gamma_shift_succ (x : R) (h : gamma_regular x) (m : nat) (hm : 0 < x + INR m)
    : gamma_shift x (S m) = gamma_shift x m.
  Proof.
    unfold gamma_shift.
    assert (e : x + INR (S m) = (x + INR m) + 1) by (cbn [INR]; ring_paths).
    rewrite e, (gamma_ext_succ _ hm). cbn [rising].
    field_paths. split.
    - exact (neq_not_Req _ _ (rising_neq x h m)).
    - exact (Rlt_Req_neq' _ hm).
  Qed.

  Lemma gamma_shift_add (x : R) (h : gamma_regular x) (m d : nat) (hm : 0 < x + INR m)
    : gamma_shift x (d + m) = gamma_shift x m.
  Proof.
    induction d as [| d IH]; [reflexivity |].
    refine (gamma_shift_succ x h (d + m) _ @ IH).
    rewrite INR_add. pose proof (INR_nonneg d). linarith.
  Qed.

  Lemma gamma_shift_indep (x : R) (h : gamma_regular x) (m m' : nat)
    (hm : 0 < x + INR m) (hm' : 0 < x + INR m')
    : gamma_shift x m = gamma_shift x m'.
  Proof.
    refine ((gamma_shift_add x h m m' hm)^ @ _ @ gamma_shift_add x h m' m hm').
    exact (ap (gamma_shift x) (nat_add_comm m' m)).
  Qed.

  (** The shift [⌈-x⌉ + 1], with [x + ⌈-x⌉ + 1 > 0]. *)
  Definition gamma_index (x : R) : nat := S (ceil_nat (- x)).

  Lemma gamma_index_pos (x : R) : 0 < x + INR (gamma_index x).
  Proof.
    pose proof (ceil_nat_ge (- x)). unfold gamma_index. cbn [INR]. linarith.
  Qed.

  (** [Γ] on all of [R]: Artin's (2.4) at regular points; at
      [0, -1, -2, ...] its value means nothing. *)
  Definition gamma_all (x : R) : R := gamma_shift x (gamma_index x).

  (** Artin's (2.4), for any shift [m] with [x + m > 0]. *)
  Theorem gamma_all_eq (x : R) (h : gamma_regular x) (m : nat) (hm : 0 < x + INR m)
    : gamma_all x = gamma_ext (x + INR m) / rising x m.
  Proof. exact (gamma_shift_indep x h _ m (gamma_index_pos x) hm). Qed.

  Lemma gamma_all_pos (x : R) (hx : 0 < x) : gamma_all x = gamma x hx.
  Proof.
    refine (gamma_all_eq x (gamma_regular_pos x hx) 0 ltac:(cbn [INR]; linarith) @ _).
    cbn [rising INR]. rewrite Rplus_0_r, (gamma_ext_eq x hx).
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  Qed.

  (** [Γ (-1/2) = -2 Γ (1/2)]. *)
  Example gamma_all_example (h : 0 < / 2)
    : gamma_all (- / 2) = - (1 + 1) * gamma (/ 2) h.
  Proof.
    refine (gamma_all_eq _ gamma_regular_example 1 _ @ _).
    - cbn [INR]. linarith.
    - cbn [rising INR].
      assert (e : - / 2 + (1 + 0) = / 2) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
      rewrite e, (gamma_ext_eq _ h). field_paths.
      split; [exact (Rlt_Req_neq' _ Rlt_0_2) |].
      assert (hn : - 1 < 0) by linarith.
      exact (neq_not_Req _ _ (fun q => Rlt_irrefl 0 (transport (fun t => t < 0) q hn))).
  Qed.

  (** * 3. The recurrence, and Theorem 2.1 on the whole domain *)

  Theorem gamma_all_succ (x : R) (h : gamma_regular x)
    : gamma_all (x + 1) = x * gamma_all x.
  Proof.
    set (m := gamma_index x).
    pose proof (gamma_index_pos x : 0 < x + INR m) as hm.
    rewrite (gamma_all_eq (x + 1) (gamma_regular_succ x h) m ltac:(linarith)).
    rewrite (gamma_all_eq x h (S m) ltac:(cbn [INR]; linarith)).
    rewrite (rising_shift x m).
    assert (e : x + INR (S m) = x + 1 + INR m) by (cbn [INR]; ring_paths).
    rewrite e. field_paths. split.
    - exact (neq_not_Req _ _ (rising_neq (x + 1) (gamma_regular_succ x h) m)).
    - pose proof (gamma_regular_neq x h 0) as hx. cbn [INR] in hx. rewrite Rplus_0_r in hx.
      exact (neq_not_Req _ _ hx).
  Qed.

  (** Artin's Theorem 2.1: a function with the recurrence at every
      regular point, positive and log-convex on [(0, ∞)], with
      [f 1 = 1], is [Γ] at every regular point. *)
  Theorem gamma_all_unique (f : R -> R) (fpos : forall x, 0 < x -> 0 < f x)
    (fconv : forall x y lam : R, 0 < x -> 0 < y -> 0 ≤ lam -> lam ≤ 1 ->
       f (lam * x + (1 - lam) * y) ≤ Rpower (f x) lam * Rpower (f y) (1 - lam))
    (frec : forall x, gamma_regular x -> f (x + 1) = x * f x) (f1 : f 1 = 1)
    (x : R) (h : gamma_regular x)
    : f x = gamma_all x.
  Proof.
    set (m := gamma_index x).
    pose proof (gamma_index_pos x : 0 < x + INR m) as hm.
    rewrite (gamma_all_eq x h m hm).
    pose proof (recurrence_rising f frec x h m) as r.
    rewrite (bohr_mollerup f fpos fconv (fun y hy => frec y (gamma_regular_pos y hy)) f1 _ hm),
      <- (gamma_ext_eq _ hm) in r.
    rewrite r. field_paths. exact (neq_not_Req _ _ (rising_neq x h m)).
  Qed.

  (** * 4. Gauss's formula at every regular point *)

  (** Artin's [Γₙ x = (1 / x) ((x + n + 1) / n) Γₙ (x + 1)], p. 15. *)
  Lemma gauss_seq_pred (x : R) (h : gamma_regular x) (k : nat)
    : gauss_seq x (S k)
      = / x * (gauss_seq (x + 1) (S k) * ((x + INR (S k) + 1) / INR (S k))).
  Proof.
    pose proof (INR_S_pos k) as hN.
    unfold gauss_seq.
    rewrite (rising_shift x (S k)).
    change (rising (x + 1) (S (S k))) with (rising (x + 1) (S k) * (x + 1 + INR (S k))).
    rewrite (Rpower_plus x 1), (Rpower_1 _ hN).
    pose proof (rising_neq (x + 1) (gamma_regular_succ x h) (S k)) as hr.
    pose proof (gamma_regular_neq (x + 1) (gamma_regular_succ x h) (S k)) as hD.
    pose proof (gamma_regular_neq x h 0) as hx. cbn [INR] in hx. rewrite Rplus_0_r in hx.
    field_paths.
    repeat split; first [ exact (neq_not_Req _ _ hD) | exact (neq_not_Req _ _ hr)
                        | exact (Rlt_Req_neq' _ hN) | exact (neq_not_Req _ _ hx) ].
  Qed.

  Lemma cv_ratio_inv (x : R)
    : Un_cv (fun k => (x + INR (S k) + 1) / INR (S k)) 1.
  Proof.
    refine (Un_cv_ext (fun k => 1 + (x + 1) * / INR (S k)) _ _ _ _).
    - intro k. pose proof (INR_S_pos k) as hN. field_paths. exact (Rlt_Req_neq' _ hN).
    - assert (e : (1 : R) = 1 + (x + 1) * 0) by ring_paths.
      refine (transport (Un_cv _) e^ _).
      exact (CV_plus (fun _ => 1) _ 1 _ (Un_cv_const 1) (CV_scal _ _ _ Un_cv_inv_INR)).
  Qed.

  Lemma gauss_formula_shift `{Funext} (m : nat)
    : forall x : R, gamma_regular x -> 0 < x + INR m -> Un_cv (gauss_seq x) (gamma_all x).
  Proof.
    induction m as [| m IH]; intros x h hm.
    - cbn [INR] in hm. assert (hx : 0 < x) by linarith.
      rewrite (gamma_all_pos x hx). exact (gauss_formula x hx).
    - pose proof (IH (x + 1) (gamma_regular_succ x h) ltac:(cbn [INR] in hm; linarith)) as c.
      rewrite (gamma_all_succ x h) in c.
      apply Un_cv_unshift_S.
      refine (Un_cv_ext _ _ _ (fun k => (gauss_seq_pred x h k)^) _).
      pose proof (gamma_regular_neq x h 0) as hx. cbn [INR] in hx. rewrite Rplus_0_r in hx.
      assert (e : gamma_all x = / x * (x * gamma_all x * 1))
        by (field_paths; exact (neq_not_Req _ _ hx)).
      refine (transport (Un_cv _) e^ _).
      exact (CV_scal _ _ _ (CV_mult _ _ _ _ (Un_cv_shift_S _ _ c) (cv_ratio_inv x))).
  Qed.

  (** Artin's (2.7) at every regular point. *)
  Theorem gauss_formula_all `{Funext} (x : R) (h : gamma_regular x)
    : Un_cv (gauss_seq x) (gamma_all x).
  Proof. exact (gauss_formula_shift (gamma_index x) x h (gamma_index_pos x)). Qed.

End GammaNegative.
