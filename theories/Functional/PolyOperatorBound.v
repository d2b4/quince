(** The sup bound for polynomial functions of an operator. For a linear
    self-adjoint [T] with [T] and [I − T] positive and a derivation [hf]
    of a polynomial function [f]:
    if [f ≥ 0] on [[0, 1]] then [f(T)] is positive ([poly_op_positive]);
    if [|f| ≤ c] on [[0, 1]] then [‖f(T) v‖ ≤ c ‖v‖] ([poly_op_bound]);
    two derivations of functions that agree on [[0, 1]] give one
    operator ([poly_op_agree]); and the Bernstein approximants obey
    [|B_n f| ≤ c] on [[0, 1]] ([bernstein_abs_le]) and
    [‖B_n f (T) v‖ ≤ c ‖v‖] ([bernstein_op_bound]) whenever [|f| ≤ c] on
    [[0, 1]].

    The proof compares [⟨f(T) v, v⟩] with the Bernstein sum
    [Σ_k f(k/n) ⟨binp_op n k v, v⟩], which lies between the bounds of
    [f] on [[0, 1]] because each [binp_op n k] is positive and they sum
    to [I]. Along the derivation, [f(y) − f(T) = (y − T) R_y]
    ([quot_op], [quot_op_spec]). Young's inequality for the positive
    [binp_op n k] splits the difference into [t² Σ_k ⟨binp_op R v, R v⟩],
    bounded by a constant times [‖v‖²] ([quot_bound]), and
    [Σ_k ⟨binp_op (k/n − T) v, (k/n − T) v⟩ ≤ ‖v‖² / n], the variance
    ([op_variance_le]). Letting [n] grow and then [t] shrink gives the
    bounds ([form_error], [limit_le]).

    Written here, after the route of the hint for section 27's bounded
    self-adjoint operators; the comparison with the Bernstein sum is the
    operator form of Bernstein's proof of Weierstrass' theorem.

    Contents:
    1. Quadratic forms of a positive map
    2. Crude bounds
    3. Difference quotients
    4. The estimate
    5. Positivity and the sup bound
    6. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import PolyFun.
From Quince.Analysis Require Import Sequences.
From Quince.Probability Require Import BinomialMoments.
From Quince.Probability Require Import Bernstein.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PolyOperator.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import BinomialOperator.

Local Open Scope hierarchy_scope.

(** [k / n] lies in [[0, 1]] for [k ≤ n]. *)
Lemma frac_unit `{lem : ExcludedMiddle} `{ua : Univalence} (k n : nat) (hk : (k <= n)%nat)
  : prod (0 ≤ INR k / INR n) (INR k / INR n ≤ 1).
Proof.
  destruct n as [| m].
  - destruct k as [| k]; [| destruct (not_lt_zero_r _ hk)].
    change (prod (0 ≤ 0 * / 0) (0 * / 0 ≤ 1)).
    assert (e : 0 * / 0 = (0 : R)) by cring_paths. rewrite e.
    exact (Rle_refl 0, Rlt_le_incl _ _ Rlt_0_1).
  - pose proof (INR_S_pos m) as n0. split.
    + exact (Rmult_le_pos _ _ (INR_nonneg k) (Rlt_le_incl _ _ (Rinv_pos _ n0))).
    + pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ n0)) (INR_le _ _ hk)) as q.
      assert (e : INR (S m) * / INR (S m) = 1) by (cfield_paths; exact (Rlt_neq _ n0)).
      rewrite e in q. exact q.
Qed.

(** [|B_n f| ≤ c] on [[0, 1]] when [|f| ≤ c] there. *)
Lemma bernstein_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (c : R)
    (hc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (n : nat)
  : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (bernstein f n x) ≤ c.
Proof.
  intros x x0 x1. unfold bernstein.
  assert (ec : forall d, bin_expect x n (fun _ => d) = d).
  { intro d. assert (e : forall k : nat, d = d * 1) by (intro; cring_paths).
    rewrite (bin_expect_ext x n (fun _ => d) (fun _ => d * 1) e), (bin_expect_scal x n d (fun _ => 1)),
      (bin_total x n).
    cring_paths. }
  apply Rabs_le.
  - rewrite <- (ec (- c)). apply (bin_expect_le x x0 x1). intros k hk.
    destruct (frac_unit k n hk) as [y0 y1].
    pose proof (hc _ y0 y1). pose proof (Rabs_opp_le (f (INR k / INR n))). linarith.
  - rewrite <- (ec c). apply (bin_expect_le x x0 x1). intros k hk.
    destruct (frac_unit k n hk) as [y0 y1].
    pose proof (hc _ y0 y1). pose proof (Rle_abs (f (INR k / INR n))). linarith.
Qed.

(** A number below [K / (n + 1)] for every [n] is at most [0]. *)
Lemma le_of_inv_bound `{lem : ExcludedMiddle} `{ua : Univalence} (x K : R)
    (h : forall n, x ≤ K / INR (S n))
  : x ≤ 0.
Proof.
  apply Rle_0_epsilon. intros eps e0.
  pose proof (Rabs_pos K) as a0. pose proof (Rle_abs K) as a1.
  assert (K0 : 0 < Rabs K + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_lt_0_compat _ _ e0 (Rinv_pos _ K0)) as q0.
  refine (Trunc_rec _ (archimedes_inv (eps / (Rabs K + 1)) q0)). intros [N hN].
  pose proof (Rinv_pos _ (INR_S_pos N)) as n0.
  assert (kk : K ≤ Rabs K + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ n0) kk) as r.
  pose proof (Rmult_lt_compat_l _ _ _ K0 hN) as s.
  assert (e : (Rabs K + 1) * (eps / (Rabs K + 1)) = eps)
    by (cfield_paths; exact (Rlt_neq _ K0)).
  rewrite e in s. pose proof (h N). linarith.
Qed.

Section PolyOperatorBound.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Local Notation P := (binp_op T).
  Local Notation D := (dev_op T).
  Local Notation nrm := (inner_norm ip).

  (** * 1. Quadratic forms of a positive map *)

  Lemma form_sum_le (B : V -> V) `{!IsModuleHom (R := R) B} (pB : IsPositiveOp ip B) (a b : V)
    : ip (B (a + b)) (a + b) ≤ 2 * ip (B a) a + 2 * ip (B b) b.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose proof (pB (a - b)) as q.
    rewrite (modulehom_minus (R := R) B) in q. rewrite (modulehom_plus (R := R) B).
    rewrite !(inner_plus_l ip), !(inner_plus_r ip) in q |- *.
    rewrite !(inner_neg_l ip), !(inner_neg_r ip) in q.
    linarith.
  Qed.

  (** Young's inequality for the form of a positive self-adjoint [B]. *)
  Lemma form_young (B : V -> V) `{!IsModuleHom (R := R) B} (sB : IsSelfAdjoint ip B)
      (pB : IsPositiveOp ip B) (a b : V) (t : R)
    : 2 * t * ip (B a) b ≤ t * t * ip (B a) a + ip (B b) b.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose proof (pB (scalar t a - b)) as q.
    rewrite (modulehom_minus (R := R) B), (modulehom_scalar (R := R) B) in q.
    repeat rewrite ?(inner_plus_l ip), ?(inner_plus_r ip), ?(inner_neg_l ip), ?(inner_neg_r ip),
      ?(inner_scalar_l ip), ?(inner_scalar_r ip) in q.
    assert (e : ip (B b) a = ip (B a) b) by (rewrite (sB b a); exact (inner_sym ip b (B a))).
    rewrite e in q.
    assert (e2 : t * (t * ip (B a) a) - t * ip (B a) b + (- (t * ip (B a) b) - - ip (B b) b)
                 = (t * t * ip (B a) a + ip (B b) b) - 2 * t * ip (B a) b) by cring_paths.
    rewrite e2 in q. linarith.
  Qed.

  (** * 2. Crude bounds *)

  Lemma contraction (v : V) : ip (T v) (T v) ≤ ip v v.
  Proof.
    pose proof (square_le_form ip T sT h0 h1 v) as q.
    rewrite (inner_norm_square ip) in q.
    pose proof (h1 v) as r. cbn beta in r. rewrite (inner_plus_l ip), (inner_neg_l ip) in r.
    linarith.
  Qed.

  Lemma poly_op_crude {f : R -> R} (hf : IsPolyFun f)
    : {L : R & prod (0 ≤ L) (forall v, ip (poly_op hf T v) (poly_op hf T v) ≤ L * ip v v)}.
  Proof.
    pose proof (inner_module (ip := ip)).
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg].
    - exists (c * c). split; [exact (Rle_0_sqr c) |]. intro v. cbn [poly_op].
      rewrite (inner_scalar_l ip), (inner_scalar_r ip).
      assert (e : c * (c * ip v v) = c * c * ip v v) by cring_paths. rewrite e. exact (Rle_refl _).
    - exists 1. split; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. intro v. cbn [poly_op].
      pose proof (contraction v). linarith.
    - destruct IHf as [Lf [Lf0 bf]], IHg as [Lg [Lg0 bg]].
      exists (2 * Lf + 2 * Lg). split; [linarith |]. intro v. cbn [poly_op].
      pose proof (form_sum_le idmap (fun w => inner_self_nonneg ip w) (poly_op hf T v)
                    (poly_op hg T v)) as q.
      cbn beta in q. pose proof (bf v). pose proof (bg v). linarith.
    - destruct IHf as [Lf [Lf0 bf]], IHg as [Lg [Lg0 bg]].
      exists (Lf * Lg). split; [exact (Rmult_le_pos _ _ Lf0 Lg0) |]. intro v. cbn [poly_op].
      refine (Rle_trans _ _ _ (bf (poly_op hg T v)) _).
      assert (e : Lf * Lg * ip v v = Lf * (Lg * ip v v)) by cring_paths. rewrite e.
      exact (Rmult_le_compat_l _ _ _ Lf0 (bg v)).
  Qed.

  Lemma polyfun_sq_bound {f : R -> R} (hf : IsPolyFun f)
    : {c : R & prod (0 ≤ c) (forall y, 0 ≤ y -> y ≤ 1 -> f y * f y ≤ c)}.
  Proof.
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg].
    - exists (c * c). split; [exact (Rle_0_sqr c) |]. intros y _ _. exact (Rle_refl _).
    - exists 1. split; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. intros y y0 y1.
      pose proof (Rmult_le_compat_l _ _ _ y0 y1) as q. linarith.
    - destruct IHf as [cf [cf0 bf]], IHg as [cg [cg0 bg]].
      exists (2 * cf + 2 * cg). split; [linarith |]. intros y y0 y1.
      pose proof (Rle_0_sqr (f y - g y)). pose proof (bf y y0 y1). pose proof (bg y y0 y1).
      linarith.
    - destruct IHf as [cf [cf0 bf]], IHg as [cg [cg0 bg]].
      exists (cf * cg). split; [exact (Rmult_le_pos _ _ cf0 cg0) |]. intros y y0 y1.
      assert (e : f y * g y * (f y * g y) = f y * f y * (g y * g y)) by cring_paths. rewrite e.
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rle_0_sqr _) (bf y y0 y1)) _).
      exact (Rmult_le_compat_l _ _ _ cf0 (bg y y0 y1)).
  Qed.

  (** * 3. Difference quotients *)

  (** [R_y] with [f(y) − f(T) = (y − T) R_y], along the derivation. *)
  Fixpoint quot_op {f : R -> R} (hf : IsPolyFun f) (y : R) : V -> V
    := match hf with
       | polyfun_const _ => fun _ => 0
       | polyfun_id => idmap
       | polyfun_plus _ _ hf hg => fun v => quot_op hf y v + quot_op hg y v
       | polyfun_mult f _ hf hg =>
           fun v => scalar (f y) (quot_op hg y v) + quot_op hf y (poly_op hg T v)
       end.

  Lemma quot_op_spec {f : R -> R} (hf : IsPolyFun f) (y : R) (v w : V)
    : f y * ip v w - ip (poly_op hf T v) w = ip (quot_op hf y v) (D y w).
  Proof.
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg] in v, w |- *;
      cbn [poly_op quot_op]; cbn beta.
    - rewrite (inner_scalar_l ip), (inner_zero_l ip). cring_paths.
    - unfold dev_op. rewrite (inner_plus_r ip), (inner_neg_r ip), (inner_scalar_r ip), (sT v w).
      cring_paths.
    - rewrite !(inner_plus_l ip), <- IHf, <- IHg. cring_paths.
    - rewrite (inner_plus_l ip), (inner_scalar_l ip), <- IHg, <- IHf. cring_paths.
  Qed.

  (** * 4. The estimate *)

  Local Notation node m k := (INR k / INR (S m)).

  Lemma binp_op_scalar_form (m k : nat) (c : R) (x : V)
    : ip (P (S m) k (scalar c x)) (scalar c x) = c * c * ip (P (S m) k x) x.
  Proof.
    pose proof (ismodulehom_binp_op ip T (S m) k).
    rewrite (modulehom_scalar (R := R) (P (S m) k)), (inner_scalar_l ip), (inner_scalar_r ip).
    cring_paths.
  Qed.

  (** [Σ_k ⟨binp_op R_{k/n} v, R_{k/n} v⟩ ≤ M ‖v‖²], uniformly in [n]. *)
  Lemma quot_bound {f : R -> R} (hf : IsPolyFun f)
    : {M : R & prod (0 ≤ M) (forall m v,
        sum_f_R0 (fun k => ip (P (S m) k (quot_op hf (node m k) v)) (quot_op hf (node m k) v)) (S m)
        ≤ M * ip v v)}.
  Proof.
    pose proof (binp_op_positive ip T sT h0 h1) as pP.
    pose proof (ismodulehom_binp_op ip T) as lP.
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg].
    - exists 0. split; [exact (Rle_refl 0) |]. intros m v. cbn [quot_op].
      transitivity (0 * sum_f_R0 (fun _ => 1) (S m)).
      + rewrite <- sum_f_R0_scal. apply sum_Rle. intros k _.
        rewrite (inner_zero_r ip). assert (e : 0 * 1 = (0 : R)) by cring_paths. rewrite e.
        exact (Rle_refl 0).
      + assert (e : 0 * sum_f_R0 (fun _ => 1) (S m) = 0 * ip v v) by cring_paths. rewrite e.
        exact (Rle_refl _).
    - exists 1. split; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. intros m v. cbn [quot_op].
      rewrite <- (op_total ip T sT (S m) v v). unfold op_expect.
      assert (e : sum_f_R0 (fun k => ip (P (S m) k v) v) (S m)
                  = sum_f_R0 (fun k => 1 * ip (P (S m) k v) v) (S m)).
      { apply sum_eq. intros k _. cring_paths. }
      rewrite e. assert (e' : forall x : R, x = 1 * x) by (intro; cring_paths).
      rewrite <- (e' (sum_f_R0 _ _)). exact (Rle_refl _).
    - destruct IHf as [Mf [Mf0 bf]], IHg as [Mg [Mg0 bg]].
      exists (2 * Mf + 2 * Mg). split; [linarith |]. intros m v. cbn [quot_op].
      refine (Rle_trans _ _ _ (sum_Rle _
        (fun k => 2 * ip (P (S m) k (quot_op hf (node m k) v)) (quot_op hf (node m k) v)
                  + 2 * ip (P (S m) k (quot_op hg (node m k) v)) (quot_op hg (node m k) v)) _
        (fun k _ => form_sum_le (P (S m) k) (pP (S m) k) _ _)) _).
      rewrite plus_sum, !sum_f_R0_scal. pose proof (bf m v). pose proof (bg m v). linarith.
    - destruct IHf as [Mf [Mf0 bf]], IHg as [Mg [Mg0 bg]].
      destruct (polyfun_sq_bound hf) as [c [c0 hc]], (poly_op_crude hg) as [L [L0 hL]].
      exists (2 * c * Mg + 2 * Mf * L). split.
      { pose proof (Rmult_le_pos _ _ c0 Mg0). pose proof (Rmult_le_pos _ _ Mf0 L0). linarith. }
      intros m v. cbn [quot_op].
      refine (Rle_trans _ _ _ (sum_Rle _
        (fun k => 2 * c * ip (P (S m) k (quot_op hg (node m k) v)) (quot_op hg (node m k) v)
                  + 2 * ip (P (S m) k (quot_op hf (node m k) (poly_op hg T v)))
                         (quot_op hf (node m k) (poly_op hg T v))) _ _) _).
      + intros k hk. refine (Rle_trans _ _ _ (form_sum_le (P (S m) k) (pP (S m) k) _ _) _).
        rewrite binp_op_scalar_form.
        destruct (frac_unit k (S m) hk) as [y0 y1].
        pose proof (Rmult_le_compat_r _ _ _ (pP (S m) k (quot_op hg (node m k) v))
                      (hc _ y0 y1)) as q.
        linarith.
      + rewrite plus_sum, !sum_f_R0_scal. pose proof (bf m (poly_op hg T v)) as p1.
        pose proof (bg m v) as p2. pose proof (Rmult_le_compat_l _ _ _ Mf0 (hL v)) as p3.
        pose proof (Rmult_le_compat_l _ _ _ c0 p2) as p4.
        assert (e1 : c * (Mg * ip v v) = c * Mg * ip v v) by cring_paths.
        assert (e2 : Mf * (L * ip v v) = Mf * L * ip v v) by cring_paths.
        assert (e3 : (2 * c * Mg + 2 * Mf * L) * ip v v
                     = 2 * (c * Mg * ip v v) + 2 * (Mf * L * ip v v)) by cring_paths.
        assert (e4 : 2 * c * sum_f_R0 (fun k => ip (P (S m) k (quot_op hg (node m k) v))
                                                   (quot_op hg (node m k) v)) (S m)
                     = 2 * (c * sum_f_R0 (fun k => ip (P (S m) k (quot_op hg (node m k) v))
                                                       (quot_op hg (node m k) v)) (S m)))
          by cring_paths.
        rewrite e1 in p4. rewrite e2 in p3. rewrite e3, e4. linarith.
  Qed.

  (** The Bernstein sum against [⟨f(T) v, v⟩]: for every [t],
      [2 t (Σ_k f(k/n) ⟨binp_op n k v, v⟩ − ⟨f(T) v, v⟩) ≤ t² M ‖v‖² + ‖v‖² / n]. *)
  Theorem form_error {f : R -> R} (hf : IsPolyFun f)
    : {M : R & prod (0 ≤ M) (forall m v t,
        2 * t * (op_expect ip T (S m) (fun k => f (node m k)) v v - ip (poly_op hf T v) v)
        ≤ t * t * M * ip v v + ip v v / INR (S m))}.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose proof (binp_op_positive ip T sT h0 h1) as pP.
    pose proof (binp_op_selfadjoint ip T sT) as sP.
    pose proof (ismodulehom_binp_op ip T) as lP.
    destruct (quot_bound hf) as [M [M0 hM]]. exists M. split; [exact M0 |]. intros m v t.
    assert (e : op_expect ip T (S m) (fun k => f (node m k)) v v - ip (poly_op hf T v) v
                = sum_f_R0 (fun k => ip (P (S m) k (quot_op hf (node m k) v)) (D (node m k) v))
                    (S m)).
    { rewrite <- (op_total ip T sT (S m) (poly_op hf T v) v). unfold op_expect.
      rewrite <- minus_sum. apply sum_eq. intros k _.
      rewrite (sP (S m) k (quot_op hf (node m k) v) (D (node m k) v)).
      unfold dev_op. rewrite (modulehom_minus (R := R) (P (S m) k)),
        (modulehom_scalar (R := R) (P (S m) k)), (binp_op_commute ip T (S m) k v).
      change (scalar (node m k) (P (S m) k v) - T (P (S m) k v)) with (D (node m k) (P (S m) k v)).
      rewrite <- quot_op_spec, (sP (S m) k v v), (sP (S m) k (poly_op hf T v) v).
      cring_paths. }
    rewrite e, <- sum_f_R0_scal.
    refine (Rle_trans _ _ _ (sum_Rle _
      (fun k => t * t * ip (P (S m) k (quot_op hf (node m k) v)) (quot_op hf (node m k) v)
                + ip (P (S m) k (D (node m k) v)) (D (node m k) v)) _
      (fun k _ => form_young (P (S m) k) (sP (S m) k) (pP (S m) k) _ _ t)) _).
    rewrite plus_sum, sum_f_R0_scal.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr t) (hM m v)) as p1.
    pose proof (op_variance_le ip T sT h1 m v) as p2.
    assert (e1 : t * t * (M * ip v v) = t * t * M * ip v v) by cring_paths.
    rewrite e1 in p1. linarith.
  Qed.

  (** * 5. Positivity and the sup bound *)

  Lemma op_expect_le (n : nat) (g h : nat -> R) (e : forall k, (k <= n)%nat -> g k ≤ h k) (v : V)
    : op_expect ip T n g v v ≤ op_expect ip T n h v v.
  Proof.
    apply sum_Rle. intros k hk.
    exact (Rmult_le_compat_r _ _ _ (binp_op_positive ip T sT h0 h1 n k v) (e k hk)).
  Qed.

  Lemma op_expect_const (n : nat) (c : R) (v : V)
    : op_expect ip T n (fun _ => c) v v = c * ip v v.
  Proof.
    assert (e : forall k : nat, c = c * 1) by (intro; cring_paths).
    rewrite (op_expect_ext ip T n (fun _ => c) (fun _ => c * 1) e), op_expect_scal,
      (op_total ip T sT).
    reflexivity.
  Qed.

  (** If [⟨f(T) v, v⟩] is approached by numbers [b m] at the rate of
      [form_error], every lower bound of the [b m] bounds it. *)
  Lemma limit_le (a K M : R) (K0 : 0 ≤ K) (b : nat -> R)
      (hb : forall m t, 2 * t * (b m - a) ≤ t * t * M * K + K / INR (S m))
      (lo : R) (hlo : forall m, lo ≤ b m)
    : lo ≤ a.
  Proof.
    assert (st1 : forall t, 0 < t -> 2 * t * (lo - a) - t * t * M * K ≤ 0).
    { intros t t0. apply (le_of_inv_bound _ K). intro m. pose proof (hb m t) as q.
      assert (z : 0 ≤ 2 * t) by linarith.
      assert (lab : lo - a ≤ b m - a) by (pose proof (hlo m); linarith).
      pose proof (Rmult_le_compat_l _ _ _ z lab) as r. linarith. }
    assert (st2 : 2 * (lo - a) ≤ 0).
    { apply (le_of_inv_bound _ (M * K)). intro n.
      pose proof (Rinv_pos _ (INR_S_pos n)) as t0.
      pose proof (st1 _ t0) as q.
      apply (Rmult_le_reg_l (/ INR (S n))); [exact t0 |].
      assert (e1 : / INR (S n) * (2 * (lo - a)) = 2 * / INR (S n) * (lo - a)) by cring_paths.
      assert (e2 : / INR (S n) * (M * K / INR (S n)) = / INR (S n) * / INR (S n) * M * K)
        by cring_paths.
      rewrite e1, e2. linarith. }
    linarith.
  Qed.

  Lemma limit_ge (a K M : R) (K0 : 0 ≤ K) (b : nat -> R)
      (hb : forall m t, 2 * t * (b m - a) ≤ t * t * M * K + K / INR (S m))
      (hi : R) (hhi : forall m, b m ≤ hi)
    : a ≤ hi.
  Proof.
    assert (hb' : forall m t, 2 * t * (- b m - - a) ≤ t * t * M * K + K / INR (S m)).
    { intros m t. pose proof (hb m (- t)) as q.
      assert (e1 : 2 * - t * (b m - a) = 2 * t * (- b m - - a)) by cring_paths.
      assert (e2 : - t * - t * M * K = t * t * M * K) by cring_paths.
      rewrite e1, e2 in q. exact q. }
    assert (hlo : forall m, - hi ≤ - b m) by (intro m; pose proof (hhi m); linarith).
    pose proof (limit_le (- a) K M K0 (fun m => - b m) hb' (- hi) hlo). linarith.
  Qed.

  (** [|⟨f(T) v, v⟩| ≤ c ‖v‖²] when [|f| ≤ c] on [[0, 1]]. *)
  Theorem poly_op_form_bound {f : R -> R} (hf : IsPolyFun f) (c : R)
      (hc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V)
    : Rabs (ip (poly_op hf T v) v) ≤ c * ip v v.
  Proof.
    destruct (form_error hf) as [M [M0 hM]].
    pose proof (fun m t => hM m v t) as hb.
    pose proof (inner_self_nonneg ip v) as K0.
    apply Rabs_le.
    - refine (limit_le _ _ M K0 _ hb _ _). intro m.
      assert (e : - (c * ip v v) = - c * ip v v) by cring_paths.
      rewrite e, <- (op_expect_const (S m) (- c)). apply op_expect_le. intros k hk.
      destruct (frac_unit k (S m) hk) as [y0 y1].
      pose proof (hc _ y0 y1). pose proof (Rabs_opp_le (f (node m k))). linarith.
    - refine (limit_ge _ _ M K0 _ hb _ _). intro m.
      rewrite <- (op_expect_const (S m)). apply op_expect_le. intros k hk.
      destruct (frac_unit k (S m) hk) as [y0 y1].
      pose proof (hc _ y0 y1). pose proof (Rle_abs (f (node m k))). linarith.
  Qed.

  (** [f(T)] is positive when [f ≥ 0] on [[0, 1]]. *)
  Theorem poly_op_positive {f : R -> R} (hf : IsPolyFun f)
      (hpos : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ f x)
    : IsPositiveOp ip (poly_op hf T).
  Proof.
    intro v. destruct (form_error hf) as [M [M0 hM]].
    refine (limit_le _ _ M (inner_self_nonneg ip v) _ (fun m t => hM m v t) _ _). intro m.
    assert (e : (0 : R) = 0 * ip v v) by cring_paths. rewrite e, <- (op_expect_const (S m)).
    apply op_expect_le. intros k hk. destruct (frac_unit k (S m) hk) as [y0 y1].
    exact (hpos _ y0 y1).
  Qed.

  (** [‖f(T) v‖ ≤ c ‖v‖] when [|f| ≤ c] on [[0, 1]]. *)
  Theorem poly_op_bound {f : R -> R} (hf : IsPolyFun f) (c : R)
      (hc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V)
    : nrm (poly_op hf T v) ≤ c * nrm v.
  Proof.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hc 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1))) as c0.
    pose proof (ismodulehom_poly_op ip T hf).
    pose proof (selfadjoint_square_le ip (poly_op hf T) (poly_op_selfadjoint ip T sT hf) c c0
                  (poly_op_form_bound hf c hc) v) as hX.
    apply le_of_square_le; [exact (Rmult_le_pos _ _ c0 (inner_norm_nonneg ip v)) |].
    rewrite (inner_norm_square ip (poly_op hf T v)).
    refine (Rle_rewrite_r _ hX). rewrite <- (inner_norm_square ip v). cring_paths.
  Qed.

  (** Two derivations of functions that agree on [[0, 1]] give one map. *)
  Corollary poly_op_agree {f g : R -> R} (hf : IsPolyFun f) (hg : IsPolyFun g)
      (e : forall x, 0 ≤ x -> x ≤ 1 -> f x = g x) (v : V)
    : poly_op hf T v = poly_op hg T v.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose (hd := polyfun_plus _ _ hf (polyfun_mult _ _ (polyfun_const (- (1 : R))) hg)).
    assert (hd0 : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x + - (1 : R) * g x) ≤ 0).
    { intros x x0 x1. rewrite (e x x0 x1).
      assert (z : g x + - (1 : R) * g x = 0) by cring_paths. rewrite z, Rabs_R0.
      exact (Rle_refl 0). }
    pose proof (ismodulehom_poly_op ip T hd).
    pose proof (selfadjoint_square_le ip (poly_op hd T) (poly_op_selfadjoint ip T sT hd) 0
                  (Rle_refl 0) (poly_op_form_bound hd 0 hd0) v) as hX.
    cbn [poly_op hd] in hX.
    assert (q : ip (poly_op hf T v - poly_op hg T v) (poly_op hf T v - poly_op hg T v) = 0).
    { apply Rle_antisym; [| exact (inner_self_nonneg ip _)].
      assert (z : 0 * 0 * ip v v = (0 : R)) by cring_paths. rewrite z in hX.
      refine (Rle_trans _ _ _ _ hX).
      rewrite !(inner_plus_l ip), !(inner_plus_r ip), !(inner_neg_l ip), !(inner_neg_r ip),
          !(inner_scalar_l ip), !(inner_scalar_r ip).
      refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths. }
    exact (group_eq_of_op_inv (op := plus) _ _ (inner_self_zero ip _ q)).
  Qed.

  (** The Bernstein approximants: [‖B_n f (T) v‖ ≤ c ‖v‖] when [|f| ≤ c]
      on [[0, 1]]. *)
  Corollary bernstein_op_bound (f : R -> R) (c : R)
      (hc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (n : nat) (v : V)
    : nrm (poly_op (bernstein_polyfun f n) T v) ≤ c * nrm v.
  Proof. exact (poly_op_bound _ c (bernstein_abs_le f c hc n) v). Qed.

  (** * 6. Examples *)

  (** For [x²], [y² − T² = (y − T) (y + T)]: the quotient is [y + T]. *)
  Example quot_op_square (y : R) (v : V)
    : quot_op (polyfun_mult _ _ polyfun_id polyfun_id) y v = scalar y v + T v
    := idpath.

End PolyOperatorBound.
