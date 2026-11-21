(** The Cauchy–Kowalevski theorem for a quasilinear system (docs/hints/28-pde.md, The
    Cauchy–Kowalevski theorem by majorants, sub-node (h1a)): the system
    [∂_n u_j = Σ_{i,l} b_i^{jl} (y) ∂_i u_l + c^j (y)], [u_j (x', 0) = 0], where [y] is the
    point [(x, u (x), ∂' u (x))] and the [b_i^{jl}] and [c^j] are given by coefficient
    families with [|(·)_β| r^|β| ≤ M]. Its right sides are the families
    [f_j = Σ_{i,l} b_i^{jl} · p_{il} + c^j] ([ck_ql_f]), products with coordinate families,
    which are bounded at [r / (2 (N + 1))] ([ck_ql_f_bound]) and sum to
    [Σ_{i,l} b_i^{jl} (y) y_{p_il} + c^j (y)] on the diamond of radius [r / (2 (N + 1))]
    ([ck_ql_f_sum]). [cauchy_kowalevski_quasilinear] is then
    [CauchyKowalevskiGeneral.cauchy_kowalevski_small] for these [f_j], with the arguments
    kept in that diamond.

    Written here, following C. Warnick, Handout: The Cauchy–Kovalevskaya Theorem (Part III
    Analysis of PDE, Cambridge, Michaelmas 2019), Theorem 1, p. 2, for the problem (1)–(2),
    written in components as (3), p. 1. Differences: [b_i^{jl}] and [c^j] are coefficient
    families in all the arguments [(x, u, ∂' u)], with [|(·)_β| r^|β| ≤ M], in place of
    functions analytic in [(u, x')]: Warnick's case is the one whose families involve only
    the [u] and [x'] slots, and nothing in the proof needs that restriction; the solution is
    the sum of the formal solution on a diamond [Σ |x_i| < ε] with [ε] shown to exist; and
    uniqueness is not restated here ([CauchyKowalevskiUnique.cauchy_kowalevski_unique]
    holds for these [f_j]).

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiCauchyProduct.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiMultBound.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiGeneral.
Local Open Scope hierarchy_scope.

(** * 1. The right sides *)

(** [f_j = Σ_{i,l} b_i^{jl} · p_{il} + c^j], with [p_{il}] the coordinate family of the slot
    [σ^-1 (ck_p i l)]. *)
Definition ck_ql_f `{ua : Univalence} {n' m N : nat} (σ : Fin N <~> ck_slot n' m)
  (b : Fin m -> Fin n' -> Fin m -> (Fin N -> nat) -> R) (c : Fin m -> (Fin N -> nat) -> R)
  (j : Fin m) : (Fin N -> nat) -> R
  := fun β => sum_fin n' (fun i => sum_fin m (fun l =>
                mconv N (b j i l) (mvar (σ^-1 (ck_p i l))) β)) + c j β.

(** One spatial variable and one unknown: [f = b · p + c]. *)
Example ck_ql_f_one `{ua : Univalence} {N : nat} (σ : Fin N <~> ck_slot 1 1)
  (b : Fin 1 -> Fin 1 -> Fin 1 -> (Fin N -> nat) -> R) (c : Fin 1 -> (Fin N -> nat) -> R)
  (β : Fin N -> nat)
  : ck_ql_f σ b c (inr tt) β
    = 0 + (0 + mconv N (b (inr tt) (inr tt) (inr tt)) (mvar (σ^-1 (ck_p (n' := 1) (m := 1) (inr tt) (inr tt)))) β)
      + c (inr tt) β
  := idpath.

Section Quasilinear.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (b : Fin m -> Fin n' -> Fin m -> (Fin N -> nat) -> R) (c : Fin m -> (Fin N -> nat) -> R)
    (hb : forall j i l β, Rabs (b j i l β) * pow r (mdeg β) ≤ M)
    (hc : forall j β, Rabs (c j β) * pow r (mdeg β) ≤ M).

  Local Notation s := (r / (2 * (INR N + 1))).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation M' := (sum_fin n' (fun _ => sum_fin m (fun _ => (2 * M) * (2 * r))) + M).

  Lemma ck_ql_s_pos : 0 < s.
  Proof.
    pose proof (INR_nonneg N). refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)). linarith.
  Qed.

  Lemma ck_ql_s_le : s ≤ r.
  Proof.
    pose proof (INR_nonneg N). pose proof ck_ql_s_pos.
    assert (e : 2 * (INR N + 1) * s = r).
    { cfield_paths. split; intros p; linarith. }
    assert (e2 : 2 * (INR N + 1) * s = s + (2 * INR N * s + s)) by cring_paths.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) X)
                  (Rlt_le_incl _ _ ck_ql_s_pos)).
    linarith.
  Qed.

  (** The right sides are bounded at [s = r / (2 (N + 1))]. *)
  Lemma ck_ql_f_bound (j : Fin m) (β : Fin N -> nat)
    : Rabs (ck_ql_f σ b c j β) * pow s (mdeg β) ≤ M'.
  Proof.
    pose proof ck_ql_s_pos as hs. pose proof (pow_le s (mdeg β) (Rlt_le_incl _ _ hs)) as hp.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hp (Rabs_triang _ _)) _).
    assert (e : forall a a' : R, (a + a') * pow s (mdeg β) = a * pow s (mdeg β) + a' * pow s (mdeg β))
      by (intros; cring_paths).
    rewrite e.
    pose proof (sum_fin_abs_scale_le _ hp n' _ _ (fun i =>
                  sum_fin_abs_scale_le _ hp m _ (fun _ => (2 * M) * (2 * r)) (fun l =>
                    mps_mult_bound (b j i l) (mvar (σ^-1 (ck_p i l))) r M r hr (hb j i l)
                      (fun δ => mvar_bound _ r (Rlt_le_incl _ _ hr) δ) β))).
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (c j β))
                  (pow_incr _ _ (mdeg β) (Rlt_le_incl _ _ hs) ck_ql_s_le)).
    pose proof (hc j β). linarith.
  Qed.

  Lemma ck_ql_M'_pos : 0 < M'.
  Proof.
    assert (h : 0 ≤ sum_fin n' (fun _ => sum_fin m (fun _ => (2 * M) * (2 * r)))).
    { apply sum_fin_nonneg; intros i. apply sum_fin_nonneg; intros l.
      apply Rmult_le_pos; apply Rmult_le_pos; try apply Rlt_le_incl; try exact Rlt_0_2; assumption. }
    linarith.
  Qed.

  (** The sum of [f_j] at a point [y] with [Σ |y_t| < r]. *)
  Lemma ck_ql_f_sum (j : Fin m) (y : Fin N -> R) (hy : sum_fin N (fun t => Rabs (y t)) < r)
    (B : Fin n' -> Fin m -> R) (hB : forall i l, mps_sum (b j i l) y (B i l))
    (C : R) (hC : mps_sum (c j) y C)
    : mps_sum (ck_ql_f σ b c j) y
        (sum_fin n' (fun i => sum_fin m (fun l => B i l * y (σ^-1 (ck_p i l)))) + C).
  Proof.
    refine (mps_sum_plus _ _ y _ _ _ hC).
    refine (mps_sum_sum_fin y n' _ _ (fun i => mps_sum_sum_fin y m _ _ (fun l => _))).
    destruct (mps_abs_cv (b j i l) r M hr (hb j i l) y hy) as [A [hA _]].
    exact (mps_mult_sum _ _ y A hA _ _ (hB i l) (mps_sum_mvar _ y)).
  Qed.

  (** Warnick's Theorem 1, over [R]: on some diamond [Σ |x_i| < ε] the formal solution for
      the right sides [ck_ql_f] sums to functions [u_j] with partial derivatives [p_ij], which
      vanish on [x_n = 0] and solve [∂_n u_j = Σ_{i,l} b_i^{jl} (y) ∂_i u_l + c^j (y)], the
      series of [b_i^{jl}] and [c^j] converging at [y = (x, u (x), ∂' u (x))]. *)
  Theorem cauchy_kowalevski_quasilinear
    : {ε : R & ((0 < ε) *
       {uf : Fin m -> (Fin (S n') -> R) -> R &
        {pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall j x, D x < ε -> mps_sum (ck_coef σ (ck_ql_f σ b c) j) x (uf j x))
          * (forall j i x, D x < ε -> rpartial (uf j) x i (pf j i x))
          * (forall j x, D x < ε ->
               {B : Fin n' -> Fin m -> R & {C : R &
                 (forall i l, mps_sum (b j i l)
                    (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t)) (B i l))
                 * mps_sum (c j)
                     (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t)) C
                 * (pf j (inr tt) x
                    = (sum_fin n' (fun i => sum_fin m (fun l => B i l * pf l (inl i) x)) + C)%hierarchy)}})
          * (forall j x, D x < ε -> x (inr tt) = 0 -> uf j x = 0))%type}})%type}.
  Proof.
    destruct (cauchy_kowalevski_small σ M' s ck_ql_M'_pos ck_ql_s_pos (ck_ql_f σ b c)
                ck_ql_f_bound s ck_ql_s_pos) as [ε [hε [uf [pf [[[[hs hp] he] hd] hy]]]]].
    exists ε. split; [exact hε |]. exists uf, pf. refine (hs, hp, _, hd).
    intros j x hx.
    set (Y := fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t)).
    assert (hY : sum_fin N (fun t => Rabs (Y t)) < r).
    { refine (Rle_lt_trans _ _ _ (sum_fin_le _ _ (fun _ => s) (fun t => hy x t hx)) _).
      rewrite sum_fin_const, <- INR_of_nat. pose proof (INR_nonneg N). pose proof ck_ql_s_pos.
      assert (e : 2 * (INR N + 1) * s = r) by (cfield_paths; split; intros p; linarith).
      assert (e2 : 2 * (INR N + 1) * s = INR N * s + (INR N * s + 2 * s)) by cring_paths.
      pose proof (Rmult_le_pos _ _ X (Rlt_le_incl _ _ ck_ql_s_pos)). linarith. }
    pose (hB := fun i l => mps_cv (b j i l) r M hr (hb j i l) Y hY).
    pose (hC := mps_cv (c j) r M hr (hc j) Y hY).
    exists (fun i l => (hB i l).1), hC.1.
    refine (fun i l => (hB i l).2, hC.2, _).
    pose proof (ck_ql_f_sum j Y hY _ (fun i l => (hB i l).2) _ hC.2) as h1.
    refine (infinite_sum_unique _ _ _ (he j x hx) h1 @ _).
    apply (ap (fun g => sum_fin n' g + hC.1)), path_forall; intros i.
    apply (ap (sum_fin m)), path_forall; intros l.
    unfold Y. rewrite (eisretr σ). reflexivity.
  Qed.

End Quasilinear.
