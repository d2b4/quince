(** The Cauchy–Kowalevski theorem for any [f_j (0)] (CK2 of docs/hints/28-pde.md, step 11):
    for a bijective slot map [σ], [0 < M], [0 < r] and right sides with
    [|(f_j)_β| r^|β| ≤ M], there is a radius [ε > 0] on whose diamond [Σ |x_i| < ε] the
    formal solution [ck_coef σ f] sums to functions [u_j] with partial derivatives [p_ij],
    which solve (40), [∂_n u_j (x) = f_j (x, u (x), ∂' u (x))], with [u_j (x', 0) = 0]
    ([cauchy_kowalevski]); for any [η > 0] the diamond can be taken so small that every
    argument of [f_j] there is at most [η] ([cauchy_kowalevski_small]); and the formal
    solution is bounded on some polydisc, [|(u_j)_α| t^|α| ≤ K]
    ([cauchy_kowalevski_coef_bound]).

    The proof is step 11 of the hint. With [c_j = (f_j)_0], the shifted right sides
    [f̃_j = f_j ∘ T − c_j] of [CauchyKowalevskiShift] have no constant term and are bounded,
    so [CauchyKowalevskiRadius] solves the problem for [f̃] by sums [ũ_j], [p̃_ij] whose
    coefficients are bounded. The functions [u_j = ũ_j + c_j x_n] and
    [p_ij = p̃_ij + c_j δ_(i n)] solve the problem for [f] ([ck_lift_eq], by
    [CauchyKowalevskiShiftBound.ck_shift_f_sum] near [0], where the arguments of [f̃_j] are small
    ([ck_lift_small])); they are the sums of the families [ũ_j + c_j x_n], whose
    coefficients are therefore those of the formal solution for [f]
    ([CauchyKowalevskiUnique.cauchy_kowalevski_unique]). The arguments of [f_j] are those of
    [f̃_j] shifted by [c_j x_n], so they are small where those are ([ck_lift_arg_le]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Theorem 18, p. 9, existence, with the reduction in the first
    sentence of its proof: [u (z)] replaced by [u (z) − z_n ∂_n u (0)]. Differences: real
    variables in place of complex ones; [f_j] is a family of coefficients with
    [|(f_j)_β| r^|β| ≤ M] in place of a function analytic at [0], and its value at a point
    is the sum of its series there; the radius [ε] is shown to exist, not computed; and the
    reduction is made on sums, so that the formal solutions of the two problems are never
    compared directly. Uniqueness is used in the proof and not restated here.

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
From Quince.Algebra Require Import FreeModule.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Differential Require Import CkOn.
From Quince.Differential Require Import ReflectCoord.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiRadius.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiShift.
From Quince.PDE Require Import CauchyKowalevskiShiftBound.
Local Open Scope hierarchy_scope.

(** * 1. Lifting a solution for [f̃] to one for [f] *)

Lemma ck_half_lt `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (ht : 0 < t) : t / 2 < t.
Proof.
  pose proof (ck_half (lem := lem)) as [[hh _] _].
  assert (e3 : t / 2 = 1 / 2 * t) by cring_paths.
  pose proof (Rmult_lt_0_compat _ _ hh ht).
  assert (e4 : 1 / 2 * t + 1 / 2 * t = t)
    by (cfield_paths; intros p; assert (q : (0:R) < 2) by linarith; rewrite p in q; linarith).
  linarith.
Qed.

Section Lift.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M).

  Local Notation zn := (σ^-1 (ck_z (inr tt))).
  Local Notation ft := (ck_shift_f σ zn f).
  Local Notation s0 := (r / (2 * (INR N + 1) * (1 + M))).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation c j := (f j (fun _ => 0%nat)).

  (** A solution of the problem for [f̃] on [Σ |x_i| < t], from families [v_j] bounded at
      [t]. *)
  Context (v : Fin m -> (Fin (S n') -> nat) -> R) (C t : R) (ht : 0 < t)
    (hvC : forall j α, Rabs (v j α) * pow t (mdeg α) ≤ C)
    (uf : Fin m -> (Fin (S n') -> R) -> R) (pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (huf : forall j x, D x < t -> mps_sum (v j) x (uf j x))
    (hpf : forall j i x, D x < t -> rpartial (uf j) x i (pf j i x))
    (heq : forall j x, D x < t ->
       mps_sum (ft j) (fun k => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ k))
         (pf j (inr tt) x))
    (hdata : forall j x, D x < t -> x (inr tt) = 0 -> uf j x = 0).

  (** The lifted families and functions: [ũ_j + c_j x_n] and [p̃_ij + c_j δ_(i n)]. *)
  Local Notation v' j := (fun α => v j α + c j * mvar (n := S n') (inr tt) α).
  Local Notation uf' j w := (uf j w + c j * w%function (inr tt)).
  Local Notation pf' j i x := (pf j i x + c j * fbasis (S n') (inr tt) i).
  Local Notation y w := (fun k => ck_arg w (fun k => uf k w) (fun l k => pf k (inl l) w) (σ k)).

  Lemma ck_lift_c_le (j : Fin m) : Rabs (c j) ≤ M.
  Proof.
    pose proof (hfM j (fun _ => 0%nat)) as h. rewrite mdeg_zero in h.
    change (pow r 0) with 1 in h. rewrite Rmult_1_r in h. exact h.
  Qed.

  Lemma ck_lift_sum (j : Fin m) (x : Fin (S n') -> R) (hx : D x < t)
    : mps_sum (v' j) x (uf' j x).
  Proof.
    exact (mps_sum_plus _ _ x _ _ (huf j x hx) (mps_sum_scal _ _ x _ (mps_sum_mvar _ x))).
  Qed.

  Lemma ck_lift_partial (j : Fin m) (i : Fin (S n')) (x : Fin (S n') -> R) (hx : D x < t)
    : rpartial (fun z => uf' j z) x i (pf' j i x).
  Proof.
    exact (derivable_pt_lim_plus _ _ _ _ _ (hpf j i x hx)
             (rpartial_scale (c j) _ x i _ (rpartial_coord (n := S n') (inr tt) x i))).
  Qed.

  Lemma ck_lift_bound (j : Fin m) (α : Fin (S n') -> nat)
    : Rabs (v' j α) * pow t (mdeg α) ≤ C + M * t.
  Proof.
    pose proof (pow_le t (mdeg α) (Rlt_le_incl _ _ ht)) as hp.
    refine (Rle_trans _ ((Rabs (v j α) + Rabs (c j) * Rabs (mvar (n := S n') (inr tt) α)) * pow t (mdeg α))
              _ (Rmult_le_compat_r _ _ _ hp (Rle_trans _ _ _ (Rabs_triang _ _) _)) _).
    - rewrite Rabs_mult. apply Rle_refl.
    - pose proof (hvC j α). pose proof (mvar_bound (n := S n') (inr tt) t (Rlt_le_incl _ _ ht) α) as hb.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (c j)) hb).
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ht) (ck_lift_c_le j)).
      assert (e : (Rabs (v j α) + Rabs (c j) * Rabs (mvar (n := S n') (inr tt) α)) * pow t (mdeg α)
                  = Rabs (v j α) * pow t (mdeg α)
                    + Rabs (c j) * (Rabs (mvar (n := S n') (inr tt) α) * pow t (mdeg α))) by cring_paths.
      rewrite e. linarith.
  Qed.

  Lemma ck_lift_data (j : Fin m) (x : Fin (S n') -> R) (hx : D x < t) (h0 : x (inr tt) = 0)
    : uf' j x = 0.
  Proof. rewrite (hdata j x hx h0), h0. cring_paths. Qed.

  (** Near [0] the arguments of [f̃_j] are small: for every [η > 0] there is [e ∈ (0, t / 2]]
      with [|y_k (x)| ≤ η] where [Σ |x_i| < e]. *)
  Lemma ck_lift_small (η : R) (hη : 0 < η)
    : {e : R & ((0 < e) * (e ≤ t / 2) *
       (forall x, D x < e -> forall k, Rabs (y x k) ≤ η))%type}.
  Proof.
    destruct (ck_unique_inner_small σ r hr v C t ht hvC uf huf hdata η hη)
      as [e [[he0 het] [ρy [[hρ hρ0] hρη]]]].
    exists e. refine ((he0, het), (fun x hx k => _)).
    pose proof (ck_half_lt t ht).
    assert (hxt2 : D x < t / 2) by linarith.
    assert (hxt : D x < t) by linarith.
    refine (Rle_trans _ _ _ (mps_majorises_sum_le (fun δ => Rabs (ck_inner σ v k δ))
              (ck_inner σ v k) (fun _ => e) (ρy k) x (fun δ => Rle_refl _) (hρ k)
              (fun i => Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (Rabs_le_sum_fin_abs x i) hx))
              _ _) (hρη k)).
    unfold ck_inner. destruct (σ k) as [l | k' | l k'].
    - exact (mps_sum_mvar l x).
    - exact (huf k' x hxt).
    - exact (ck_unique_deriv_sum r hr v C t ht hvC uf pf huf hpf k' (inl l) x hxt2).
  Qed.

  (** At a point [x], the arguments of [f_j] for the lifted solution are [T (y (x))]. *)
  Lemma ck_lift_point (x : Fin (S n') -> R)
    : (fun k => ck_arg x (fun k => uf' k x) (fun l k => pf' k (inl l) x) (σ k))
      = (fun k => y x k + ck_shift_c σ f k * y x zn).
  Proof.
    apply path_forall. intros k. unfold ck_shift_c.
    assert (hz : y x zn = x (inr tt)).
    { change (ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ (σ^-1 (ck_z (inr tt))))
              = x (inr tt)).
      rewrite (eisretr σ). reflexivity. }
    rewrite hz. destruct (σ k) as [l | k' | l k']; cbn.
    - cring_paths.
    - reflexivity.
    - cring_paths.
  Qed.

  (** The lifted functions solve (40) for [f] where [Σ |x_i| < e], [e] from
      [ck_lift_small] at [η = s_0 / 2]. *)
  Lemma ck_lift_eq (j : Fin m) (x : Fin (S n') -> R) (hx : D x < t)
    (hy : forall k, Rabs (y x k) ≤ 1 / 2 * s0)
    : mps_sum (f j) (fun k => ck_arg x (fun k => uf' k x) (fun l k => pf' k (inl l) x) (σ k))
        (pf' j (inr tt) x).
  Proof.
    rewrite ck_lift_point.
    change (fbasis (S n') (inr tt) (inr tt)) with (kronecker (S n') (inr tt) (inr tt)).
    rewrite kronecker_refl, Rmult_1_r.
    exact (ck_shift_f_sum σ zn f M r hM hr hfM j (y x) hy _ (heq j x hx)).
  Qed.

  (** Where the arguments of [f̃_j] are at most [η], those of [f_j] for the lifted functions
      are at most [(1 + M) η]. *)
  Lemma ck_lift_arg_le (x : Fin (S n') -> R) (η : R) (hy : forall k, Rabs (y x k) ≤ η) (k : Fin N)
    : Rabs (ck_arg x (fun k => uf' k x) (fun l k => pf' k (inl l) x) (σ k)) ≤ (1 + M) * η.
  Proof.
    pose proof (ap10 (ck_lift_point x) k) as e. cbn beta in e. rewrite e.
    assert (hc : Rabs (ck_shift_c σ f k) ≤ M).
    { unfold ck_shift_c. destruct (σ k) as [l | k' | l k'];
        [rewrite Rabs_R0; linarith | exact (ck_lift_c_le k') | rewrite Rabs_R0; linarith]. }
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_mult.
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (y x zn)) hc).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hM) (hy zn)).
    pose proof (hy k). assert (e2 : (1 + M) * η = η + M * η) by cring_paths. linarith.
  Qed.

End Lift.

(** * 2. The theorem *)

Section General.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M).

  Local Notation zn := (σ^-1 (ck_z (inr tt))).
  Local Notation ft := (ck_shift_f σ zn f).
  Local Notation s0 := (r / (2 * (INR N + 1) * (1 + M))).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation u := (ck_coef σ f).

  (** CK2 for any [f_j (0)], with small arguments: for every [η > 0], on some diamond
      [Σ |x_i| < ε] the formal solution sums to functions [u_j] with partial derivatives
      [p_ij], which solve (40) with [u_j (x', 0) = 0], and every argument of [f_j] there is at
      most [η] in absolute value. *)
  Theorem cauchy_kowalevski_small (η : R) (hη : 0 < η)
    : {ε : R & ((0 < ε) *
       {uf : Fin m -> (Fin (S n') -> R) -> R &
        {pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall j x, D x < ε -> mps_sum (u j) x (uf j x))
          * (forall j i x, D x < ε -> rpartial (uf j) x i (pf j i x))
          * (forall j x, D x < ε ->
               mps_sum (f j)
                 (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t))
                 (pf j (inr tt) x))
          * (forall j x, D x < ε -> x (inr tt) = 0 -> uf j x = 0)
          * (forall x t, D x < ε ->
               Rabs (ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t)) ≤ η))%type}})%type}.
  Proof.
    pose proof (ck_half (lem := lem)) as [[hh _] _].
    pose proof (ck_shift_s0_pos (N := N) M r hM hr) as hs0.
    assert (hM2 : 0 < 2 * M) by linarith.
    assert (hr2 : 0 < 1 / 2 * s0) by exact (Rmult_lt_0_compat _ _ hh hs0).
    pose proof (ck_shift_f0 σ zn f) as hft0.
    pose proof (ck_shift_f_bound σ zn f M r hM hr hfM) as hftM.
    destruct (cauchy_kowalevski_zero_radius σ (2 * M) _ hM2 hr2 _ hft0 hftM)
      as [uf [pf [[[hs hp] he] hd]]].
    destruct (cauchy_kowalevski_zero_radius_bounded σ (2 * M) _ hM2 hr2 _ hft0 hftM) as [C hC].
    pose proof (ck_radius_s_pos (2 * M) _ n' m hM2 hr2) as hsp.
    match type of hC with forall j α, _ * pow ?e _ ≤ _ => set (t := e) in * end.
    assert (ht : 0 < t).
    { refine (Rmult_lt_0_compat _ _ hsp (Rinv_pos _ _)). pose proof (INR_nonneg n'.+1).
      linarith. }
    clearbody t.
    assert (hη1 : 0 < η / (1 + M))
      by (refine (Rmult_lt_0_compat _ _ hη (Rinv_pos _ _)); linarith).
    destruct (ck_lift_small σ M r hM hr _ C t ht hC uf pf hs hp hd _ (Rmin_pos _ _ hr2 hη1))
      as [e [[he0 het] hy0]].
    pose (hy := fun x hx k => Rle_trans _ _ _ (hy0 x hx k) (Rmin_l _ _)).
    pose proof (ck_half_lt t ht).
    assert (hxt : forall x, D x < e -> D x < t) by (intros x hx; linarith).
    pose (uf' := fun j x => uf j x + f j (fun _ => 0%nat) * x (inr tt)).
    pose (pf' := fun j i x => pf j i x + f j (fun _ => 0%nat) * fbasis (S n') (inr tt) i).
    (* The lifted families have the sums of a solution, so they are the formal solution. *)
    assert (hcoef : forall j α, ck_coef σ ft j α + f j (fun _ => 0%nat) * mvar (n := S n') (inr tt) α
                                = u j α).
    { intros j α.
      refine (cauchy_kowalevski_unique σ f M r hr hfM _ (C + M * t) e he0 _ uf' pf'
               (fun j x hx => ck_lift_sum f _ t uf hs j x (hxt x hx))
               (fun j i x hx => ck_lift_partial f t uf pf hp j i x (hxt x hx))
               (fun j x hx => ck_lift_eq σ M r hM hr f hfM t uf pf he j x (hxt x hx) (hy x hx))
               (fun j x hx h0 => ck_lift_data f t uf hd j x (hxt x hx) h0) j α).
      intros j' α'. refine (Rle_trans _ _ _ _ (ck_lift_bound M r hM hr f hfM _ C t ht hC j' α')).
      refine (Rmult_le_compat_l _ _ _ (Rabs_pos _) (pow_incr _ _ _ (Rlt_le_incl _ _ he0) _)).
      linarith. }
    exists e. split; [exact he0|]. exists uf', pf'. refine (_, _, _, _, _).
    - intros j x hx. rewrite <- (path_forall _ _ (hcoef j)).
      exact (ck_lift_sum f _ t uf hs j x (hxt x hx)).
    - intros j i x hx. exact (ck_lift_partial f t uf pf hp j i x (hxt x hx)).
    - intros j x hx. exact (ck_lift_eq σ M r hM hr f hfM t uf pf he j x (hxt x hx) (hy x hx)).
    - intros j x hx h0. exact (ck_lift_data f t uf hd j x (hxt x hx) h0).
    - intros x k hx.
      refine (Rle_trans _ _ _ (ck_lift_arg_le σ M r hM hr f hfM t ht uf pf x _
                                 (fun k => Rle_trans _ _ _ (hy0 x hx k) (Rmin_r _ _)) k) _).
      assert (h1 : 1 + M <> 0) by (intros p; linarith).
      assert (e1 : (1 + M) * (η / (1 + M)) = η) by (cfield_paths; exact h1).
      rewrite e1. exact (Rle_refl _).
  Qed.

  (** CK2 for any [f_j (0)]: on some diamond [Σ |x_i| < ε] the formal solution sums to
      functions [u_j] with partial derivatives [p_ij], which solve (40) with
      [u_j (x', 0) = 0]. *)
  Theorem cauchy_kowalevski
    : {ε : R & ((0 < ε) *
       {uf : Fin m -> (Fin (S n') -> R) -> R &
        {pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall j x, D x < ε -> mps_sum (u j) x (uf j x))
          * (forall j i x, D x < ε -> rpartial (uf j) x i (pf j i x))
          * (forall j x, D x < ε ->
               mps_sum (f j)
                 (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t))
                 (pf j (inr tt) x))
          * (forall j x, D x < ε -> x (inr tt) = 0 -> uf j x = 0))%type}})%type}.
  Proof.
    destruct (cauchy_kowalevski_small 1 Rlt_0_1) as [ε [hε [uf [pf [h _]]]]].
    exact (ε; (hε, (uf; (pf; h)))).
  Qed.

  (** The formal solution is bounded on some polydisc: [|(u_j)_α| t^|α| ≤ K] for some
      [t > 0]. In the proof of [cauchy_kowalevski_small], [u_j] is the formal solution of
      the shifted system plus [f_j (0) x_n], and both are bounded. *)
  Theorem cauchy_kowalevski_coef_bound
    : {t : R & {K : R & ((0 < t) * (forall j α, Rabs (u j α) * pow t (mdeg α) ≤ K))%type}}.
  Proof.
    pose proof (ck_half (lem := lem)) as [[hh _] _].
    pose proof (ck_shift_s0_pos (N := N) M r hM hr) as hs0.
    assert (hM2 : 0 < 2 * M) by linarith.
    assert (hr2 : 0 < 1 / 2 * s0) by exact (Rmult_lt_0_compat _ _ hh hs0).
    pose proof (ck_shift_f0 σ zn f) as hft0.
    pose proof (ck_shift_f_bound σ zn f M r hM hr hfM) as hftM.
    destruct (cauchy_kowalevski_zero_radius σ (2 * M) _ hM2 hr2 _ hft0 hftM)
      as [uf [pf [[[hs hp] he] hd]]].
    destruct (cauchy_kowalevski_zero_radius_bounded σ (2 * M) _ hM2 hr2 _ hft0 hftM) as [C hC].
    pose proof (ck_radius_s_pos (2 * M) _ n' m hM2 hr2) as hsp.
    match type of hC with forall j α, _ * pow ?e _ ≤ _ => set (t := e) in * end.
    assert (ht : 0 < t).
    { refine (Rmult_lt_0_compat _ _ hsp (Rinv_pos _ _)). pose proof (INR_nonneg n'.+1).
      linarith. }
    clearbody t.
    destruct (ck_lift_small σ M r hM hr _ C t ht hC uf pf hs hp hd _ hr2)
      as [e [[he0 het] hy0]].
    pose proof (ck_half_lt t ht).
    assert (hxt : forall x, D x < e -> D x < t) by (intros x hx; linarith).
    pose (uf' := fun j x => uf j x + f j (fun _ => 0%nat) * x (inr tt)).
    pose (pf' := fun j i x => pf j i x + f j (fun _ => 0%nat) * fbasis (S n') (inr tt) i).
    assert (hcoef : forall j α, ck_coef σ ft j α + f j (fun _ => 0%nat) * mvar (n := S n') (inr tt) α
                                = u j α).
    { intros j α.
      refine (cauchy_kowalevski_unique σ f M r hr hfM _ (C + M * t) e he0 _ uf' pf'
               (fun j x hx => ck_lift_sum f _ t uf hs j x (hxt x hx))
               (fun j i x hx => ck_lift_partial f t uf pf hp j i x (hxt x hx))
               (fun j x hx => ck_lift_eq σ M r hM hr f hfM t uf pf he j x (hxt x hx)
                                (hy0 x hx))
               (fun j x hx h0 => ck_lift_data f t uf hd j x (hxt x hx) h0) j α).
      intros j' α'. refine (Rle_trans _ _ _ _ (ck_lift_bound M r hM hr f hfM _ C t ht hC j' α')).
      refine (Rmult_le_compat_l _ _ _ (Rabs_pos _) (pow_incr _ _ _ (Rlt_le_incl _ _ he0) _)).
      linarith. }
    exists t, (C + M * t). split; [exact ht |]. intros j α. rewrite <- (hcoef j α).
    exact (ck_lift_bound M r hM hr f hfM _ C t ht hC j α).
  Qed.

End General.
