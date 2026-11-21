(** The Cauchy–Kowalevski theorem when [f_j (0) = 0] (CK2 of docs/hints/28-pde.md, step 9):
    for a bijective slot map [σ], [f_j] with [(f_j)_0 = 0] and [|(f_j)_β| r^|β| ≤ M], and
    constants [ρ], [ω], [s] as in [CauchyKowalevskiMajorantSystem], the formal solution
    [u = ck_coef σ f] and its first derivatives converge on the diamond [Σ |x_i| < ε],
    [ε = s / (2 (n' + 1) + 2)]; there their sums [u_j (x)], [p_ij (x)] satisfy
    [∂_i u_j = p_ij], the equation (40) [∂_n u_j (x) = f_j (x, u (x), ∂' u (x))], and the
    data [u_j (x', 0) = 0] ([cauchy_kowalevski_zero]); its coefficients are bounded at the
    radius [ε] ([cauchy_kowalevski_zero_bounded]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy–Kovalevskaya theorem (McGill, 2011), Theorem 18, p. 9, existence for
    [f_j (0) = 0], by the proof's last step, p. 10: [U] majorises [u]
    ([CauchyKowalevskiMajorantSystem.ck_major_dominates]), so [u] converges where [U]
    does. Differences: real variables in place of complex ones; the radius is a value
    computed from [s], with [ρ], [ω], [s] hypotheses; the equation is proved on the sums,
    by the substitution theorem ([MultiSubstSum.mps_subst_sum]); and [f_j] is a family of
    coefficients, so its value at the point is the sum of its series there. Uniqueness
    and general [f_j (0)] are not proved here.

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
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiSubstSum.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import MajorantScalarBound.
From Quince.Analysis Require Import MajorantScalarCoefSum.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiMajorant.
From Quince.PDE Require Import CauchyKowalevskiMajorantFamily.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiMajorantSystem.
Local Open Scope hierarchy_scope.

(** * 1. Sum functions *)

(** A family majorised by one that converges at [y] converges at every [x] with
    [|x_i| ≤ y_i]. *)
Lemma mps_majorised_cv `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (A a : (Fin n -> nat) -> R) (hA : mps_majorises A a) (y : Fin n -> R) (S : R)
  (hS : mps_sum A y S) (x : Fin n -> R) (hx : forall i, Rabs (x i) ≤ y i)
  : {t : R & mps_sum a x t}.
Proof.
  destruct (mps_majorises_cv A a y S x hA hS hx) as [t [ht _]].
  exact (sum_cv_compare _ _ (fun d => mhom_abs_le a d x) t ht).
Qed.

(** A family that converges on the diamond [Σ |x_i| < ε] has a sum function there; it
    is [0] elsewhere. *)
Lemma mps_sum_fun `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (a : (Fin n -> nat) -> R) (ε : R)
  (h : forall x, sum_fin n (fun i => Rabs (x i)) < ε -> {t : R & mps_sum a x t})
  : {F : (Fin n -> R) -> R &
     forall x, sum_fin n (fun i => Rabs (x i)) < ε -> mps_sum a x (F x)}.
Proof.
  refine (fun x => match LEM (sum_fin n (fun i => Rabs (x i)) < ε) _ with
                   | inl hx => (h x hx).1
                   | inr _ => 0
                   end; fun x hx => _).
  cbn. destruct (LEM (sum_fin n (fun i => Rabs (x i)) < ε) _) as [hx' | nx];
    [exact (h x hx').2 | destruct (nx hx)].
Qed.

(** The arguments of [f_j] at [x]: [x_i] at a slot [z_i], [u_k (x)] at [u_k], and
    [p_(ik) (x)] at [p_(ik)]. *)
Definition ck_arg `{ua : Univalence} {n' m : nat} (x : Fin (S n') -> R)
  (u : Fin m -> R) (p : Fin n' -> Fin m -> R) (t : ck_slot n' m) : R
  := match t with ck_z l => x l | ck_u k => u k | ck_p l k => p l k end.

Example ck_arg_test `{ua : Univalence} (x : Fin 2 -> R) (u : Fin 1 -> R)
  (p : Fin 1 -> Fin 1 -> R)
  : (ck_arg x u p (ck_z (n' := 1) (m := 1) (inr tt)),
     ck_arg x u p (ck_p (n' := 1) (m := 1) (inr tt) (inr tt)))
    = (x (inr tt), p (inr tt) (inr tt))
  := idpath.

(** * 2. The solution *)

Section Zero.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r ρ : R)
    (hM : 0 < M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : INR n' * INR m * ρ * M < r)
    (ω s : R) (hω : 0 ≤ ω) (hs : 0 < s)
    (hc3 : 2 * (INR n' * INR m * ρ * ω) ≤ r - INR n' * INR m * ρ * M)
    (hξ : 2 * ((M + ω) * (1 / ρ + INR m * ω) * s) ≤ ω * (r - INR n' * INR m * ρ * M))
    (f : Fin m -> (Fin N -> nat) -> R)
    (hf0 : forall j β, mdeg β = 0%nat -> f j β = 0)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M).

  Local Notation u := (ck_coef σ f).
  Local Notation U := (ck_major_U (n' := n') (m := m) M r ρ).
  Local Notation L z := (sum_fin (S n') (fun i => ck_uweight ρ i * z i)).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).

  (** The radius [ε = s / (2 (n' + 1) + 2)]. *)
  Local Notation ε := (s / (2 * INR (S n') + 2)).

  Let hK : 1 ≤ INR (S n').
  Proof. pose proof (INR_nonneg n'). change (INR (S n')) with (1 + INR n'). linarith. Qed.

  Let hd : 0 < 2 * INR (S n') + 2.
  Proof. pose proof hK. linarith. Qed.

  Let hε : 0 < ε := Rmult_lt_0_compat _ _ hs (Rinv_pos _ hd).

  Let es : s = 2 * INR (S n') * ε + 2 * ε.
  Proof. cfield_paths. intros p. pose proof hd as q. rewrite p in q. linarith. Qed.

  Let hKε : 0 ≤ INR (S n') * ε := Rmult_le_pos _ _ (INR_nonneg _) (Rlt_le_incl _ _ hε).

  Let hdom (j : Fin m) : mps_majorises U (u j)
    := ck_major_dominates σ M r ρ hM hρ hρ1 hr ω s hω hs hc3 hξ f hf0 hfM j.

  (** [|L (z)| ≤ c] once [Σ |z_i| ≤ c]. *)
  Let hL (z : Fin (S n') -> R) (c : R) (h : D z ≤ c) : Rabs (L z) ≤ c.
  Proof.
    pose proof (ck_L_le M r ρ hM hρ hρ1 hr ω s hω hs hc3 hξ z). linarith.
  Qed.

  Let D_abs (x : Fin (S n') -> R) : D (fun i => Rabs (x i)) = D x.
  Proof. apply sum_fin_ext. intros i. apply Rabs_Rabsolu. Qed.

  Section Sums.
    Context (w v : R -> R)
      (hwsum : forall t, Rabs t < s ->
         infinite_sum (fun k => ps_deriv (ck_major_coef M r ρ m n') k * pow t k) (w t))
      (hvsum : forall t, Rabs t < s ->
         infinite_sum (fun k => ck_major_coef M r ρ m n' k * pow t k) (v t)).

    (** Where [Σ |x_i| < s], [u_j] and every [∂_i u_j] converge at [x]. *)
    Lemma ck_zero_cv (j : Fin m) (x : Fin (S n') -> R) (hx : D x < s)
      : {t : R & mps_sum (u j) x t}.
    Proof.
      refine (mps_majorised_cv U (u j) (hdom j) (fun i => Rabs (x i)) _
                (ck_major_U_sum M r ρ s v hvsum _ _) x (fun i => Rle_refl _)).
      apply (Rle_lt_trans _ (D x)); [| exact hx]. apply hL. rewrite D_abs. apply Rle_refl.
    Qed.

    Lemma ck_zero_deriv_cv (j : Fin m) (i : Fin (S n')) (x : Fin (S n') -> R) (hx : D x < s)
      : {t : R & mps_sum (mps_deriv (S n') i (u j)) x t}.
    Proof.
      refine (mps_majorised_cv (mps_deriv (S n') i U) _
                (mps_deriv_abs_le (S n') i (u j) U (hdom j)) (fun i => Rabs (x i)) _
                (ck_major_dU_sum M r ρ s w hwsum i _ _) x (fun i => Rle_refl _)).
      apply (Rle_lt_trans _ (D x)); [| exact hx]. apply hL. rewrite D_abs. apply Rle_refl.
    Qed.

    (** Gantumur's (29) for [u_j], at the radius [ε]. *)
    Lemma ck_zero_coef_bound (j : Fin m) (α : Fin (S n') -> nat)
      : Rabs (u j α) * pow ε (mdeg α) ≤ v (L (fun _ => ε)).
    Proof.
      assert (h : Rabs (L (fun _ : Fin (S n') => ε)) < s).
      { refine (Rle_lt_trans _ (INR (S n') * ε) _ (hL _ _ _) _).
        - rewrite (sum_fin_ext _ _ (fun _ => ε) (fun _ => Rabs_right _ (Rlt_le_incl _ _ hε))),
            sum_fin_const, <- INR_of_nat. apply Rle_refl.
        - set (e := ε) in *. set (K := INR (S n')) in *. pose proof es.
          assert (e2 : 2 * K * e = 2 * (K * e)) by cring_paths. pose proof hε. linarith. }
      refine (Rle_trans _ (U α * pow ε (mdeg α)) _ _ _).
      - exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (pow_lt _ _ hε)) (hdom j α)).
      - exact (mps_coef_bound U (ck_major_U_nonneg M r ρ hM hρ hρ1 hr ω s hω hs hc3 hξ) ε
                 (Rlt_le_incl _ _ hε) _ (ck_major_U_sum M r ρ s v hvsum _ h) α).
    Qed.

    (** In the section: [u_j], [p_ij = ∂_i u_j], (40) and the data on the diamond. *)
    Theorem ck_zero_of
      : {uf : Fin m -> (Fin (S n') -> R) -> R &
         {pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
          ((forall j x, D x < ε -> mps_sum (u j) x (uf j x))
           * (forall j i x, D x < ε -> rpartial (uf j) x i (pf j i x))
           * (forall j x, D x < ε ->
                mps_sum (f j)
                  (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t))
                  (pf j (inr tt) x))
           * (forall j x, D x < ε -> x (inr tt) = 0 -> uf j x = 0))%type}}.
    Proof.
      assert (hεs : forall x, D x < ε -> D x < s).
      { intros x hx. set (e := ε) in *. set (K := INR (S n')) in *. pose proof es.
        pose proof hKε. linarith. }
      set (uf := fun j => (mps_sum_fun (u j) ε (fun x hx => ck_zero_cv j x (hεs x hx))).1).
      set (pf := fun j i => (mps_sum_fun (mps_deriv (S n') i (u j)) ε
                               (fun x hx => ck_zero_deriv_cv j i x (hεs x hx))).1).
      assert (huf : forall j x, D x < ε -> mps_sum (u j) x (uf j x))
        by (intros j x hx; exact ((mps_sum_fun _ _ _).2 x hx)).
      assert (hpf : forall j i x, D x < ε -> mps_sum (mps_deriv (S n') i (u j)) x (pf j i x))
        by (intros j i x hx; exact ((mps_sum_fun _ _ _).2 x hx)).
      refine (uf; pf; (((huf, _), _), _)).
      - intros j i x hx.
        exact (mps_partial (u j) ε _ hε (ck_zero_coef_bound j) i (uf j) (pf j i) (huf j)
                 (hpf j i) x hx).
      - (* (40): [∂_n u_j] is [f_j ∘ I (u)] ([ck_coef_step]), which sums to [f_j] at the
           point by the substitution theorem with the majorants [F] and [I (U)]. *)
        intros j x hx.
        set (y := fun _ : Fin (S n') => 2 * ε).
        assert (hLy : Rabs (L y) < s).
        { refine (Rle_lt_trans _ (INR (S n') * (2 * ε)) _ (hL _ _ _) _).
          - unfold y.
            assert (a2 : Rabs (2 * ε) = 2 * ε) by (apply Rabs_right; pose proof hε; linarith).
            rewrite sum_fin_const, <- INR_of_nat, a2. apply Rle_refl.
          - set (e := ε) in *. set (K := INR (S n')) in *. pose proof es.
            assert (e2 : K * (2 * e) = 2 * K * e) by cring_paths. pose proof hε. linarith. }
        set (val := fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) t).
        assert (hu : forall i, mps_sum (ck_inner σ u i) x (val (σ i))).
        { intros i. unfold ck_inner, val. destruct (σ i) as [l | k | l k].
          - exact (mps_sum_mvar l x).
          - exact (huf k x hx).
          - exact (hpf k (inl l) x hx). }
        assert (hx' : forall l, Rabs (x l) ≤ 1 / 2 * y l).
        { intros l. pose proof (Rabs_le_sum_fin_abs x l). unfold y. linarith. }
        assert (hr0 : 0 < r).
        { pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (INR_nonneg n')
                        (INR_nonneg m)) (Rlt_le_incl _ _ hρ)) (Rlt_le_incl _ _ hM)).
          linarith. }
        pose proof (ck_major_majorises σ (f j) M r ρ hr0 hρ hρ1 (hf0 j) (hfM j)) as hA.
        pose proof (fun i => ck_inner_majorises σ u (fun _ => U) hdom i) as hG.
        pose proof (ck_major_inner_low σ M r ρ) as hG0.
        assert (hy : forall l, 0 ≤ y l) by (intros l; unfold y; pose proof hε; linarith).
        assert (hθ0 : 0 ≤ 1 / 2) by linarith.
        assert (hθ1 : 1 / 2 < 1) by linarith.
        pose proof (ck_major_val_sum σ M r ρ s w v hwsum hvsum y hLy) as hρy.
        pose proof (ck_major_F_val_sum σ M r ρ hM hρ hρ1 hr ω s hω hs hc3 hξ w v hwsum hvsum
                      y hLy) as hSA.
        destruct (mps_subst_outer_cv (f j) _ hA (ck_inner σ u) _ hG hG0 y hy (1 / 2) hθ0 hθ1
                    _ hρy _ hSA x hx' (fun i => val (σ i)) hu) as [Lv hLv].
        pose proof (mps_subst_sum (f j) _ hA (ck_inner σ u) _ hG hG0 y hy (1 / 2) hθ0 hθ1
                      _ hρy _ hSA x hx' (fun i => val (σ i)) hu Lv hLv) as S.
        pose proof (transport (fun a => mps_sum a x (pf j (inr tt) x))
                      (path_forall _ _ (ck_coef_step σ f j)) (hpf j (inr tt) x hx)) as S'.
        rewrite <- (infinite_sum_unique _ _ _ S S'). exact hLv.
      - (* The data: at [x_n = 0] every term vanishes, by the zero slice. *)
        intros j x hx hx0.
        assert (h0 : mps_sum (u j) x 0).
        { refine (infinite_sum_ext _ _ _ (fun d => _) (infinite_sum_first 0)).
          refine (_ @ (_ @ msum_zero (S n') d)^).
          - destruct (dec (0%nat = d)); reflexivity.
          - unfold mhom. apply msum_ext. intros α _.
            change (ck_coef σ f j α * (mpow (fun i => x (inl i)) (fun i => α (inl i))
                                       * pow (x (inr tt)) (α (inr tt))) = 0).
            rewrite hx0. generalize (ck_coef_slice σ f j α). generalize (α (inr tt)).
            intros [| k] hsl.
            + rewrite (hsl idpath). cring_paths.
            + change (ck_coef σ f j α * (mpow (fun i => x (inl i)) (fun i => α (inl i))
                                         * (0 * pow 0 k)) = 0). cring_paths. }
        exact (infinite_sum_unique _ _ _ (huf j x hx) h0).
    Qed.

  End Sums.

  (** CK2 for [f_j (0) = 0]: on the diamond [Σ |x_i| < ε] the formal solution sums to
      functions [u_j] with partial derivatives [p_ij], which solve (40),
      [∂_n u_j (x) = f_j (x, u (x), ∂' u (x))], with [u_j (x', 0) = 0]. *)
  Theorem cauchy_kowalevski_zero
    : {uf : Fin m -> (Fin (S n') -> R) -> R &
       {pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
        ((forall j x, D x < ε -> mps_sum (u j) x (uf j x))
         * (forall j i x, D x < ε -> rpartial (uf j) x i (pf j i x))
         * (forall j x, D x < ε ->
              mps_sum (f j)
                (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t))
                (pf j (inr tt) x))
         * (forall j x, D x < ε -> x (inr tt) = 0 -> uf j x = 0))%type}}.
  Proof.
    destruct (ps_bounded_sum_fun _ s (ck_major_coef_bounded M r ρ m n' hM hρ hr ω s hω
                (Rlt_le_incl _ _ hs) hc3 hξ)) as [v hv].
    destruct (ps_bounded_sum_fun _ s (ck_major_coef_deriv_bounded M r ρ m n' hM hρ hr ω s hω
                (Rlt_le_incl _ _ hs) hc3 hξ)) as [w hw].
    exact (ck_zero_of w v hw hv).
  Qed.

  (** Gantumur's (29) at the radius [ε]: the coefficients of the formal solution are
      bounded there, [|(u_j)_α| ε^|α| ≤ C]. *)
  Theorem cauchy_kowalevski_zero_bounded
    : {C : R & forall j α, Rabs (u j α) * pow ε (mdeg α) ≤ C}.
  Proof.
    destruct (ps_bounded_sum_fun _ s (ck_major_coef_bounded M r ρ m n' hM hρ hr ω s hω
                (Rlt_le_incl _ _ hs) hc3 hξ)) as [v hv].
    exact (_; ck_zero_coef_bound v hv).
  Qed.

End Zero.
