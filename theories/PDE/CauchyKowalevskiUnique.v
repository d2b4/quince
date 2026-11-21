(** Uniqueness in the Cauchy–Kowalevski theorem (CK3 of docs/hints/28-pde.md, step 10):
    for any slot map [σ] and [f_j] with [|(f_j)_β| r^|β| ≤ M], families [v_j] with
    [|(v_j)_α| t^|α| ≤ C] whose sums [u_j], with partial derivatives [p_ij], solve (40)
    with [u_j (x', 0) = 0] on the diamond [Σ |x_i| < t] are the formal solution,
    [v_j = ck_coef σ f j] ([cauchy_kowalevski_unique]). The data give a zero slice
    ([ck_unique_slice], by the identity theorem in [n'] variables); [p_ij] is the sum of
    [∂_i v_j] ([ck_unique_deriv_sum]); [I (v)] has no constant terms
    ([ck_unique_inner_low]) and so sums to as little as wanted at a point near [0]
    ([ck_unique_inner_small]); there step 10's lemma, with the majorants [|f_j|] and
    [|I (v)|], gives the formal system, whose solution is unique.

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy–Kovalevskaya theorem (McGill, 2011), Theorem 18, p. 9, uniqueness.
    Differences: real variables in place of complex ones; a solution analytic at [0] is
    given by its families of coefficients, bounded as above, with the equation and the
    data stated on their sums; [f_j] is a family of coefficients with the bound above, in
    place of a function analytic at [0], and [f_j (0)] is any value; and the conclusion
    is equality of coefficients, so two solutions agree where both are the sums of their
    series.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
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
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import MultiIdentity.
From Quince.Analysis Require Import MultiSliceScale.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiZero.
Local Open Scope hierarchy_scope.

(** * 1. The coordinate family *)

(** [|(z_l)_δ| e^|δ| ≤ e]. *)
Lemma mvar_bound `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (l : Fin n)
  (e : R) (he : 0 ≤ e) (δ : Fin n -> nat)
  : Rabs (mvar l δ) * pow e (mdeg δ) ≤ e.
Proof.
  unfold mvar. destruct (mdelta_cases n (munit n l) δ) as [h | [h h']].
  - rewrite h, Rabs_R0. assert (e0 : 0 * pow e (mdeg δ) = 0) by cring_paths. rewrite e0.
    exact he.
  - rewrite h, Rabs_R1, <- (ap mdeg (path_forall _ _ h')), mdeg_munit.
    change (1 * (e * 1) ≤ e). assert (e1 : 1 * (e * 1) = e) by cring_paths. rewrite e1.
    apply Rle_refl.
Qed.

(** * 2. Uniqueness *)

Section Unique.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N -> ck_slot n' m)
    (f : Fin m -> (Fin N -> nat) -> R) (M r : R) (hr : 0 < r)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M)
    (v : Fin m -> (Fin (S n') -> nat) -> R) (C t : R) (ht : 0 < t)
    (hvC : forall j α, Rabs (v j α) * pow t (mdeg α) ≤ C)
    (uf : Fin m -> (Fin (S n') -> R) -> R) (pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R).

  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).

  Context
    (huf : forall j x, D x < t -> mps_sum (v j) x (uf j x))
    (hpf : forall j i x, D x < t -> rpartial (uf j) x i (pf j i x))
    (heq : forall j x, D x < t ->
       mps_sum (f j) (fun k => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ k))
         (pf j (inr tt) x))
    (hdata : forall j x, D x < t -> x (inr tt) = 0 -> uf j x = 0).

  (** The radius [e = t / 2] on which the derivative families are summed. *)
  Local Notation e := (t / 2).
  Local Notation G i := (fun δ => Rabs (ck_inner σ v i δ)).

  Let h2 : (0:R) < 2.
  Proof. linarith. Qed.

  Let half_sum (a : R) : 1 / 2 * a + 1 / 2 * a = a.
  Proof. cfield_paths. intros p. pose proof h2 as q. rewrite p in q. linarith. Qed.

  Let hhalf : 0 < 1 / 2.
  Proof. exact (Rmult_lt_0_compat _ _ Rlt_0_1 (Rinv_pos 2 h2)). Qed.

  Let he0 : 0 < e.
  Proof. exact (Rmult_lt_0_compat _ _ ht (Rinv_pos 2 h2)). Qed.

  Let he : e < t.
  Proof.
    assert (e3 : e + e = t) by (cfield_paths; intros p; pose proof h2 as q; rewrite p in q;
                                linarith).
    linarith.
  Qed.

  (** The data on sums give the data on coefficients: [(v_j)_α = 0] when [α_n = 0]. *)
  Lemma ck_unique_slice (j : Fin m) (α : Fin (S n') -> nat) (hα : α (inr tt) = 0%nat)
    : v j α = 0.
  Proof.
    assert (H : forall β, v j (fin_snoc β 0%nat) = 0).
    { refine (mps_identity _ t ht (fun x' hx' => _)).
      set (x := fin_snoc x' (0:R)).
      assert (hx : D x < t).
      { change (sum_fin n' (fun i => Rabs (x' i)) + Rabs 0 < t).
        rewrite Rabs_R0, Rplus_0_r. exact hx'. }
      pose proof (mps_sum_slice (v j) x idpath _ (huf j x hx)) as S.
      rewrite (hdata j x hx idpath) in S. exact S. }
    refine (_ @ H (fun i => α (inl i))). apply ap. apply path_forall.
    intros [i | []]; [reflexivity | exact hα].
  Qed.

  (** The bound at [e]. *)
  Lemma ck_unique_bound_e (j : Fin m) (α : Fin (S n') -> nat)
    : Rabs (v j α) * pow e (mdeg α) ≤ C.
  Proof.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) _) (hvC j α)).
    exact (pow_incr _ _ _ (Rlt_le_incl _ _ he0) (Rlt_le_incl _ _ he)).
  Qed.

  (** Where [Σ |x_i| < e], [p_ij (x)] is the sum of [∂_i v_j] at [x]. *)
  Lemma ck_unique_deriv_sum (j : Fin m) (i : Fin (S n')) (x : Fin (S n') -> R) (hx : D x < e)
    : mps_sum (mps_deriv (S n') i (v j)) x (pf j i x).
  Proof.
    pose proof (fun α => mps_deriv_coef_bound (v j) t C e he0 he (hvC j) i α) as hK.
    destruct (mps_sum_fun (mps_deriv (S n') i (v j)) e (fun y hy => mps_cv _ e _ he0 hK y hy))
      as [g hg].
    assert (hxt : forall y, D y < e -> D y < t) by (intros y hy; linarith).
    pose proof (mps_partial (v j) e C he0 (ck_unique_bound_e j) i (uf j) g
                  (fun y hy => huf j y (hxt y hy)) hg x hx) as P.
    rewrite <- (uniqueness_limite _ 0 _ _ P (hpf j i x (hxt x hx))). exact (hg x hx).
  Qed.

  (** [I (v)] has no constant terms. *)
  Lemma ck_unique_inner_low (i : Fin N) (δ : Fin (S n') -> nat) (hδ : Nat.Core.lt (mdeg δ) 1)
    : G i δ = 0.
  Proof.
    assert (h0 : mdeg δ = 0%nat).
    { revert hδ. generalize (mdeg δ). intros [| d] hd;
        [reflexivity | destruct (Nat.Core.not_lt_zero_r _ (Nat.Core.leq_pred' hd))]. }
    assert (hn : δ (inr tt) = 0%nat).
    { pose proof h0 as h. unfold mdeg in h. cbn in h. revert h. generalize (δ (inr tt)).
      intros [| k] h; [reflexivity|].
      exact (Empty_rec (Nat.Core.neq_nat_zero_succ _ ((Nat.Core.nat_add_succ_r _ _)^ @ h)^)). }
    change (Rabs (ck_inner σ v i δ) = 0). unfold ck_inner. destruct (σ i) as [l | k | l k].
    - unfold mvar. destruct (mdelta_cases _ (munit (S n') l) δ) as [h | [h h']].
      + rewrite h. exact Rabs_R0.
      + pose proof (mdeg_munit (S n') l) as q. rewrite (ap mdeg (path_forall _ _ h')), h0 in q.
        destruct (Nat.Core.neq_nat_zero_succ _ q).
    - rewrite (ck_unique_slice k δ hn). exact Rabs_R0.
    - change (Rabs (mps_deriv n' l (fun β => v k (fin_snoc β (δ (inr tt))))
                      (fun j => δ (inl j))) = 0).
      rewrite (mps_deriv_zero_fam n' l (fun β => v k (fin_snoc β (δ (inr tt))))
                 (fun β => ck_unique_slice k (fin_snoc β (δ (inr tt))) hn) _).
      exact Rabs_R0.
  Qed.

  (** A bound at [e] for every slot of [I (v)], with [B = e + |C| + |C| / (t − e)]. *)
  Local Notation B := (e + Rabs C + Rabs C / (t - e)).

  Let hte : 0 < t - e.
  Proof. linarith. Qed.

  Let hBC : 0 ≤ Rabs C / (t - e).
  Proof. exact (Rmult_le_pos _ _ (Rabs_pos C) (Rlt_le_incl _ _ (Rinv_pos _ hte))). Qed.

  Lemma ck_unique_inner_bound (i : Fin N) (δ : Fin (S n') -> nat)
    : Rabs (ck_inner σ v i δ) * pow e (mdeg δ) ≤ B.
  Proof.
    pose proof hBC as hq. pose proof (Rabs_pos C). pose proof (Rle_abs C) as hCC.
    unfold ck_inner. destruct (σ i) as [l | k | l k].
    - pose proof (mvar_bound l e (Rlt_le_incl _ _ he0) δ). linarith.
    - pose proof (ck_unique_bound_e k δ). linarith.
    - pose proof (mps_deriv_coef_bound (v k) t C e he0 he (hvC k) (inl l) δ).
      assert (h3 : C / (t - e) ≤ Rabs C / (t - e))
        by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hte)) hCC).
      linarith.
  Qed.

  (** [|I (v)|] converges at [(c_0, …, c_0)], [c_0 = e / (2 (n' + 1))], with sum at most
      [2 B]. *)
  Local Notation c0 := (e / (2 * INR (S n'))).

  Let hK : 0 < 2 * INR (S n').
  Proof. pose proof (INR_nonneg n'). change (INR (S n')) with (1 + INR n'). linarith. Qed.

  Let hc0 : 0 < c0.
  Proof. exact (Rmult_lt_0_compat _ _ he0 (Rinv_pos _ hK)). Qed.

  Let hDc0 : D (fun _ : Fin (S n') => c0) = e / 2.
  Proof.
    pose proof (INR_nonneg n'). change (sum_fin (S n') (fun _ => Rabs c0) = e / 2).
    rewrite sum_fin_const, <- INR_of_nat, (Rabs_right _ (Rlt_le_incl _ _ hc0)). cfield_paths.
    split; intros p; [pose proof h2 as q; rewrite p in q | change (1 + INR n' = 0) in p];
      linarith.
  Qed.

  Lemma ck_unique_inner_cv (i : Fin N)
    : {l : R & (mps_sum (G i) (fun _ => Rabs c0) l * (l ≤ 2 * B))%type}.
  Proof.
    assert (hDlt : D (fun _ : Fin (S n') => c0) < e).
    { rewrite hDc0. pose proof (half_sum e). assert (e6 : e / 2 = 1 / 2 * e) by cring_paths.
      pose proof (Rmult_lt_0_compat _ _ hhalf he0). linarith. }
    destruct (mps_abs_cv (ck_inner σ v i) e B he0 (ck_unique_inner_bound i) (fun _ => c0) hDlt)
      as [l [hl hle]].
    exists l. split; [exact hl|]. rewrite hDc0 in hle.
    assert (q1 : e / 2 / e = 1 / 2).
    { cfield_paths. split; intros p; [pose proof h2 as q; rewrite p in q | rewrite p in ht];
        linarith. }
    assert (q2 : 1 - 1 / 2 = 1 / 2).
    { pose proof (half_sum 1). assert (e7 : 1 / 2 * 1 = 1 / 2) by cring_paths. linarith. }
    assert (q3 : B / (1 / 2) = 2 * B).
    { cfield_paths. split; intros p; [pose proof h2 as q; rewrite p in q | rewrite p in hte];
        linarith. }
    change (l ≤ B * / (1 - e / 2 / e)) in hle. rewrite q1, q2 in hle.
    change (l ≤ B / (1 / 2)) in hle. rewrite q3 in hle. exact hle.
  Qed.

  (** A factor [λ ∈ (0, 1]] with [λ (2 B) ≤ η]. *)
  Lemma ck_unique_scale (η : R) (hη : 0 < η)
    : {lam : R & ((0 < lam) * (lam ≤ 1) * (lam * (2 * B) ≤ η))%type}.
  Proof.
    assert (hB : 0 < 2 * B) by (pose proof (Rabs_pos C); linarith).
    assert (hηB : 0 < η + 2 * B) by linarith.
    exists (η / (η + 2 * B)). refine ((Rmult_lt_0_compat _ _ hη (Rinv_pos _ hηB), _), _).
    - refine (OrderedSquares.div_le_of_le_mult _ _ _ hηB _). linarith.
    - assert (e8 : η / (η + 2 * B) * (2 * B) = η * (2 * B) / (η + 2 * B)) by cring_paths.
      rewrite e8. refine (OrderedSquares.div_le_of_le_mult _ _ _ hηB _).
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη) (Rlt_le_incl _ _ hη)).
      assert (e9 : η * (η + 2 * B) = η * η + η * (2 * B)) by cring_paths. rewrite e9. linarith.
  Qed.

  (** For every [η > 0] there is a point [(c, …, c)], [0 < c ≤ e], at which [|I (v)|]
      sums to at most [η] in each slot. *)
  Lemma ck_unique_inner_small (η : R) (hη : 0 < η)
    : {c : R & ((0 < c) * (c ≤ e) *
       {ρy : Fin N -> R & (forall i, mps_sum (G i) (fun _ => c) (ρy i))
                          * (forall i, 0 ≤ ρy i) * (forall i, ρy i ≤ η)})%type}.
  Proof.
    destruct (ck_unique_scale η hη) as [lam [[hl0 hl1] hlB]].
    assert (hA0 : forall i δ, mdeg δ = 0%nat -> G i δ = 0).
    { intros i δ hδ. refine (ck_unique_inner_low i δ _). rewrite hδ.
      exact (Nat.Core.leq_refl 1). }
    set (S1 := fun i => mps_sum_scale_le (G i) (fun δ => Rabs_pos _) (hA0 i) (fun _ => Rabs c0)
                (fun _ => Rabs_pos _) _ (fst (ck_unique_inner_cv i).2) lam (Rlt_le_incl _ _ hl0)
                hl1).
    exists (lam * Rabs c0).
    refine ((_, _), ((fun i => (S1 i).1);
              ((fun i => fst (fst (S1 i).2), fun i => snd (fst (S1 i).2)), fun i => _))).
    - rewrite (Rabs_right _ (Rlt_le_incl _ _ hc0)). exact (Rmult_lt_0_compat _ _ hl0 hc0).
    - pose proof (Rabs_le_sum_fin_abs (fun _ : Fin (S n') => c0) (inr tt)) as hc.
      rewrite hDc0 in hc. pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos c0) hl1).
      assert (e10 : 1 * Rabs c0 = Rabs c0) by cring_paths.
      assert (e11 : e / 2 = 1 / 2 * e) by cring_paths. pose proof (half_sum e).
      pose proof (Rmult_lt_0_compat _ _ hhalf he0). linarith.
    - pose proof (snd (S1 i).2). pose proof (snd (ck_unique_inner_cv i).2) as h3.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl0) h3). linarith.
  Qed.

  (** A point whose [N] coordinates lie in [[0, r / (2 (N + 1))]] lies in the diamond of
      radius [r]. *)
  Lemma ck_unique_point_lt (ρy : Fin N -> R) (h0 : forall i, 0 ≤ ρy i)
    (h : forall i, ρy i ≤ r / (2 * (INR N + 1)))
    : sum_fin N (fun i => Rabs (ρy i)) < r.
  Proof.
    pose proof (INR_nonneg N). set (η := r / (2 * (INR N + 1))) in *.
    refine (Rle_lt_trans _ (sum_fin N (fun _ => η)) _ (sum_fin_le _ _ _ (fun i => _)) _).
    - rewrite (Rabs_right _ (h0 i)). exact (h i).
    - rewrite sum_fin_const, <- INR_of_nat.
      assert (e1 : (INR N + 1) * η + (INR N + 1) * η = r).
      { unfold η. cfield_paths.
        split; intros p; [pose proof h2 as q; rewrite p in q | ]; linarith. }
      assert (hη : 0 < η).
      { refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)). linarith. }
      assert (e2 : (INR N + 1) * η = INR N * η + η) by cring_paths.
      linarith.
  Qed.

  (** CK3: the coefficients of a solution are those of the formal solution. *)
  Theorem cauchy_kowalevski_unique (j : Fin m) (α : Fin (S n') -> nat)
    : v j α = ck_coef σ f j α.
  Proof.
    refine (ck_coef_unique σ f v (fun j α h => ck_unique_slice j α h) (fun j' α' => _) j α).
    assert (hη : 0 < r / (2 * (INR N + 1))).
    { refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)). pose proof (INR_nonneg N). linarith. }
    destruct (ck_unique_inner_small _ hη) as [c [[hcp hce] [ρy [[hρy hρ0] hρη]]]].
    pose proof (ck_unique_point_lt ρy hρ0 hρη) as hD.
    set (SA := fun j => (mps_abs_cv (f j) r M hr (hfM j) ρy hD).1).
    assert (hSA : forall j, mps_sum (fun β => Rabs (f j β)) ρy (SA j)).
    { intros j0. refine (infinite_sum_ext _ _ _ (fun d => _)
                           (fst (mps_abs_cv (f j0) r M hr (hfM j0) ρy hD).2)).
      apply mhom_ext_x. intros i. exact (Rabs_right _ (hρ0 i)). }
    assert (hxe : forall x, D x < 1 / 2 * c -> D x < e).
    { intros x hx. pose proof (half_sum c). pose proof (Rmult_lt_0_compat _ _ hhalf hcp).
      linarith. }
    refine (ck_system_of_sums σ f (fun j β => Rabs (f j β)) (fun j β => Rle_refl _) v
              (fun i δ => Rabs (ck_inner σ v i δ)) (fun i δ => Rle_refl _) ck_unique_inner_low
              (fun _ => c) (fun _ => Rlt_le_incl _ _ hcp) (1 / 2) (Rlt_le_incl _ _ hhalf) _
              ρy hρy SA hSA (1 / 2 * c) (Rmult_lt_0_compat _ _ hhalf hcp) (fun _ => Rle_refl _)
              (fun x i => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ i))
              (fun j x => pf j (inr tt) x) _ (fun x hx j => heq j x _)
              (fun x hx j => ck_unique_deriv_sum j (inr tt) x (hxe x hx)) j' α').
    - pose proof (half_sum 1). linarith.
    - intros x hx i. unfold ck_inner. destruct (σ i) as [l | k | l k].
      + exact (mps_sum_mvar l x).
      + refine (huf k x _). pose proof (hxe x hx). linarith.
      + exact (ck_unique_deriv_sum k (inl l) x (hxe x hx)).
    - pose proof (hxe x hx). linarith.
  Qed.

End Unique.
