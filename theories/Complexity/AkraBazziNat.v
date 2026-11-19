(** The Akra–Bazzi theorem over the naturals, with floors and
    ceilings: if [T n = Σ_{i<k} a i T (r (b i n)) + g n] for [n > n₀],
    where [r] rounds a nonnegative real to a natural within [1] (the
    ceiling [ceil_nat] or the floor [floor_nat] of [Analysis/NatRound]),
    with [a i > 0], [0 < b i < 1], [Σ_{i<k} a i b i^p = 1], [g ≥ 0],
    every argument in [[1, n - 1]] past [n₀], [T] between positive
    constants on [[1, n₀]], and Leighton's condition 3 on
    [[r (b i x), x]], then [T n = Θ(n^p (1 + G n))] with
    [G x = ∫₁ˣ g(u) / u^(p+1) du].

    The proof extends [T] to the reals and applies
    [Complexity/AkraBazziTheorem2]. Past a natural [N] with
    [b i x > 2] and [(1 - b i) x > 2] for [x > N], the extension is
    [Σ a i T (r (b i x)) + g x], a recurrence with
    [h i x = r (b i x) - b i x], so [|h i x| < 1]; up to [N] it is
    [T ⌈x⌉], bounded by [nat_recurrence_bounded]. With [ε = 1],
    [|h i x| < 1 ≤ x / ln² x] for every [x > 1] ([one_le_ln_sq]).
    Both steps are in [Complexity/AkraBazziNatSteps]. The extension
    agrees with [T] at every natural [n ≥ 1].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), p. 6: the
    choice [h i x = ⌈b i x⌉ - b i x], with [|h i x| < 1], which
    extends Theorem 1 to ceilings, read in the rendered page. The notes
    state no theorem over the naturals; the statement here, the floor
    and the proof are original. Indices run over [0, ..., k-1].

    Contents:
    1. The theorem for a rounding [r]
    2. Ceilings and floors

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Rpower Integral NatRound.
From Quince.Complexity Require Import Asymptotic AkraBazziExponent LeightonLemma AkraBazzi
  AkraBazziTheorem2 AkraBazziNatSteps.

Local Open Scope hierarchy_scope.

(** * 1. The theorem for a rounding [r] *)

Section Rounded.

  (** [T] extended to the reals: [T ⌈x⌉] up to [N], the recurrence past it. *)
  Definition ab_extend `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (g : R -> R) (T : nat -> R) (r : R -> nat) (N : nat) (x : R) : R
    := match Rle_lt_dec x (INR N) with
       | inl _ => T (ceil_nat x)
       | inr _ => sum_range (fun i => a i * T (r (b i * x))) k + g x
       end.

  Lemma ab_extend_low `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (g : R -> R) (T : nat -> R) (r : R -> nat)
      (N : nat) (x : R) (hx : x ≤ INR N) : ab_extend k a b g T r N x = T (ceil_nat x).
  Proof.
    unfold ab_extend. destruct (Rle_lt_dec x (INR N)) as [_ | l]; [reflexivity |].
    destruct (Rlt_not_le _ _ l hx).
  Qed.

  Example ab_extend_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (g : R -> R) (T : nat -> R) (r : R -> nat)
      (N : nat) : ab_extend k a b g T r N (INR 0) = T 0%nat
    := ab_extend_low k a b g T r N (INR 0) (INR_le _ _ (leq_zero_l N)) @ ap T (ceil_nat_INR 0).

  (** The extension agrees with [T] at every natural past [0], once [N ≥ n₀]. *)
  Lemma ab_extend_INR `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (g : R -> R) (T : nat -> R) (r : R -> nat) (n0 : nat)
      (hrec : forall n, (n0 < n)%nat
      -> T n = sum_range (fun i => a i * T (r (b i * INR n))) k + g (INR n))
      (N n : nat) (hN : (n0 <= N)%nat) (hn : (1 <= n)%nat)
    : ab_extend k a b g T r N (INR n) = T n.
  Proof.
    unfold ab_extend. destruct (Rle_lt_dec (INR n) (INR N)) as [l | l].
    - exact (ap T (ceil_nat_INR n)).
    - exact (hrec n (leq_trans (leq_succ hN) (INR_lt_inv _ _ l)))^.
  Qed.

  (** Leighton's Theorem 2 over the naturals. *)
  Theorem akra_bazzi_rounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g G : R -> R) (T : nat -> R) (r : R -> nat) (n0 : nat)
      (c1 c2 m0 M0 : R) (hr : forall x, 0 ≤ x -> prod (x - 1 < INR (r x)) (INR (r x) < x + 1))
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hb1 : forall i, (i < k)%nat -> b i < 1) (hp : ab_sum k a b p = 1)
      (hg0 : forall x, 1 ≤ x -> 0 ≤ g x)
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hy : forall n i, (n0 < n)%nat -> (i < k)%nat
      -> prod (1 <= r (b i * INR n)%hierarchy)%nat (r (b i * INR n)%hierarchy < n)%nat)
      (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall x i u, INR n0 < x -> (i < k)%nat -> INR (r (b i * x)) ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
      (hm0 : 0 < m0) (hbase : forall n, (1 <= n)%nat -> (n <= n0)%nat -> prod (m0 ≤ T n) (T n ≤ M0))
      (hrec : forall n, (n0 < n)%nat
      -> T n = sum_range (fun i => a i * T (r (b i * INR n))) k + g (INR n))
      : big_theta T (fun n => ab_bound p G (INR n)).
  Proof.
    destruct (range_bounds k b hb0) as [mb [Mb [[hmb _] hrb]]].
    destruct (range_bounds k (fun i => 1 - b i)
                (fun i hi => (ltac:(pose proof (hb1 i hi); linarith) : 0 < 1 - b i)))
      as [mc [Mc [[hmc _] hrc]]].
    assert (h2b : 0 < 2 / mb) by exact (Rdiv_pos _ _ Rlt_0_2 hmb).
    assert (h2c : 0 < 2 / mc) by exact (Rdiv_pos _ _ Rlt_0_2 hmc).
    pose proof (INR_nonneg n0).
    refine (Trunc_rec _ (archimedes (2 / mb + 2 / mc + INR n0 + 2))). intros [N hN].
    assert (hN0 : INR n0 < INR N) by linarith.
    pose proof (INR_lt_inv _ _ hN0) as hn0N.
    assert (hn0N' : (n0 <= N)%nat) by exact (leq_trans (leq_succ_r (leq_refl _)) hn0N).
    assert (hN1 : 1 < INR N) by linarith.
    (* Past [N], the arguments lie in [(1, x - 1)]. *)
    assert (harg : forall x i, INR N < x -> (i < k)%nat
      -> prod (1 < INR (r (b i * x))) (INR (r (b i * x)) < x - 1)).
    { intros x i hx hi.
      destruct (hrb i hi) as [r1 _]. destruct (hrc i hi) as [r2 _].
      assert (q1 : 2 < mb * x).
      { refine (Rle_lt_trans _ (mb * (2 / mb)) _ (Rle_of_eq _ _ _) _).
        - cfield_lra.
        - refine (Rmult_lt_compat_l _ _ _ hmb _). linarith. }
      assert (q2 : 2 < mc * x).
      { refine (Rle_lt_trans _ (mc * (2 / mc)) _ (Rle_of_eq _ _ _) _).
        - cfield_lra.
        - refine (Rmult_lt_compat_l _ _ _ hmc _). linarith. }
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ x) r1) as q3.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ x) r2) as q4.
      destruct (hr (b i * x) ltac:(linarith)) as [s1 s2].
      assert (e : (1 - b i) * x = x - b i * x) by cring_paths.
      split; linarith. }
    assert (hN1' : 1 ≤ INR N) by linarith.
    refine (Trunc_rec _ (ab_g_bounded p g (INR N) (hint (INR N) hN1'))).
    intros [Mg hMg].
    assert (hge1 : forall n, (n0 < n)%nat -> 1 ≤ INR n).
    { intros n hn. pose proof (INR_le _ _ hn) as q. cbn [INR] in q. linarith. }
    destruct (nat_recurrence_bounded k a (fun i n => r (b i * INR n)) (fun n => g (INR n)) T
                n0 N m0 M0 Mg ha (ab_sum_a_pos k a b p ha hp)
                (fun n hn => hg0 _ (hge1 n hn))
                (fun n hn hnN => hMg _ (hge1 n hn) (INR_le _ _ hnN))
                hm0 hbase hy hrec N)
      as [m [M [hm hTb]]].
    pose (Tt := ab_extend k a b g T r N).
    pose (h := fun i x => INR (r (b i * x)) - b i * x).
    assert (hbx : forall i x, b i * x + h i x = INR (r (b i * x)))
      by (intros; unfold h; cring_paths).
    assert (hTr : forall x, INR N < x
      -> Tt x = sum_range (fun i => a i * Tt (b i * x + h i x)) k + g x).
    { intros x hx. unfold Tt at 1, ab_extend.
      destruct (Rle_lt_dec x (INR N)) as [l | _]; [destruct (Rlt_not_le _ _ hx l) |].
      refine (ap (fun s => s + g x) (fold_range_ext _ _ _ _ k (fun i hi => _))).
      refine (ap (mult (a i)) (ap Tt (hbx i x) @ (ab_extend_INR k a b g T r n0 hrec) N _ hn0N' _)^).
      refine (INR_lt_inv 0 _ _). cbn [INR]. pose proof (fst (harg x i hx hi)). linarith. }
    assert (hyR : forall x i, INR N < x -> (i < k)%nat
      -> prod (1 ≤ b i * x + h i x) (b i * x + h i x ≤ x - 1)).
    { intros x i hx hi. rewrite hbx. destruct (harg x i hx hi). split; linarith. }
    assert (hhR : forall x i, INR N ≤ x -> (i < k)%nat
      -> Rabs (h i x) ≤ x * Rpower (ln x) (- (1 + 1))).
    { intros x i hx hi. refine (Rle_trans _ 1 _ _ (one_le_ln_sq x ltac:(linarith))).
      assert (hx0 : 0 < x) by linarith.
      destruct (hr (b i * x) (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (hb0 i hi) hx0)))
        as [s1 s2].
      unfold h. apply Rabs_le; linarith. }
    assert (hgR : forall x i u, INR N < x -> (i < k)%nat -> b i * x + h i x ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x)).
    { intros x i u hx hi h1 h2. refine (hg x i u _ hi _ h2).
      - linarith.
      - rewrite <- hbx. exact h1. }
    assert (hbR : forall x, 1 ≤ x -> x ≤ INR N -> prod (m ≤ Tt x) (Tt x ≤ M)).
    { intros x h1 h2. unfold Tt. rewrite (ab_extend_low k a b g T r N x h2).
      refine (hTb _ _ (ceil_nat_least _ _ h2) (ceil_nat_least _ _ h2)).
      refine (INR_lt_inv 0 _ _). cbn [INR]. pose proof (ceil_nat_ge x). linarith. }
    destruct (leighton_theorem2 k a b h p 1 g Tt G (INR N) c1 c2 m M ha hb0 hb1 hp hg0 hint hG
                hN1' hyR Rlt_0_1 hhR hc1 hc2 hgR hm hbR hTr) as [o1 o2].
    assert (e : forall n, (1 <= n)%nat -> Tt (INR n) = T n)
      by exact (fun n hn => (ab_extend_INR k a b g T r n0 hrec) N n hn0N' hn).
    refine (big_o_trans _ _ _ (big_o_intro _ _ 1 1 (fun n hn => _)) o1,
            big_o_trans _ _ _ o2 (big_o_intro _ _ 1 1 (fun n hn => _))).
    - rewrite (e n hn), Rmult_1_l. exact (Rle_refl _).
    - rewrite (e n hn), Rmult_1_l. exact (Rle_refl _).
  Qed.
End Rounded.

(** * 2. Ceilings and floors *)

Section Ceiling.

  (** [T n = Σ a i T ⌈b i n⌉ + g n]: Leighton's ceilings, p. 6. *)
  Theorem akra_bazzi_ceil `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g G : R -> R) (T : nat -> R) (n0 : nat) (c1 c2 m0 M0 : R)
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hb1 : forall i, (i < k)%nat -> b i < 1) (hp : ab_sum k a b p = 1)
      (hg0 : forall x, 1 ≤ x -> 0 ≤ g x)
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hy : forall n i, (n0 < n)%nat -> (i < k)%nat
      -> prod (1 <= ceil_nat (b i * INR n)%hierarchy)%nat
              (ceil_nat (b i * INR n)%hierarchy < n)%nat)
      (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall x i u, INR n0 < x -> (i < k)%nat -> INR (ceil_nat (b i * x)) ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
      (hm0 : 0 < m0) (hbase : forall n, (1 <= n)%nat -> (n <= n0)%nat -> prod (m0 ≤ T n) (T n ≤ M0))
      (hrec : forall n, (n0 < n)%nat
      -> T n = sum_range (fun i => a i * T (ceil_nat (b i * INR n))) k + g (INR n))
      : big_theta T (fun n => ab_bound p G (INR n)).
  Proof.
    exact (akra_bazzi_rounded k a b p g G T ceil_nat n0 c1 c2 m0 M0 ceil_nat_near
             ha hb0 hb1 hp hg0 hint hG hy hc1 hc2 hg hm0 hbase hrec).
  Qed.
End Ceiling.

Section Floor.

  (** [T n = Σ a i T ⌊b i n⌋ + g n]. *)
  Theorem akra_bazzi_floor `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a b : nat -> R) (p : R) (g G : R -> R) (T : nat -> R) (n0 : nat) (c1 c2 m0 M0 : R)
      (ha : forall i, (i < k)%nat -> 0 < a i) (hb0 : forall i, (i < k)%nat -> 0 < b i)
      (hb1 : forall i, (i < k)%nat -> b i < 1) (hp : ab_sum k a b p = 1)
      (hg0 : forall x, 1 ≤ x -> 0 ≤ g x)
      (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
      (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
      (hy : forall n i, (n0 < n)%nat -> (i < k)%nat
      -> prod (1 <= floor_nat (b i * INR n)%hierarchy)%nat
              (floor_nat (b i * INR n)%hierarchy < n)%nat)
      (hc1 : 0 < c1) (hc2 : 0 < c2)
      (hg : forall x i u, INR n0 < x -> (i < k)%nat -> INR (floor_nat (b i * x)) ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
      (hm0 : 0 < m0) (hbase : forall n, (1 <= n)%nat -> (n <= n0)%nat -> prod (m0 ≤ T n) (T n ≤ M0))
      (hrec : forall n, (n0 < n)%nat
      -> T n = sum_range (fun i => a i * T (floor_nat (b i * INR n))) k + g (INR n))
      : big_theta T (fun n => ab_bound p G (INR n)).
  Proof.
    exact (akra_bazzi_rounded k a b p g G T floor_nat n0 c1 c2 m0 M0 floor_nat_near
             ha hb0 hb1 hp hg0 hint hG hy hc1 hc2 hg hm0 hbase hrec).
  Qed.
End Floor.
