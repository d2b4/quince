(** Lower bounds for integrals over cells. On a cell of width [8d]
    where [g] is affine and [T] is at most [1/4] on the outer eighths
    and at least [3/4] on the middle quarter, [∫ |g - T| ≥ d/4]
    ([cell_bound]): if [g ≤ 1/2] at both ends of the middle quarter it
    is [≤ 1/2] on all of it; otherwise [g ≥ 1/2] at one end of the cell
    and on the eighth there. Of [2ᵏ] cells, at least [2ᵏ - length l]
    have no point of [l] inside, and if each such cell carries [κ] of a
    nonnegative integral, the whole carries [(2ᵏ - length l) κ]
    ([cells_integral], by the bisection of
    DeepLearning/DepthSeparation's [knots_miss_cell]).

    Original, written for the [L¹] form of depth separation
    (DeepLearning/DepthSeparationL1), on the outline of Telgarsky,
    *Deep learning theory lecture notes*, version 2021-10-27
    v0.0-e7150f2d, proof of Theorem 5.1, p. 38, which counts the
    triangles of the hard function along each affine piece of the
    network; here the cells free of knots are counted instead.

    Contents:
    1. The bound on one cell
    2. Counting the cells

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Positivity Abs Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import DarbouxSums Integral IntegralAdditive.
From Quince.DeepLearning Require Import PiecewiseLinear DepthSeparation.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The bound on one cell *)

Lemma RiemannInt_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b m : R) (pf : Riemann_integrable f a b)
  (hm : forall y, a ≤ y -> y ≤ b -> m ≤ f y) : m * (b - a) ≤ RiemannInt f a b pf.
Proof. exact (fst (RiemannInt_is_integral f a b pf) _ (lower_sum_one f a b m (integrable_le f a b pf) hm)). Qed.

(** A nonnegative integrand at least [c] on [[p, q]] has integral at
    least [c (q - p)]. *)
Lemma RiemannInt_sub_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a p q b c : R) (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
  (h0 : forall t, a ≤ t -> t ≤ b -> 0 ≤ f t) (hc : forall t, p ≤ t -> t ≤ q -> c ≤ f t)
  (pr : Riemann_integrable f a b)
  : c * (q - p) ≤ RiemannInt f a b pr.
Proof.
  pose proof (Rle_trans _ _ _ hap hpq) as haq.
  pose (pr_aq := Riemann_integrable_sub_l f a b q haq hqb pr).
  pose (pr_qb := Riemann_integrable_sub_r f a b q haq hqb pr).
  pose (pr_ap := Riemann_integrable_sub_l f a q p hap hpq pr_aq).
  pose (pr_pq := Riemann_integrable_sub_r f a q p hap hpq pr_aq).
  rewrite <- (RiemannInt_Chasles f a q b pr_aq pr_qb pr),
    <- (RiemannInt_Chasles f a p q pr_ap pr_pq pr_aq).
  pose proof (RiemannInt_lower f a p 0 pr_ap
    (fun t h1 h2 => h0 t h1 (Rle_trans _ _ _ h2 (Rle_trans _ _ _ hpq hqb)))) as i1.
  pose proof (RiemannInt_lower f p q c pr_pq hc) as i2.
  pose proof (RiemannInt_lower f q b 0 pr_qb (fun t h1 h2 => h0 t (Rle_trans _ _ _ haq h1) h2)) as i3.
  assert (e1 : 0 * (p - a) = 0) by cring_paths. assert (e3 : 0 * (b - q) = 0) by cring_paths.
  rewrite e1 in i1. rewrite e3 in i3. linarith.
Qed.

(** On [[p, q]], an affine [g] lies between its values at the ends. *)
Lemma chord_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (p t q m : R) (hpt : p ≤ t) (htq : t ≤ q)
  (hc : (q - p) * g t = (q - t) * g p + (t - p) * g q) (hp : g p ≤ m) (hq : g q ≤ m)
  : g t ≤ m.
Proof.
  destruct (Rle_lt_dec q p) as [hqp | hpq].
  { assert (e : p = t) by (apply Rle_antisym; linarith). destruct e. exact hp. }
  assert (hpos : 0 < q - p) by linarith.
  apply (Rmult_le_reg_r _ _ (q - p) hpos).
  pose proof (Rmult_le_compat_l (q - t) _ _ ltac:(linarith) hp).
  pose proof (Rmult_le_compat_l (t - p) _ _ ltac:(linarith) hq).
  assert (e1 : g t * (q - p) = (q - p) * g t) by cring_paths.
  assert (e2 : m * (q - p) = (q - t) * m + (t - p) * m) by cring_paths.
  rewrite e1, e2, hc. linarith.
Qed.

Lemma chord_ge `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (p t q m : R) (hpt : p ≤ t) (htq : t ≤ q)
  (hc : (q - p) * g t = (q - t) * g p + (t - p) * g q) (hp : m ≤ g p) (hq : m ≤ g q)
  : m ≤ g t.
Proof.
  destruct (Rle_lt_dec q p) as [hqp | hpq].
  { assert (e : p = t) by (apply Rle_antisym; linarith). destruct e. exact hp. }
  assert (hpos : 0 < q - p) by linarith.
  apply (Rmult_le_reg_r _ _ (q - p) hpos).
  pose proof (Rmult_le_compat_l (q - t) _ _ ltac:(linarith) hp).
  pose proof (Rmult_le_compat_l (t - p) _ _ ltac:(linarith) hq).
  assert (e1 : g t * (q - p) = (q - p) * g t) by cring_paths.
  assert (e2 : m * (q - p) = (q - t) * m + (t - p) * m) by cring_paths.
  rewrite e1, e2, hc. linarith.
Qed.

(** An affine [g] on a cell [[x, x + 8d]] where [T] is at most [1/4]
    on the first and last eighths and at least [3/4] on the middle
    quarter: [∫ |g - T| ≥ d/4]. If [g ≤ 1/2] at both ends of the middle
    quarter, it is [≤ 1/2] on all of it. Otherwise [g > 1/2] at some
    point there, so [g ≥ 1/2] at the left or the right end of the cell,
    and then on the eighth between that end and the point. *)
Lemma cell_bound `{lem : ExcludedMiddle} `{ua : Univalence} (g T : R -> R) (x d : R) (hd : 0 < d)
  (hg : forall p t q, x ≤ p -> p ≤ t -> t ≤ q -> q ≤ x + 8 * d
        -> (q - p) * g t = (q - t) * g p + (t - p) * g q)
  (hT1 : forall t, x ≤ t -> t ≤ x + d -> T t ≤ / (2 * 2))
  (hT2 : forall t, x + 3 * d ≤ t -> t ≤ x + 5 * d -> / 2 + / (2 * 2) ≤ T t)
  (hT3 : forall t, x + 7 * d ≤ t -> t ≤ x + 8 * d -> T t ≤ / (2 * 2))
  (pr : Riemann_integrable (fun t => Rabs (g t - T t)) x (x + 8 * d))
  : d * / (2 * 2) ≤ RiemannInt _ x (x + 8 * d) pr.
Proof.
  set (u := / (2 * 2)) in *.
  assert (h4 : 0 < 2 * 2) by linarith.
  assert (hu : / 2 = u + u)
    by (unfold u; cfield_paths; repeat split; positivity).
  assert (hu0 : 0 < u) by (unfold u; apply Rinv_pos; linarith).
  rewrite hu in hT2.
  pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hd) (Rlt_le_incl _ _ hu0)) as hdu.
  set (y := x + 8 * d) in *.
  assert (h0 : forall t, x ≤ t -> t ≤ y -> 0 ≤ Rabs (g t - T t)) by (intros; apply Rabs_pos).
  assert (hhi : forall t, u + u ≤ g t -> T t ≤ u -> u ≤ Rabs (g t - T t)).
  { intros t h1 h2. pose proof (Rle_abs (g t - T t)). linarith. }
  assert (hlo : forall t, g t ≤ u + u -> u + u + u ≤ T t -> u ≤ Rabs (g t - T t)).
  { intros t h1 h2. rewrite Rabs_minus_sym. pose proof (Rle_abs (T t - g t)). linarith. }
  (* [g > 1/2] at a point [p0] of the middle six eighths *)
  assert (hend : forall p0, x + d ≤ p0 -> p0 ≤ x + 7 * d -> u + u < g p0
                 -> d * u ≤ RiemannInt _ x y pr).
  { intros p0 hp1 hp2 hgp.
    destruct (Rle_lt_dec (u + u) (g x)) as [hx | hx].
    - refine (Rle_trans _ _ _ _ (RiemannInt_sub_lower _ x x (x + d) y u (Rle_refl x) _ _ h0 _ pr));
        [apply Rle_of_eq; cring_paths | unfold y; linarith | unfold y; linarith |].
      intros t h1 h2. apply hhi; [| exact (hT1 t h1 h2)].
      refine (chord_ge g x t p0 _ h1 _ (hg x t p0 (Rle_refl x) h1 _ _) hx (Rlt_le_incl _ _ hgp));
        unfold y; linarith.
    - destruct (Rle_lt_dec (u + u) (g y)) as [hy | hy].
      + refine (Rle_trans _ _ _ _ (RiemannInt_sub_lower _ x (x + 7 * d) y y u _ _ (Rle_refl y) h0 _ pr));
          [apply Rle_of_eq; unfold y; cring_paths | linarith | unfold y; linarith |].
        intros t h1 h2. apply hhi; [| exact (hT3 t h1 h2)].
        refine (chord_ge g p0 t y _ _ h2 (hg p0 t y _ _ h2 (Rle_refl y)) (Rlt_le_incl _ _ hgp) hy);
          unfold y in *; linarith.
      + assert (c : g p0 ≤ u + u).
        { refine (chord_le g x p0 y _ _ _ (hg x p0 y (Rle_refl x) _ _ (Rle_refl y))
                    (Rlt_le_incl _ _ hx) (Rlt_le_incl _ _ hy)); unfold y; linarith. }
        assert (c' : Empty) by linarith. destruct c'. }
  destruct (Rle_lt_dec (g (x + 3 * d)) (u + u)) as [h1 | h1];
    [| apply (hend (x + 3 * d)); [linarith | linarith | exact h1]].
  destruct (Rle_lt_dec (g (x + 5 * d)) (u + u)) as [h2 | h2];
    [| apply (hend (x + 5 * d)); [linarith | linarith | exact h2]].
  refine (Rle_trans _ _ _ _ (RiemannInt_sub_lower _ x (x + 3 * d) (x + 5 * d) y u _ _ _ h0 _ pr));
    [| linarith | linarith | unfold y; linarith |].
  - assert (e : u * (x + 5 * d - (x + 3 * d)) = d * u + d * u) by cring_paths. rewrite e. linarith.
  - intros t ht1 ht2. apply hlo; [| exact (hT2 t ht1 ht2)].
    refine (chord_le g (x + 3 * d) t (x + 5 * d) _ ht1 ht2 (hg _ t _ _ ht1 ht2 _) h1 h2);
      unfold y; linarith.
Qed.

(** * 2. Counting the cells *)

(** Of [2ᵏ] cells of width [d] from [c], those without a knot of [l]
    number at least [2ᵏ - length l]; if each such cell carries [κ] of
    the integral of a nonnegative [f], the whole carries
    [(2ᵏ - length l) κ]. By bisection, as in [knots_miss_cell]. *)
Lemma cells_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (kap d : R) (hkap : 0 ≤ kap) (hd : 0 < d)
  (hf0 : forall t, 0 ≤ f t) (k : nat)
  : forall (c : R) (l : list R)
      (hcell : forall (j : nat) (x y : R), x = c + INR j * d -> y = x + d -> INR j + 1 ≤ pow 2 k
               -> knot_free l x y -> forall pr : Riemann_integrable f x y, kap ≤ RiemannInt f x y pr)
      (y : R) (ey : y = c + pow 2 k * d) (pr : Riemann_integrable f c y),
    (pow 2 k - INR (length l)) * kap ≤ RiemannInt f c y pr.
Proof.
  induction k as [|k IH]; intros c l hcell y ey pr.
  - change (pow 2 0) with (1 : R) in *.
    destruct l as [|t l].
    + assert (e : (1 - INR (length (nil : list R))) * kap = kap) by (cbn [length INR]; cring_paths).
      rewrite e. refine (hcell 0%nat c y _ _ _ (knot_free_nil _ _) pr).
      * cbn [INR]. cring_paths.
      * rewrite ey. cring_paths.
      * cbn [INR]. linarith.
    + pose proof (RiemannInt_lower f c y 0 pr (fun t _ _ => hf0 t)) as h.
      pose proof (Rmult_le_pos _ _ (INR_nonneg (length l)) hkap).
      assert (e : 0 * (y - c) = 0) by cring_paths. rewrite e in h.
      assert (e' : (1 - INR (length (t :: l))) * kap = - (INR (length l) * kap))
        by (cbn [length INR]; cring_paths).
      rewrite e'. linarith.
  - pose proof (pow_lt 2 k ltac:(linarith)) as hp.
    assert (hS : pow 2 (S k) = 2 * pow 2 k) by exact (pow_S 2 k).
    set (P := pow 2 k) in *.
    set (m := c + P * d).
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hp) (Rlt_le_incl _ _ hd)) as hPd.
    destruct (list_split_at m l) as [lL [lR [[[e hin] hL] hR]]].
    assert (hcm : c ≤ m) by (unfold m; linarith).
    assert (hmy : m ≤ y) by (rewrite ey, hS; unfold m; linarith).
    pose (pr1 := Riemann_integrable_sub_l f c y m hcm hmy pr).
    pose (pr2 := Riemann_integrable_sub_r f c y m hcm hmy pr).
    rewrite <- (RiemannInt_Chasles f c m y pr1 pr2 pr).
    (* the left half, with the knots below [m] *)
    assert (i1 : (P - INR (length lL)) * kap ≤ RiemannInt f c m pr1).
    { refine (IH c lL _ m idpath pr1). intros j x y' ex ey' hj kf pr'.
      refine (hcell j x y' ex ey' ltac:(rewrite hS; linarith) _ pr').
      intros t ht h1 h2. destruct (hin t ht) as [tL | tR]; [exact (kf t tL h1 h2)|].
      pose proof (hR t tR). pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hd) hj).
      unfold m in *. rewrite ey', ex in h2. linarith. }
    (* the right half, with the knots at or above [m] *)
    assert (i2 : (P - INR (length lR)) * kap ≤ RiemannInt f m y pr2).
    { refine (IH m lR _ y ltac:(rewrite ey, hS; unfold m; cring_paths) pr2).
      intros j x y' ex ey' hj kf pr'.
      refine (hcell (nat_add (nat_pow 2 k) j) x y' _ ey' _ _ pr').
      - rewrite ex, INR_add, (INR_nat_pow 2), INR_2. unfold m. fold P. cring_paths.
      - rewrite INR_add, (INR_nat_pow 2), INR_2, hS. fold P. linarith.
      - intros t ht h1 h2. destruct (hin t ht) as [tL | tR]; [| exact (kf t tR h1 h2)].
        pose proof (hL t tL). pose proof (Rmult_le_pos _ _ (INR_nonneg j) (Rlt_le_incl _ _ hd)).
        rewrite ex in h1. linarith. }
    rewrite hS. rewrite <- e, INR_add in *.
    assert (ee : (2 * P - (INR (length lL) + INR (length lR))) * kap
                 = (P - INR (length lL)) * kap + (P - INR (length lR)) * kap) by cring_paths.
    rewrite ee. linarith.
Qed.
