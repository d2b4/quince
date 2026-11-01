(** Leighton's Theorem 2 as stated: the Akra–Bazzi theorem for
    [T x = Σ_{i<k} a i T (b i x + h i x) + g x] past [x₀], with
    [a i > 0], [0 < b i < 1], [Σ_{i<k} a i b i^p = 1], [g ≥ 0],
    [|h i x| ≤ x / ln^(1+ε) x] for [x ≥ x₀], and Leighton's condition 3,
    [c₁ g x ≤ g u ≤ c₂ g x] for [u ∈ [b i x + h i x, x]]. If [T] lies
    between positive constants on [[1, x₀]] and every argument lies in
    [[1, x - 1]] for [x > x₀], then with [G x = ∫₁ˣ g(u) / u^(p+1) du],
    [T (n) = Θ(n^p (1 + G n))] along the naturals.

    The proof assembles the two earlier steps. With
    [β = min (min b i / 2) (1/4)] and [β' = max (1 - min (1 - b i) / 2)
    (3/4)], [β < b i < β'], and [Complexity/AkraBazziCorrection] gives
    an [X ≥ x₀] past which [φ = ln^(-ε/2)] meets the conditions of
    [Complexity/AkraBazziPerturbed]; that file's theorem then runs from
    [x₁ = X] with the new threshold [x₀' = max (X / β) (1 / (1 - β'))].
    What remains is its base case, [T] between positive constants on
    [[X, x₀']]: [recurrence_bounded] carries the bounds from [[1, x₀]]
    to [[1, x₀ + n]] by induction on [n], since every argument lies in
    [[1, x - 1]], with [T x ≥ (Σ a i) m] and
    [T x ≤ (Σ a i) M + sup g]. [g] is bounded on [[1, x₀']] because
    [g(u) / u^(p+1)] is integrable there ([ab_g_bounded]), and
    [Σ a i > 0] because [Σ a i b i^p = 1] ([ab_sum_a_pos]).

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Section 3:
    Equation 2 and conditions 1-3, page 5, and Theorem 2, page 6, read
    in the rendered pages. Condition 1 refers to Section 2, whose [x₀]
    makes [T] well defined; for Equation 2 that is the hypothesis that
    every argument lies in [[1, x - 1]] past [x₀], which for [h i = 0]
    is [Complexity/AkraBazziTheorem1]'s [b i x₀ ≥ 1] and [(1 - b i) x₀ ≥ 1].
    Condition 4 is not a hypothesis: the notes choose [x₀] large enough
    for it, and here [Complexity/AkraBazziCorrection] finds such a
    threshold. Here [log] is [ln]; condition 3 is needed for [x > x₀]
    only; the integrability of [g(u) / u^(p+1)] on each [[1, x]] is a
    hypothesis, as in [Complexity/AkraBazzi]; and "[Θ(1)] on [[1, x₀]]"
    is the pair of constants [0 < m₀ ≤ T x ≤ M₀]. Indices run over
    [0, ..., k-1].

    Contents:
    1. [T] bounded on a compact
    2. [g] bounded on a compact
    3. The theorem

    Layer: Complexity.
    Dependencies: Complexity Asymptotic, AkraBazziExponent,
    LeightonLemma, AkraBazzi, AkraBazziPerturbed, AkraBazziCorrection;
    Analysis Ln, Rpower, Integral, DarbouxSums; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, MinMax, Abs; Hierarchy
    Operations, Notations, Ring, OrderedRing, RangeSum; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core; Stdlib Setoid, Morphisms,
    Ring, Field.

    License: MIT (this repository's LICENSE). *)

From Stdlib Require Import Setoid Morphisms Ring Field.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Rpower Integral DarbouxSums.
From Quince.Complexity Require Import Asymptotic AkraBazziExponent LeightonLemma AkraBazzi
  AkraBazziPerturbed AkraBazziCorrection.

Local Open Scope hierarchy_scope.

(** * 1. [T] bounded on a compact *)

Section Bounded.
  Context (k : nat) (a : nat -> R) (y : nat -> R -> R) (g T : R -> R) (x0 m0 M0 Mg Y : R)
    (ha : forall i, (i < k)%nat -> 0 < a i) (hA : 0 < sum_range a k)
    (hg0 : forall x, 1 ≤ x -> 0 ≤ g x) (hgY : forall x, 1 ≤ x -> x ≤ Y -> g x ≤ Mg)
    (hm0 : 0 < m0) (hbase : forall x, 1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
    (hy : forall x i, x0 < x -> (i < k)%nat -> prod (1 ≤ y i x) (y i x ≤ x - 1))
    (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (y i x)) k + g x).

  (** On [[1, x₀ + n] ∩ (-∞, Y]], [T] lies between positive constants. *)
  Lemma recurrence_bounded (n : nat)
    : {m : R & {M : R & prod (0 < m) (forall x, 1 ≤ x -> x ≤ x0 + INR n -> x ≤ Y
        -> prod (m ≤ T x) (T x ≤ M))}}.
  Proof.
    induction n as [|n [m [M [hm IH]]]].
    - exists m0, M0. refine (hm0, fun x h1 h2 _ => hbase x h1 _). cbn [INR] in h2. linarith.
    - exists (Rmin m (sum_range a k * m)), (Rmax M (sum_range a k * M + Mg)).
      refine (Rmin_case (fun t => 0 < t) _ _ hm (Rmult_lt_0_compat _ _ hA hm), _).
      intros x h1 h2 hY.
      destruct (Rle_lt_dec x (x0 + INR n)) as [l | l].
      + destruct (IH x h1 l hY) as [t1 t2].
        exact (Rle_trans _ _ _ (Rmin_l _ _) t1, Rle_trans _ _ _ t2 (Rmax_l _ _)).
      + pose proof (INR_nonneg n). cbn [INR] in h2.
        assert (hx : x0 < x) by linarith.
        assert (term : forall i, (i < k)%nat
          -> prod (a i * m ≤ a i * T (y i x)) (a i * T (y i x) ≤ a i * M)).
        { intros i hi. destruct (hy x i hx hi) as [r1 r2].
          destruct (IH (y i x) r1 ltac:(linarith) ltac:(linarith)) as [t1 t2].
          exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) t1,
                 Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) t2). }
        pose proof (sum_range_le _ _ k (fun i hi => fst (term i hi))) as s1.
        pose proof (sum_range_le _ _ k (fun i hi => snd (term i hi))) as s2.
        rewrite <- sum_range_mult_r in s1, s2.
        pose proof (hg0 x h1). pose proof (hgY x h1 hY).
        rewrite (hrec x hx).
        split.
        * refine (Rle_trans _ _ _ (Rmin_r _ _) _). linarith.
        * refine (Rle_trans _ _ _ _ (Rmax_r _ _)). linarith.
  Qed.
End Bounded.

(** [Σ_{i<k} a i b i^p = 1] with every [a i > 0] forces [Σ_{i<k} a i > 0]. *)
Lemma ab_sum_a_pos (k : nat) (a b : nat -> R) (p : R) (ha : forall i, (i < k)%nat -> 0 < a i)
  (hp : ab_sum k a b p = 1) : 0 < sum_range a k.
Proof.
  destruct (range_bounds k (fun i => Rpower (b i) p) (fun i _ => Rpower_pos (b i) p))
    as [m [M [[hm hM] hr]]].
  assert (term : forall i, (i < k)%nat -> a i * Rpower (b i) p ≤ a i * M)
    by (intros i hi; exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) (snd (hr i hi)))).
  pose proof (sum_range_le _ _ k term) as s. rewrite <- sum_range_mult_r in s.
  change (ab_sum k a b p ≤ sum_range a k * M) in s. rewrite hp in s.
  destruct (Rle_lt_dec (sum_range a k) 0) as [l | l]; [| exact l].
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hM) l) as s'.
  rewrite semiring_absorb_l in s'. linarith.
Qed.

(** * 2. [g] bounded on a compact *)

(** An integrable [g(u) / u^(p+1)] on [[1, Y]] bounds [g] there. *)
Lemma ab_g_bounded (p : R) (g : R -> R) (Y : R)
  (pr : Riemann_integrable (ab_integrand g p) 1 Y)
  : merely {Mg : R & forall x, 1 ≤ x -> x ≤ Y -> g x ≤ Mg}.
Proof.
  refine (Trunc_rec _ (pr 1 Rlt_0_1)). intros [s [S [[_ hS] _]]].
  destruct (upper_sum_bound _ _ _ _ hS) as [M hM].
  refine (tr (Rmax 0 M * Rmax 1 (Rpower Y (p + 1)); fun x h1 h2 => _)).
  pose proof (hM x h1 h2) as hF. unfold ab_integrand in hF.
  destruct (Rpower_between x Y (p + 1) h1 h2) as [_ hP].
  pose proof (Rpower_pos x (p + 1)) as hX.
  pose proof (Rmax_l 0 M) as m0. pose proof (Rmax_r 0 M) as m1.
  assert (e : g x = g x / Rpower x (p + 1) * Rpower x (p + 1)) by field_lra.
  rewrite e.
  refine (Rle_trans _ (Rmax 0 M * Rpower x (p + 1)) _ _ _).
  - exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hX) (Rle_trans _ _ _ hF m1)).
  - exact (Rmult_le_compat_l _ _ _ m0 hP).
Qed.

(** * 3. The theorem *)

Section Theorem2.
  Context (k : nat) (a b : nat -> R) (h : nat -> R -> R) (p eps : R) (g T G : R -> R)
    (x0 c1 c2 m0 M0 : R)
    (ha : forall i, (i < k)%nat -> 0 < a i)
    (hb0 : forall i, (i < k)%nat -> 0 < b i) (hb1 : forall i, (i < k)%nat -> b i < 1)
    (hp : ab_sum k a b p = 1)
    (hg0 : forall x, 1 ≤ x -> 0 ≤ g x)
    (hint : forall x, 1 ≤ x -> Riemann_integrable (ab_integrand g p) 1 x)
    (hG : forall x (h : Riemann_integrable (ab_integrand g p) 1 x),
      G x = RiemannInt _ 1 x h)
    (hx0 : 1 ≤ x0)
    (hy : forall x i, x0 < x -> (i < k)%nat
      -> prod (1 ≤ b i * x + h i x) (b i * x + h i x ≤ x - 1))
    (heps : 0 < eps)
    (hh : forall x i, x0 ≤ x -> (i < k)%nat -> Rabs (h i x) ≤ x * Rpower (ln x) (- (1 + eps)))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hg : forall x i u, x0 < x -> (i < k)%nat -> b i * x + h i x ≤ u -> u ≤ x
      -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x))
    (hm0 : 0 < m0) (hbase : forall x, 1 ≤ x -> x ≤ x0 -> prod (m0 ≤ T x) (T x ≤ M0))
    (hrec : forall x, x0 < x -> T x = sum_range (fun i => a i * T (b i * x + h i x)) k + g x).

  (** Leighton's Theorem 2. *)
  Theorem leighton_theorem2
    : big_theta (fun n => T (INR n)) (fun n => ab_bound p G (INR n)).
  Proof.
    destruct (range_bounds k b hb0) as [mb [Mb [[hmb _] hrb]]].
    destruct (range_bounds k (fun i => 1 - b i)
                (fun i hi => (ltac:(pose proof (hb1 i hi); linarith) : 0 < 1 - b i)))
      as [mc [Mc [[hmc _] hrc]]].
    pose (beta := Rmin (mb / 2) (1 / 4)).
    pose (beta' := Rmax (1 - mc / 2) (3 / 4)).
    assert (hbeta : 0 < beta)
      by exact (Rmin_case (fun t => 0 < t) _ _ (ltac:(linarith) : 0 < mb / 2)
                  (ltac:(linarith) : 0 < 1 / 4)).
    assert (hbeta' : beta' < 1)
      by exact (Rmax_case (fun t => t < 1) _ _ (ltac:(linarith) : 1 - mc / 2 < 1)
                  (ltac:(linarith) : 3 / 4 < 1)).
    pose proof (Rmin_r (mb / 2) (1 / 4)) as e1. pose proof (Rmax_r (1 - mc / 2) (3 / 4)) as e2.
    assert (hbb : beta < beta') by (change (Rmin (mb / 2) (1 / 4) < Rmax (1 - mc / 2) (3 / 4));
                                    linarith).
    assert (hb : forall i, (i < k)%nat -> prod (beta < b i) (b i < beta')).
    { intros i hi. pose proof (fst (hrb i hi)). pose proof (fst (hrc i hi)).
      pose proof (Rmin_l (mb / 2) (1 / 4)). pose proof (Rmax_l (1 - mc / 2) (3 / 4)).
      change (prod (Rmin (mb / 2) (1 / 4) < b i) (b i < Rmax (1 - mc / 2) (3 / 4))).
      split; linarith. }
    destruct (ab_phi_conditions k b h p eps beta beta' x0 heps hbeta hbeta' hbb hb hh)
      as [X [hXx0 hX]].
    pose (x0' := Rmax (X / beta) (1 / (1 - beta'))).
    assert (hX1 : 1 ≤ X) by linarith.
    assert (hx1b : X ≤ beta * x0').
    { refine (Rle_trans _ (beta * (X / beta)) _ (Rle_of_eq _ _ _) _).
      - field_lra.
      - exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hbeta) (Rmax_l _ _)). }
    assert (hx01 : 1 ≤ (1 - beta') * x0').
    { refine (Rle_trans _ ((1 - beta') * (1 / (1 - beta'))) _ (Rle_of_eq _ _ _) _).
      - assert (0 < 1 - beta') by linarith. field_lra.
      - exact (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - beta') (Rmax_r _ _)). }
    assert (hXx0' : X ≤ x0').
    { assert (hpos : 0 ≤ x0').
      { refine (Rle_trans _ _ _ _ (Rmax_l _ _)).
        exact (Rlt_le_incl _ _ (Rdiv_pos _ _ (ltac:(linarith) : 0 < X) hbeta)). }
      pose proof (Rmult_le_compat_r _ _ _ hpos
                    (ltac:(linarith) : beta ≤ 1)) as q.
      rewrite Rmult_1_l in q. linarith. }
    refine (Trunc_rec _ (Axioms.archimedes (x0' - x0))). intros [n hn].
    assert (h1x0' : 1 ≤ x0') by linarith.
    refine (Trunc_rec _ (ab_g_bounded p g x0' (hint x0' h1x0'))). intros [Mg hMg].
    destruct (recurrence_bounded k a (fun i x => b i * x + h i x) g T x0 m0 M0 Mg x0'
                ha (ab_sum_a_pos k a b p ha hp) hg0 hMg hm0 hbase hy hrec n)
      as [m [M [hm hTb]]].
    refine (akra_bazzi_perturbed_theta k a b h p g T G (ab_phi eps) x0' X beta beta'
              c1 c2 m M ha hp hg0 hc1 hc2 hbeta (Rlt_le_incl _ _ hbb) hbeta'
              (fun x i u hx hi => hg x i u ltac:(linarith) hi) hint hG hX1 hx1b hx01
              (fun x i hx hi => fst (snd (hX x ltac:(linarith)) i hi))
              (fun x hx => fst (hX x hx))
              (fun x i hx hi => fst (snd (snd (hX x ltac:(linarith)) i hi)))
              (fun x i hx hi => snd (snd (snd (hX x ltac:(linarith)) i hi)))
              hm (fun x h1 h2 => hTb x ltac:(linarith) ltac:(linarith) h2)
              (fun x hx => hrec x ltac:(linarith))).
  Qed.
End Theorem2.
