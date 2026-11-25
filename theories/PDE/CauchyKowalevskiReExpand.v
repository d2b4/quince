(** Higher-order Cauchy–Kowalevski: a solution re-expanded at a nearby initial point
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h2c2c)).
    Take a solution near [(p, 0)] whose unknowns are sums of bounded families, with data
    [ψ0] at [p], and let [ψ] at a nearby [ζ] expand the same data functions, with [F_i]
    expanded at the initial values at [(ζ, 0)]. Recentring the families at [(ζ, 0)]
    ([mps_recentre_cv]) gives families bounded uniformly ([mps_recentre_bound_const]);
    the derived data agree on the hyperplane ([mps_dmulti_sum_agree]), so the uniqueness
    of [ck_hi_unique_at] at [ζ] applies: near [(ζ, 0)] the solution is the sum of the
    coefficients [ck_hi_coef] for [ψ] and [f] at [ζ] ([ck_hi_reexpand]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11, the step from one point of [Ω] to its
    neighbours. Differences: those of [CauchyKowalevskiHigherAt]; the data are given as
    functions with bounded expansions at both points rather than as analytic on [Ω].

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Laws.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivIter.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.Analysis Require Import MultiRecentre.
From Quince.Analysis Require Import RealAnalytic.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiHigher.
From Quince.PDE Require Import CauchyKowalevskiHigherData.
From Quince.PDE Require Import CauchyKowalevskiHigherCoef.
From Quince.PDE Require Import CauchyKowalevskiHigherAt.
From Quince.PDE Require Import CauchyKowalevskiDerivAgree.
Local Open Scope hierarchy_scope.

(** * 1. Distances and recentred bounds *)

(** The triangle inequality for the distance [Σ_i |y_i - p_i|]. *)
Lemma sum_fin_abs_sub_tri `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (p z y : Fin n -> R)
  : sum_fin n (fun i => Rabs (y i - p i))
    ≤ sum_fin n (fun i => Rabs (z i - p i)) + sum_fin n (fun i => Rabs (y i - z i)).
Proof.
  pose proof (sum_fin_abs_plus_le n (fun i => z i - p i) (fun i => y i - z i)) as h.
  cbn beta in h.
  assert (e : (fun i => Rabs ((z i - p i) + (y i - z i))) = (fun i => Rabs (y i - p i)))
    by (apply path_forall; intro i; apply ap; cring_paths).
  rewrite e in h. exact h.
Qed.

(** The families recentred at [c] are bounded at one radius [s] by one constant [C],
    for every family bounded by [K] at [ρ]. *)
Lemma mps_recentre_bound_const `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (ρ K : R) (hρ : 0 < ρ) (c : Fin n -> R) (hc : sum_fin n (fun i => Rabs (c i)) < ρ)
  : {s : R & {C : R & ((0 < s) * (sum_fin n (fun i => Rabs (c i)) + s ≤ ρ)
     * (forall a, (forall α, Rabs (a α) * pow ρ (mdeg α) ≤ K) ->
        forall b, mps_recentre a c b -> forall β, Rabs (b β) * pow s (mdeg β) ≤ C))%type}}.
Proof.
  set (k := sum_fin n (fun i => Rabs (c i))) in *.
  set (s := (ρ - k) / (INR n + 1)).
  assert (hn : 0 < INR n + 1) by (pose proof (INR_nonneg n); linarith).
  assert (hs : 0 < s) by (apply Rdiv_pos; [linarith | exact hn]).
  assert (hse : INR n * s + s = ρ - k).
  { unfold s. cfield_paths. exact (Rlt_neq _ hn). }
  assert (hns : 0 ≤ INR n * s) by (apply Rmult_le_pos; [apply INR_nonneg | linarith]).
  assert (hs0 : 0 ≤ s) by linarith.
  pose proof (sum_fin_abs_shift_le n c (fun _ => s) (fun _ => hs0)) as h1.
  rewrite sum_fin_const, <- INR_of_nat in h1.
  change (sum_fin n (fun i => Rabs (c i))) with k in h1. clearbody k s.
  assert (hyr : sum_fin n (fun i => Rabs (Rabs (c i) + s)) < ρ) by linarith.
  exists s, (K * / (1 - sum_fin n (fun i => Rabs (Rabs (c i) + s)) / ρ)).
  refine (hs, _, _); [linarith |].
  intros a ha b hb β.
  pose proof (mps_recentre_bounded a ρ K hρ c ha (fun _ => s) (fun _ => hs0) hyr b hb β)
    as hB.
  rewrite mpow_const in hB. exact hB.
Qed.

(** * 2. Re-expanding a solution at [(ζ, 0)] *)

Section ReExpand.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ : forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M)
    (F : Fin m -> (Fin N -> R) -> R) (ζ : Fin n' -> R).

  Local Notation ζh := (ck_at_point ζ).
  Local Notation Ψ := (ck_hi_data ψ).
  Local Notation w0
    := (fun s => ck_arg ζh (fun a => Ψ (τ a) (fun _ => 0%nat))
                   (fun l a => mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat)) (σ s)).
  Local Notation A U P y
    := ((fun s => ck_arg y (fun a => U (τ a) y%function)
                    (fun l a => P (τ a) (inl l) y%function) (σ s)))%hierarchy.

  (** [F_i] has the expansion [f_i] at the initial values at [(ζ, 0)], and [ψ_(i,k)] at
      [ζ] expands the data function [φ_(i,k)]. *)
  Context (hF : forall i h, sum_fin N (fun s => Rabs (h s)) < r ->
             mps_sum (f i) h (F i (fun s => w0 s + h s)))
    (φ : Fin m -> nat -> (Fin n' -> R) -> R)
    (hφ : forall i k y, sum_fin n' (fun l => Rabs (y l - ζ l)) < r ->
       mps_sum (ψ i k) (fun l => y l - ζ l) (φ i k y)).

  (** The old point [p], whose data [ψ0] expand the same [φ_(i,k)]. *)
  Context (p : Fin n' -> R) (M0 r0 : R) (hM0 : 0 < M0) (hr0 : 0 < r0)
    (ψ0 : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ0 : forall i k β, Rabs (ψ0 i k β) * pow r0 (mdeg β) ≤ M0)
    (hφ0 : forall i k y, sum_fin n' (fun l => Rabs (y l - p l)) < r0 ->
       mps_sum (ψ0 i k) (fun l => y l - p l) (φ i k y)).

  Local Notation ph := (ck_at_point p).
  Local Notation Dp y := (sum_fin (S n') (fun j => Rabs (y j - ph j))).
  Local Notation Dζ y := (sum_fin (S n') (fun j => Rabs (y j - ζh j))).
  Local Notation k0 := (sum_fin n' (fun l => Rabs (ζ l - p l))).
  Local Notation c := (fun j => ζh j - ph j).

  (** A solution near [(p, 0)], its unknowns the sums of the families [w_x] bounded by
      [K] at [ρ], in the form of [cauchy_kowalevski_higher_at]. *)
  Context (w : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (ρ K : R) (hρ : 0 < ρ)
    (hwK : forall x α, Rabs (w x α) * pow ρ (mdeg α) ≤ K)
    (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU : forall x y, Dp y < ρ -> mps_sum (w x) (fun j => y j - ph j) (U x y))
    (hP : forall x j y, Dp y < ρ -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, Dp y < ρ -> y (inr tt) = 0 ->
       mps_sum (ck_hi_data ψ0 x) (fun l => y (inl l) - p l) (U x y))
    (h53 : forall i α' h y, Dp y < ρ -> P (i; (α'; (q i; h))) (inr tt) y = F i (A U P y))
    (h56 : forall i α' k h h' y, Dp y < ρ ->
       P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
    (hsp : forall i α' k (l : Fin n') h h' y, Dp y < ρ ->
       P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y).

  (** [ζ] is near [p]. *)
  Context (hp : k0 < Rmin ρ (mps_rad r0 Q)).

  Lemma ck_rx_k0 : sum_fin (S n') (fun j => Rabs (c j)) = k0.
  Proof.
    change (k0 + Rabs (0 - 0) = k0).
    exact (ap _ (ap Rabs (Rplus_opp_r 0) @ Rabs_R0) @ Rplus_0_r _).
  Qed.

  Lemma ck_rx_dist (y : Fin (S n') -> R) : Dp y ≤ k0 + Dζ y.
  Proof.
    pose proof (sum_fin_abs_sub_tri ph ζh y) as h. rewrite ck_rx_k0 in h. exact h.
  Qed.

  Lemma ck_rx_dist_inl (y : Fin (S n') -> R)
    : (sum_fin n' (fun l => Rabs (y (inl l) - ζ l)) ≤ Dζ y)
      * (sum_fin n' (fun l => Rabs (y (inl l) - p l)) ≤ k0 + Dζ y).
  Proof.
    assert (h1 : sum_fin n' (fun l => Rabs (y (inl l) - ζ l)) ≤ Dζ y).
    { change (sum_fin n' (fun l => Rabs (y (inl l) - ζ l))
              ≤ sum_fin n' (fun l => Rabs (y (inl l) - ζ l)) + Rabs (y (inr tt) - 0)).
      pose proof (Rabs_pos (y (inr tt) - 0)). linarith. }
    pose proof (sum_fin_abs_sub_tri p ζ (fun l => y (inl l))) as h2. cbn beta in h2.
    split; [exact h1 | linarith].
  Qed.

  (** The solution near [(ζ, 0)] is the sum of the recentred families. *)
  Lemma ck_rx_sum (t : R) (ht : k0 + t ≤ ρ) (x : ck_hi_ix n' q) (y : Fin (S n') -> R)
    (hy : Dζ y < t) (b : (Fin (S n') -> nat) -> R) (hb : mps_recentre (w x) c b)
    : mps_sum b (fun j => y j - ζh j) (U x y).
  Proof.
    pose proof (ck_rx_dist y) as e1.
    pose proof (sum_fin_abs_shift_le (S n') c (fun j => Rabs (y j - ζh j)) (fun j => Rabs_pos _))
      as e2.
    rewrite ck_rx_k0 in e2.
    refine (mps_recentre_sum (w x) ρ K hρ (hwK x) c (fun j => y j - ζh j) _ b hb (U x y) _).
    - cbn beta in e2 |- *. linarith.
    - assert (e : (fun j => c j + (y j - ζh j)) = (fun j => y j - ph j))
        by (apply path_forall; intro j; cring_paths).
      cbn beta in e |- *. rewrite e. exact (hU x y ltac:(linarith)).
  Qed.

  (** The data at [ζ]: on the hyperplane near [(ζ, 0)], [U_x] is the sum of [Ψ_x]. *)
  Lemma ck_rx_h0 (t : R) (ht1 : t ≤ mps_rad r Q) (ht2 : k0 + t ≤ mps_rad r0 Q)
    (ht3 : k0 + t ≤ ρ) (x : ck_hi_ix n' q) (y : Fin (S n') -> R) (hy : Dζ y < t)
    (hn : y (inr tt) = 0)
    : mps_sum (Ψ x) (fun l => y (inl l) - ζ l) (U x y).
  Proof.
    destruct x as [i [α' [k hk]]].
    pose proof (leq_trans (leq_trans (leq_add_r (mdeg α') k) hk) (hQ i)) as hα.
    destruct (ck_rx_dist_inl y) as [d1 d2]. pose proof (ck_rx_dist y) as d3.
    pose proof (mps_rad_le r hr hα) as e1. pose proof (mps_rad_le r0 hr0 hα) as e2.
    destruct (mps_cv (mps_dmulti α' (ψ i k)) (mps_rad r Q) (mps_bd r M Q) (mps_rad_pos r hr Q)
                (mps_dmulti_bound r M hr hM (ψ i k) (hψ i k) Q α' hα)
                (fun l => y (inl l) - ζ l) ltac:(cbn beta; linarith)) as [L hL].
    pose proof (h0 (i; (α'; (k; hk))) y ltac:(linarith) hn) as hL0.
    change (mps_sum (mps_dmulti α' (ψ0 i k)) (fun l => y (inl l) - p l)
              (U (i; (α'; (k; hk))) y)) in hL0.
    assert (hx : sum_fin n' (fun l => Rabs (y (inl l) - p l)) < mps_rad r0 (mdeg α'))
      by linarith.
    assert (hx' : sum_fin n' (fun l => Rabs (y (inl l) - ζ l)) < mps_rad r (mdeg α'))
      by linarith.
    pose proof (mps_dmulti_sum_agree (ψ0 i k) (ψ i k) r0 r M0 M hr0 hr hM0 hM (hψ0 i k)
                  (hψ i k) p ζ (φ i k) (hφ0 i k) (hφ i k) α' (fun l => y (inl l)) hx hx'
                  _ _ hL0 hL) as e.
    change (mps_sum (mps_dmulti α' (ψ i k)) (fun l => y (inl l) - ζ l)
              (U (i; (α'; (k; hk))) y)).
    rewrite e. exact hL.
  Qed.

  (** Recentred families bounded by [C] at a small enough [t] are the coefficients
      [ck_hi_coef] at [ζ], by [ck_hi_unique_at]. *)
  Lemma ck_rx_unique (t C : R) (ht : 0 < t) (ht1 : t ≤ mps_rad r Q)
    (ht2 : k0 + t ≤ mps_rad r0 Q) (ht3 : k0 + t ≤ ρ)
    (v : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R)
    (hvC : forall x α, Rabs (v x α) * pow t (mdeg α) ≤ C)
    (hv : forall x, mps_recentre (w x) c (v x)) (x : ck_hi_ix n' q)
    : v x = ck_hi_coef q τ σ f Ψ x.
  Proof.
    assert (hD : forall y, Dζ y < t -> Dp y < ρ)
      by (intros y hy; pose proof (ck_rx_dist y); linarith).
    exact (ck_hi_unique_at q Q hQ τ σ M r hM hr f hfM ψ hψ F ζ hF v C t ht hvC U P
             (fun x' y hy => ck_rx_sum t ht3 x' y hy _ (hv x'))
             (fun x' j y hy => hP x' j y (hD y hy)) (ck_rx_h0 t ht1 ht2 ht3)
             (fun i α' h y hy => h53 i α' h y (hD y hy))
             (fun i α' k h h' y hy => h56 i α' k h h' y (hD y hy))
             (fun i α' k l h h' y hy => hsp i α' k l h h' y (hD y hy)) x).
  Qed.

  (** The solution near [(p, 0)], re-expanded at [(ζ, 0)], has the coefficients
      [ck_hi_coef] for the data and right sides at [ζ]. *)
  Theorem ck_hi_reexpand
    : {t : R & ((0 < t) * (forall x y, Dζ y < t ->
         mps_sum (ck_hi_coef q τ σ f Ψ x) (fun j => y j - ζh j) (U x y)))%type}.
  Proof.
    pose proof (Rmin_l ρ (mps_rad r0 Q)) as m1. pose proof (Rmin_r ρ (mps_rad r0 Q)) as m2.
    assert (hc : sum_fin (S n') (fun j => Rabs (c j)) < ρ) by (rewrite ck_rx_k0; linarith).
    destruct (mps_recentre_bound_const ρ K hρ c hc) as [s [C [[hs hsρ] hb]]].
    rewrite ck_rx_k0 in hsρ.
    pose (v := fun x => (mps_recentre_cv (w x) ρ K hρ c (hwK x) hc).1).
    pose (hv := fun x => (mps_recentre_cv (w x) ρ K hρ c (hwK x) hc).2).
    pose proof (Rmin_l s (Rmin (mps_rad r Q) (mps_rad r0 Q - k0))) as t1.
    pose proof (Rmin_r s (Rmin (mps_rad r Q) (mps_rad r0 Q - k0))) as t2.
    pose proof (Rmin_l (mps_rad r Q) (mps_rad r0 Q - k0)) as t3.
    pose proof (Rmin_r (mps_rad r Q) (mps_rad r0 Q - k0)) as t4.
    set (t := Rmin s (Rmin (mps_rad r Q) (mps_rad r0 Q - k0))).
    change (Rmin s (Rmin (mps_rad r Q) (mps_rad r0 Q - k0))) with t in t1, t2.
    assert (ht : 0 < t).
    { apply Rmin_pos; [exact hs | apply Rmin_pos; [exact (mps_rad_pos r hr Q) | linarith]]. }
    assert (hvC : forall x α, Rabs (v x α) * pow t (mdeg α) ≤ C).
    { intros x α. refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) _)
                            (hb (w x) (hwK x) (v x) (hv x) α)).
      exact (pow_incr _ _ _ (Rlt_le_incl _ _ ht) t1). }
    exists t. refine (ht, fun x y hy => _).
    rewrite <- (ck_rx_unique t C ht ltac:(linarith) ltac:(linarith) ltac:(linarith) v hvC hv x).
    exact (ck_rx_sum t ltac:(linarith) x y hy _ (hv x)).
  Qed.

End ReExpand.
