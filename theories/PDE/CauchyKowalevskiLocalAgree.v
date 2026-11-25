(** Higher-order Cauchy–Kowalevski: two local solutions agree where their diamonds meet
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h2c3a)).
    Take two solutions, near [(p, 0)] and near [(p', 0)], whose data expand the same
    functions, and at every point [ζ] of the hyperplane in both diamonds let the data and
    the right sides have expansions. A point [y] in both diamonds projects to [(ζ, 0)]
    with [ζ = y_inl], again in both; by [ck_hi_reexpand] both solutions are the sums of
    [ck_hi_coef] near [(ζ, 0)], so their difference, real analytic on the intersection of
    the diamonds ([real_analytic_at_of_sum]), vanishes near [(ζ, 0)], and by the identity
    theorem on that convex set ([analytic_identity_convex]) it vanishes at [y]
    ([ck_hi_local_agree]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11, the last paragraph of the proof: two local
    solutions agree where their neighbourhoods meet. Differences: the neighbourhoods are
    diamonds rather than balls, the point of [Ω × {0}] in both is the projection of [y],
    and the agreement on all of the intersection, which the source leaves to the reader,
    is by the identity theorem. The data and right sides are given by expansions at each
    point used, rather than as analytic functions.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import RealAnalytic.
From Quince.Analysis Require Import RealAnalyticCentre.
From Quince.Analysis Require Import AnalyticIdentity.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivIter.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.Analysis Require Import PartialIncrement.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiHigher.
From Quince.PDE Require Import CauchyKowalevskiHigherData.
From Quince.PDE Require Import CauchyKowalevskiHigherAt.
From Quince.PDE Require Import CauchyKowalevskiReExpand.
Local Open Scope hierarchy_scope.

(** * Two local solutions agree *)

Section LocalAgree.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (F : Fin m -> (Fin N -> R) -> R) (φ : Fin m -> nat -> (Fin n' -> R) -> R).

  Local Notation A U P y
    := ((fun s => ck_arg y (fun a => U (τ a) y%function)
                    (fun l a => P (τ a) (inl l) y%function) (σ s)))%hierarchy.
  (** The initial values at [(ζ, 0)] for the data [ψ]. *)
  Local Notation w0 ζ ψ
    := (fun s => ck_arg (ck_at_point ζ) (fun a => ck_hi_data ψ (τ a) (fun _ => 0%nat))
                   (fun l a => mps_deriv n' l (ck_hi_data ψ (τ a)) (fun _ => 0%nat)) (σ s)).
  Local Notation D c y := (sum_fin (S n') (fun j => Rabs (y j - ck_at_point c j))).
  Local Notation Dn c z := (sum_fin n' (fun l => Rabs (z l - c l))).

  (** At [ζ]: data [ψ] expanding [φ], and right sides [f] expanding [F] at the initial
      values at [(ζ, 0)], bounded by [M] at [r]. *)
  Local Notation DataAt ζ
    := (let c := ζ in
        {M : R & {r : R & {f : Fin m -> (Fin N -> nat) -> R &
        {ψ : Fin m -> nat -> (Fin n' -> nat) -> R &
         ((0 < M) * (0 < r) * (forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
          * (forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M)
          * (forall i k z, Dn c z < r -> mps_sum (ψ i k) (fun l => z l - c l) (φ i k z))
          * (forall i h, sum_fin N (fun s => Rabs (h s)) < r ->
               mps_sum (f i) h (F i (fun s => (w0 c ψ s + h s)%hierarchy))))%type}}}}).

  (** A solution near [(p, 0)], with data [ψ0] at [p] expanding [φ]. *)
  Context (p : Fin n' -> R) (M0 r0 : R) (hM0 : 0 < M0) (hr0 : 0 < r0)
    (ψ0 : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ0 : forall i k β, Rabs (ψ0 i k β) * pow r0 (mdeg β) ≤ M0)
    (hφ0 : forall i k z, Dn p z < r0 -> mps_sum (ψ0 i k) (fun l => z l - p l) (φ i k z))
    (w : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (ρ K : R) (hρ : 0 < ρ)
    (hwK : forall x α, Rabs (w x α) * pow ρ (mdeg α) ≤ K)
    (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU : forall x y, D p y < ρ -> mps_sum (w x) (fun j => y j - ck_at_point p j) (U x y))
    (hP : forall x j y, D p y < ρ -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, D p y < ρ -> y (inr tt) = 0 ->
       mps_sum (ck_hi_data ψ0 x) (fun l => y (inl l) - p l) (U x y))
    (h53 : forall i α' h y, D p y < ρ -> P (i; (α'; (q i; h))) (inr tt) y = F i (A U P y))
    (h56 : forall i α' k h h' y, D p y < ρ ->
       P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
    (hsp : forall i α' k (l : Fin n') h h' y, D p y < ρ ->
       P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y).

  (** A second solution near [(p', 0)], with data [ψ1] at [p'] expanding [φ]. *)
  Context (p' : Fin n' -> R) (M1 r1 : R) (hM1 : 0 < M1) (hr1 : 0 < r1)
    (ψ1 : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ1 : forall i k β, Rabs (ψ1 i k β) * pow r1 (mdeg β) ≤ M1)
    (hφ1 : forall i k z, Dn p' z < r1 -> mps_sum (ψ1 i k) (fun l => z l - p' l) (φ i k z))
    (w' : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (ρ' K' : R) (hρ' : 0 < ρ')
    (hwK' : forall x α, Rabs (w' x α) * pow ρ' (mdeg α) ≤ K')
    (U' : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P' : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU' : forall x y, D p' y < ρ' -> mps_sum (w' x) (fun j => y j - ck_at_point p' j) (U' x y))
    (hP' : forall x j y, D p' y < ρ' -> rpartial (U' x) y j (P' x j y))
    (h0' : forall x y, D p' y < ρ' -> y (inr tt) = 0 ->
       mps_sum (ck_hi_data ψ1 x) (fun l => y (inl l) - p' l) (U' x y))
    (h53' : forall i α' h y, D p' y < ρ' -> P' (i; (α'; (q i; h))) (inr tt) y = F i (A U' P' y))
    (h56' : forall i α' k h h' y, D p' y < ρ' ->
       P' (i; (α'; (k; h))) (inr tt) y = U' (i; (α'; (S k; h'))) y)
    (hsp' : forall i α' k (l : Fin n') h h' y, D p' y < ρ' ->
       P' (i; (α'; (k; h))) (inl l) y = U' (i; (minc l α'; (k; h'))) y).

  Local Notation ρ0 := (Rmin ρ (mps_rad r0 Q)).
  Local Notation ρ1 := (Rmin ρ' (mps_rad r1 Q)).

  (** At each point of the hyperplane in both diamonds, data and right sides expand. *)
  Context (hdat : forall ζ, Dn p ζ < ρ0 -> Dn p' ζ < ρ1 -> merely (DataAt ζ)).

  (** The projection [(y_inl, 0)] of [y] is no farther from [(c, 0)] than [y]. *)
  Lemma ck_la_proj (c : Fin n' -> R) (y : Fin (S n') -> R)
    : (Dn c (fun l => y (inl l)) ≤ D c y) * (D c (ck_at_point (fun l => y (inl l))) ≤ D c y).
  Proof.
    assert (h1 : Dn c (fun l => y (inl l)) ≤ D c y).
    { change (Dn c (fun l => y (inl l)) ≤ Dn c (fun l => y (inl l)) + Rabs (y (inr tt) - 0)).
      pose proof (Rabs_pos (y (inr tt) - 0)). linarith. }
    refine (h1, _).
    change (Dn c (fun l => y (inl l)) + Rabs (0 - 0) ≤ D c y).
    rewrite (ap Rabs (Rplus_opp_r 0) @ Rabs_R0). linarith.
  Qed.

  (** Near a point [(ζ, 0)] of both diamonds the two solutions agree. *)
  Lemma ck_la_near (ζ : Fin n' -> R) (hζ : Dn p ζ < ρ0) (hζ' : Dn p' ζ < ρ1) (d : DataAt ζ)
    : {t : R & ((0 < t) * (forall x y, D ζ y < t -> U x y = U' x y))%type}.
  Proof.
    destruct d as [M [r [f [ψ [[[[[hM hr] hfM] hψ] hφ] hF]]]]].
    destruct (ck_hi_reexpand q Q hQ τ σ M r hM hr f hfM ψ hψ F ζ hF φ hφ p M0 r0 hM0 hr0
                ψ0 hψ0 hφ0 w ρ K hρ hwK U P hU hP h0 h53 h56 hsp hζ) as [t0 [ht0 e0]].
    destruct (ck_hi_reexpand q Q hQ τ σ M r hM hr f hfM ψ hψ F ζ hF φ hφ p' M1 r1 hM1 hr1
                ψ1 hψ1 hφ1 w' ρ' K' hρ' hwK' U' P' hU' hP' h0' h53' h56' hsp' hζ')
      as [t1 [ht1 e1]].
    exists (Rmin t0 t1). refine (Rmin_pos _ _ ht0 ht1, fun x y hy => _).
    pose proof (Rmin_l t0 t1). pose proof (Rmin_r t0 t1).
    exact (infinite_sum_unique _ _ _ (e0 x y ltac:(linarith)) (e1 x y ltac:(linarith))).
  Qed.

  (** The intersection of the two diamonds holds every segment between its points. *)
  Lemma ck_la_convex (z1 z2 : Fin (S n') -> R)
    (c : prod (D p z1 < ρ0) (D p' z1 < ρ1)) (d : prod (D p z2 < ρ0) (D p' z2 < ρ1))
    (s : R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    : prod (D p (fun i => z1 i + s * (z2 i - z1 i)) < ρ0)
        (D p' (fun i => z1 i + s * (z2 i - z1 i)) < ρ1).
  Proof.
    destruct c as [c1 c2], d as [d1 d2].
    pose proof (sum_fin_abs_segment_le (ck_at_point p) z1 z2 s hs0 hs1) as e1.
    pose proof (sum_fin_abs_segment_le (ck_at_point p') z1 z2 s hs0 hs1) as e2.
    pose proof (Rmax_lub_lt _ _ _ c1 d1). pose proof (Rmax_lub_lt _ _ _ c2 d2).
    split; linarith.
  Qed.

  (** [U_x - U'_x] is real analytic on the intersection of the two diamonds. *)
  Lemma ck_la_analytic (x : ck_hi_ix n' q) (z : Fin (S n') -> R)
    (c : prod (D p z < ρ0) (D p' z < ρ1))
    : real_analytic_at (fun z => U x z + -1 * U' x z) z.
  Proof.
    destruct c as [c1 c2].
    pose proof (Rmin_l ρ (mps_rad r0 Q)). pose proof (Rmin_l ρ' (mps_rad r1 Q)).
    apply real_analytic_at_plus.
    - exact (real_analytic_at_of_sum (w x) ρ K hρ (hwK x) (U x) (ck_at_point p) (hU x) z
               ltac:(linarith)).
    - pose proof (real_analytic_at_of_sum (w' x) ρ' K' hρ' (hwK' x) (U' x) (ck_at_point p')
                    (hU' x) z ltac:(linarith)) as e.
      strip_truncations. destruct e as [a [s e]].
      exact (tr (_; (_; expansion_at_scal _ _ _ _ (-1) e))).
  Qed.

  (** Two local solutions agree on the intersection of their diamonds. *)
  Theorem ck_hi_local_agree (x : ck_hi_ix n' q) (y : Fin (S n') -> R)
    (hy : D p y < ρ0) (hy' : D p' y < ρ1)
    : U x y = U' x y.
  Proof.
    destruct (ck_la_proj p y) as [a1 a2]. destruct (ck_la_proj p' y) as [b1 b2].
    pose proof (Rle_lt_trans _ _ _ a1 hy) as k1. pose proof (Rle_lt_trans _ _ _ b1 hy') as k2.
    pose proof (hdat _ k1 k2) as d. strip_truncations.
    destruct (ck_la_near _ k1 k2 d) as [t [ht hz]].
    set (ζ := fun l => y (inl l)) in *.
    assert (hg : U x y + -1 * U' x y = 0).
    { refine (analytic_identity_convex (fun z => prod (D p z < ρ0) (D p' z < ρ1))
                (fun z1 z2 c d s => ck_la_convex z1 z2 c d s) _ (fun z => ck_la_analytic x z)
                (ck_at_point ζ) (Rle_lt_trans _ _ _ a2 hy, Rle_lt_trans _ _ _ b2 hy') t ht _
                y (hy, hy')).
      intros h hh.
      assert (e : (fun j => Rabs ((ck_at_point ζ j + h j) - ck_at_point ζ j))
                  = (fun j => Rabs (h j)))
        by (apply path_forall; intro j; apply ap; cring_paths).
      rewrite (hz x _ (transport (fun g => sum_fin (S n') g < t) e^ hh)). cring_paths. }
    refine ((_ : U x y = (U x y + -1 * U' x y) + U' x y) @ ap (fun v => v + U' x y) hg @ _);
      cring_paths.
  Qed.

End LocalAgree.
