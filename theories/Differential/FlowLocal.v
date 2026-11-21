(** The local flow and its Lipschitz estimate, Teschl's Theorem 2.9. Let [f] be continuous at
    the points of an open region [U ⊆ R × Rⁿ] and Lipschitz in [x] on every closed box inside
    [U] (Differential/PicardLocal). Around each [(t₀, x₀) ∈ U] there are [I = [t₀ - ε, t₀ + ε]]
    and [B = B̄_ρ(x₀)], constants [L], [M ≥ 0] and a map [φ] such that for [s ∈ I] and [x ∈ B]
    the curve [t ↦ φ(t, s, x)] solves [x' = f(t, x)], [x(s) = x], on [I] with its graph in [U],
    and for [t, s, t', s' ∈ I] and [x, y ∈ B]
    [‖φ(t, s, x) - φ(t', s', y)‖ ≤ ‖x - y‖ e^{L|t - s|} + (|t - t'| + |s - s'| e^{L|t - s'|}) M]
    ([flow_local]), which makes [φ] continuous on [I × I × B].

    A box [[t₀ - δ, t₀ + δ] × B̄_δ(x₀)] lies in [U], with [‖f‖ ≤ M] and [f] [L]-Lipschitz in
    [x] there. With [ρ = δ/2] and [ε = min {δ, δ/(4M)}], Differential/PicardBox gives for each
    [(s, x) ∈ I × B] a solution on [I] staying in [B̄_ρ(x)] ⊆ [B̄_δ(x₀)]; [φ] picks it, by
    excluded middle on [(s, x) ∈ I × B]. For the estimate, as on Teschl's p. 45,
    [φ(t, s, x) - φ(t', s', y)] is split at [φ(t, s, y)] and [φ(t, s', y)]: the first
    difference is (2.43) from [s] (Differential/DependenceTwoSided), the last is at most
    [M |t - t'|] (Differential/CurveNormBound), and the middle one is (2.43) from [s'], where
    [‖φ(s', s, y) - y‖ ≤ M |s - s'|].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
    the author's preliminary version of the AMS book (preface dated April 2012), Theorem 2.9
    and (2.44), pp. 44–45. Teschl's [L] and [M] are a supremum and a maximum (2.45) over a
    compact [V ⊂ U] containing [I × φ(I × I × B)]; here they are bounds on the box above,
    which contains it, and [L] is made positive. Teschl takes [I = [t₀ - ε/2, t₀ + ε/2]] and
    [B = B̄_{δ/2}(x₀)], for which his proof gives [φ(t, s, x)] only for [|t - s| ≤ ε/2]; here
    [ε] is chosen so that [φ] exists on all of [I × I × B]. The middle difference is
    estimated through (2.43) rather than Teschl's Gronwall step, with the same bound.
    Continuity of [φ] is not stated apart from the estimate.

    Contents:
    1. The estimate (2.44)
    2. The local flow
    3. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import PicardGlobal CurveNormBound PicardBox PicardLocal
  DependenceTwoSided.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section FlowLocal.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. The estimate (2.44) *)

  (** For curves [t ↦ φ(t, s, x)] that solve [x' = f(t, x)], [x(s) = x], on [[a, b]] from
      the initial points [P], with [‖f‖ ≤ M] and [f] [L]-Lipschitz along them, Teschl's
      (2.44), through [φ(t, s, y)] and [φ(t, s', y)]. *)
  Lemma flow_estimate (f : R -> V -> V) (a b : R) (phi : R -> R -> V -> V)
      (P : R -> V -> Type) (L M : R) (L0 : 0 < L)
      (hs : forall s x, P s x -> solves_ivp_on f a b s x (fun t => phi t s x))
      (hM : forall s x t, P s x -> a ≤ t -> t ≤ b -> nV (f t (phi t s x)) ≤ M)
      (hL : forall s x s' y t, P s x -> P s' y -> a ≤ t -> t ≤ b
            -> nV (f t (phi t s x) - f t (phi t s' y)) ≤ L * nV (phi t s x - phi t s' y))
      (t s t' s' : R) (x y : V) (a1 : a ≤ t) (a2 : t ≤ b) (b1 : a ≤ s) (b2 : s ≤ b)
      (c1 : a ≤ t') (c2 : t' ≤ b) (d1 : a ≤ s') (d2 : s' ≤ b)
      (px : P s x) (py : P s y) (py' : P s' y)
    : nV (phi t s x - phi t' s' y)
      ≤ nV (x - y) * exp (L * Rabs (t - s))
        + (Rabs (t - t') + Rabs (s - s') * exp (L * Rabs (t - s'))) * M.
  Proof.
    destruct (hs s x px) as [A0 dA]. destruct (hs s y py) as [B0 dB].
    destruct (hs s' y py') as [C0 dC].
    pose proof (dependence_two_sided f a b (fun u => phi u s x) (fun u => phi u s y) dA dB
                  L L0 (fun u => hL s x s y u px py) s b1 b2 t a1 a2) as k1.
    pose proof (dependence_two_sided f a b (fun u => phi u s y) (fun u => phi u s' y) dB dC
                  L L0 (fun u => hL s y s' y u py py') s' d1 d2 t a1 a2) as k3.
    pose proof (curve_norm_lipschitz (fun u => phi u s y) _ M a b dB
                  (fun u => hM s y u py) s s' b1 b2 d1 d2) as k4.
    pose proof (curve_norm_lipschitz (fun u => phi u s' y) _ M a b dC
                  (fun u => hM s' y u py') t' t c1 c2 a1 a2) as k2.
    cbn beta in k1, k2, k3, k4.
    rewrite A0, B0 in k1. rewrite C0 in k3. rewrite B0, Rabs_minus_sym in k4.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos (L * Rabs (t - s')))) k4) as k5.
    assert (e : phi t s x - phi t' s' y
                = (phi t s x - phi t s y)
                  + ((phi t s y - phi t s' y) + (phi t s' y - phi t' s' y))).
    { apply path_forall. intro i.
      change (phi t s x i + - phi t' s' y i
              = (phi t s x i + - phi t s y i)
                + ((phi t s y i + - phi t s' y i) + (phi t s' y i + - phi t' s' y i))).
      cring_paths. }
    rewrite e.
    pose proof (inner_norm_triangle dot (phi t s x - phi t s y)
                  ((phi t s y - phi t s' y) + (phi t s' y - phi t' s' y))) as w1.
    pose proof (inner_norm_triangle dot (phi t s y - phi t s' y) (phi t s' y - phi t' s' y)) as w2.
    assert (e2 : (Rabs (t - t') + Rabs (s - s') * exp (L * Rabs (t - s'))) * M
                 = M * Rabs (t - t') + M * Rabs (s - s') * exp (L * Rabs (t - s')))
      by cring_paths.
    rewrite e2. linarith.
  Qed.

  Context (U : R -> V -> Type) (oU : IsOpenRegion U) (f : R -> V -> V)
    (cf : forall t y, U t y -> IsContinuousFieldAt f t y) (lf : IsLocallyLipschitzField U f).

  (** * 2. The local flow *)

  (** Teschl's Theorem 2.9 with (2.44). *)
  Theorem flow_local (t0 : R) (x0 : V) (u0 : U t0 x0)
    : merely {eps : R & {rho : R & {L : R & {M : R & {phi : R -> R -> V -> V
        & (0 < eps) * (0 < rho) * (0 ≤ L) * (0 ≤ M)
          * (forall s x, Rabs (s - t0) ≤ eps -> nV (x - x0) ≤ rho
             -> solves_ivp_on f (t0 - eps) (t0 + eps) s x (fun t => phi t s x)
                * (forall t, t0 - eps ≤ t -> t ≤ t0 + eps -> U t (phi t s x)))
          * (forall t s x t' s' y, Rabs (t - t0) ≤ eps -> Rabs (s - t0) ≤ eps
             -> Rabs (t' - t0) ≤ eps -> Rabs (s' - t0) ≤ eps
             -> nV (x - x0) ≤ rho -> nV (y - x0) ≤ rho
             -> nV (phi t s x - phi t' s' y)
                ≤ nV (x - y) * exp (L * Rabs (t - s))
                  + (Rabs (t - t') + Rabs (s - s') * exp (L * Rabs (t - s'))) * M)}}}}}%type.
  Proof.
    refine (Trunc_rec _ (oU t0 x0 u0)). intros [r [pr hr]].
    refine (Trunc_rec _ (cf t0 x0 u0 1 Rlt_0_1)). intros [r1 [pr1 hr1]].
    pose proof (Rmin_l r r1) as m1. pose proof (Rmin_r r r1) as m2.
    pose proof (Rmin_glb_lt r r1 0 pr pr1) as m0.
    pose proof (Rhalf_lt_self _ m0) as m3. pose proof (Rdiv_pos _ 2 m0 Rlt_0_2) as m4.
    set (dl := Rmin r r1 / 2) in *.
    assert (inU : forall s z, t0 - dl ≤ s -> s ≤ t0 + dl -> nV (z - x0) ≤ dl -> U s z).
    { intros s z s1 s2 k. refine (hr s z (Rabs_le _ _ _ _) _); linarith. }
    refine (Trunc_rec _ (lf (t0 - dl) (t0 + dl) x0 dl inU)). intros [L [L0 hL]].
    pose proof (inner_norm_nonneg dot (f t0 x0)) as n0.
    assert (M0 : 0 < nV (f t0 x0) + 1) by linarith.
    set (M := nV (f t0 x0) + 1) in *.
    assert (hM : forall s z, t0 - dl ≤ s -> s ≤ t0 + dl -> nV (z - x0) ≤ dl -> nV (f s z) ≤ M).
    { intros s z s1 s2 k.
      assert (d1 : Rdist t0 s < r1).
      { unfold Rdist. refine (Rle_lt_trans _ _ _ (Rabs_le _ dl _ _) _); linarith. }
      assert (d2 : nV (x0 - z) < r1) by (rewrite norm_minus_sym; linarith).
      pose proof (hr1 s z d1 d2) as k1. rewrite norm_minus_sym in k1.
      assert (e : f s z = f t0 x0 + (f s z - f t0 x0)).
      { apply path_forall. intro i. change (f s z i = f t0 x0 i + (f s z i - f t0 x0 i)).
        cring_paths. }
      rewrite e. pose proof (inner_norm_triangle dot (f t0 x0) (f s z - f t0 x0)). unfold M.
      linarith. }
    pose proof (teschl_time_ball dl (dl / 4) M M0) as tb.
    pose proof (Rmin_l dl (dl / 4 / M)) as e1.
    assert (q4 : 0 < dl / 4) by (apply Rdiv_pos; [exact m4 | linarith]).
    pose proof (Rmin_glb_lt dl (dl / 4 / M) 0 m4 (Rdiv_pos _ _ q4 M0)) as e0.
    set (eps := Rmin dl (dl / 4 / M)) in *.
    set (rho := dl / 2).
    assert (rho0 : 0 < rho) by (apply Rdiv_pos; [exact m4 | exact Rlt_0_2]).
    assert (rhoh : rho + rho = dl) by (unfold rho; linarith).
    assert (Mle : 0 ≤ M) by exact (Rlt_le_incl _ _ M0).
    assert (key : forall s x, Rabs (s - t0) ≤ eps -> nV (x - x0) ≤ rho
              -> {X : R -> V & solves_ivp_on f (t0 - eps) (t0 + eps) s x X
                   * (forall t, t0 - eps ≤ t -> t ≤ t0 + eps -> nV (X t - x0) ≤ dl)}%type).
    { intros s x hs hx. destruct (Rabs_le_bounds _ _ hs) as [s1 s2].
      assert (tri : forall y, nV (y - x) ≤ rho -> nV (y - x0) ≤ dl).
      { intros y k. assert (e : y - x0 = (y - x) + (x - x0)).
        { apply path_forall. intro i. change (y i + - x0 i = (y i + - x i) + (x i + - x0 i)).
          cring_paths. }
        rewrite e. pose proof (inner_norm_triangle dot (y - x) (x - x0)). linarith. }
      assert (ct : t0 - eps ≤ s) by linarith. assert (td : s ≤ t0 + eps) by linarith.
      assert (hd : M * (t0 + eps - s) ≤ rho).
      { refine (Rle_trans _ (M * (eps + eps)) _ (Rmult_le_compat_l M _ _ Mle _) _).
        - linarith.
        - assert (e : M * (eps + eps) = M * eps + M * eps) by cring_paths.
          rewrite e. unfold rho. linarith. }
      assert (hc : M * (s - (t0 - eps)) ≤ rho).
      { refine (Rle_trans _ (M * (eps + eps)) _ (Rmult_le_compat_l M _ _ Mle _) _).
        - linarith.
        - assert (e : M * (eps + eps) = M * eps + M * eps) by cring_paths.
          rewrite e. unfold rho. linarith. }
      assert (cf' : forall t y, t0 - eps ≤ t -> t ≤ t0 + eps -> nV (y - x) ≤ rho
                    -> IsContinuousFieldAt f t y).
      { intros t y t1 t2 k. apply cf. apply inU; [linarith | linarith | exact (tri y k)]. }
      assert (hM' : forall t y, t0 - eps ≤ t -> t ≤ t0 + eps -> nV (y - x) ≤ rho -> nV (f t y) ≤ M).
      { intros t y t1 t2 k. apply hM; [linarith | linarith | exact (tri y k)]. }
      assert (hL' : forall t y z, t0 - eps ≤ t -> t ≤ t0 + eps -> nV (y - x) ≤ rho
                    -> nV (z - x) ≤ rho
                    -> nV (f t y - f t z) ≤ L * nV (y - z)).
      { intros t y z t1 t2 k1 k2.
        apply hL; [linarith | linarith | exact (tri y k1) | exact (tri z k2)]. }
      destruct (picard_lindelof_box f (t0 - eps) (t0 + eps) s x rho M L ct td rho0 Mle L0
                  cf' hM' hL' hd hc) as [X [hX bX]].
      exact (X; (hX, fun t t1 t2 => tri (X t) (bX t t1 t2))). }
    pose (phi := fun t s x =>
      match LEM ((Rabs (s - t0) ≤ eps) * (nV (x - x0) ≤ rho))%type _ with
      | inl h => (key s x (fst h) (snd h)).1 t
      | inr _ => x
      end).
    assert (phi_eq : forall s x (h1 : Rabs (s - t0) ≤ eps) (h2 : nV (x - x0) ≤ rho),
              (fun t => phi t s x) = (key s x h1 h2).1).
    { intros s x h1 h2. apply path_forall. intro t. unfold phi.
      destruct (LEM _ _) as [h | h].
      - exact (ap (fun h => (key s x (fst h) (snd h)).1 t) (path_ishprop h (h1, h2))).
      - destruct (h (h1, h2)). }
    set (P := fun s x => ((Rabs (s - t0) ≤ eps) * (nV (x - x0) ≤ rho))%type).
    assert (sol : forall s x, P s x
              -> solves_ivp_on f (t0 - eps) (t0 + eps) s x (fun t => phi t s x)
                 * (forall t, t0 - eps ≤ t -> t ≤ t0 + eps -> nV (phi t s x - x0) ≤ dl)).
    { intros s x [h1 h2].
      exact (transport (fun Z => solves_ivp_on f (t0 - eps) (t0 + eps) s x Z
                          * (forall t, t0 - eps ≤ t -> t ≤ t0 + eps -> nV (Z t - x0) ≤ dl))
               (phi_eq s x h1 h2)^ (key s x h1 h2).2). }
    assert (L1 : 0 < L + 1) by linarith.
    assert (hL1 : forall s x s' y t, P s x -> P s' y -> t0 - eps ≤ t -> t ≤ t0 + eps
              -> nV (f t (phi t s x) - f t (phi t s' y)) ≤ (L + 1) * nV (phi t s x - phi t s' y)).
    { intros s x s' y t px py t1 t2.
      assert (v1 : t0 - dl ≤ t) by linarith. assert (v2 : t ≤ t0 + dl) by linarith.
      pose proof (hL t _ _ v1 v2 (snd (sol s x px) t t1 t2) (snd (sol s' y py) t t1 t2)).
      pose proof (inner_norm_nonneg dot (phi t s x - phi t s' y)).
      assert (e : (L + 1) * nV (phi t s x - phi t s' y)
                  = L * nV (phi t s x - phi t s' y) + nV (phi t s x - phi t s' y)) by cring_paths.
      rewrite e. linarith. }
    assert (hM1 : forall s x t, P s x -> t0 - eps ≤ t -> t ≤ t0 + eps -> nV (f t (phi t s x)) ≤ M).
    { intros s x t px t1 t2. apply hM; [linarith | linarith | exact (snd (sol s x px) t t1 t2)]. }
    refine (tr (eps; (rho; (L + 1; (M; (phi; _)))))).
    refine ((((((e0, rho0), Rlt_le_incl _ _ L1), Mle), _), _)).
    - intros s x h1 h2. destruct (sol s x (h1, h2)) as [hs bs].
      refine (hs, fun t t1 t2 => inU t _ _ _ (bs t t1 t2)); linarith.
    - intros t s x t' s' y ht hs ht' hs' hx hy.
      destruct (Rabs_le_bounds _ _ ht) as [t1 t2]. destruct (Rabs_le_bounds _ _ hs) as [s1 s2].
      destruct (Rabs_le_bounds _ _ ht') as [t1' t2'].
      destruct (Rabs_le_bounds _ _ hs') as [s1' s2'].
      refine (flow_estimate f (t0 - eps) (t0 + eps) phi P (L + 1) M L1
                (fun s x px => fst (sol s x px))
                hM1 hL1 t s t' s' x y _ _ _ _ _ _ _ _ (hs, hx) (hs, hy) (hs', hy)); linarith.
  Qed.

  (** * 3. Example *)

  (** At equal times, (2.44) is Teschl's (2.43) from the initial time [s]. *)
  Example flow_estimate_same_times (a b : R) (phi : R -> R -> V -> V) (P : R -> V -> Type)
      (L M : R) (L0 : 0 < L)
      (hs : forall s x, P s x -> solves_ivp_on f a b s x (fun t => phi t s x))
      (hM : forall s x t, P s x -> a ≤ t -> t ≤ b -> nV (f t (phi t s x)) ≤ M)
      (hL : forall s x s' y t, P s x -> P s' y -> a ≤ t -> t ≤ b
            -> nV (f t (phi t s x) - f t (phi t s' y)) ≤ L * nV (phi t s x - phi t s' y))
      (t s : R) (x y : V) (a1 : a ≤ t) (a2 : t ≤ b) (b1 : a ≤ s) (b2 : s ≤ b)
      (px : P s x) (py : P s y)
    : nV (phi t s x - phi t s y) ≤ nV (x - y) * exp (L * Rabs (t - s)).
  Proof.
    pose proof (flow_estimate f a b phi P L M L0 hs hM hL t s t s x y a1 a2 b1 b2 a1 a2 b1 b2
                  px py py) as k.
    assert (z : t - t = 0) by cring_paths. assert (z' : s - s = 0) by cring_paths.
    rewrite z, z', Rabs_R0 in k.
    assert (e : (0 + 0 * exp (L * Rabs (t - s))) * M = 0) by cring_paths.
    rewrite e in k. linarith.
  Qed.

End FlowLocal.
