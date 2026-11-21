(** Projected online gradient descent in a real inner product space.
    For [C] convex and [p] nearest [x] in [C], every [y] of [C] is no
    farther from [p] than from [x] ([nearest_dist_le]): the projection
    onto [C] does not move points away from [C]. The algorithm plays
    [x_1], and after the [t]th loss [ℓ_t] and a vector [g_t] supporting
    it at [x_t] plays [x_{t+1} = Π_C(x_t - η g_t)] ([ogd]). One step
    gives [2η ⟨g_t, x_t - u⟩ ≤ ‖x_t - u‖² - ‖x_{t+1} - u‖² + η² ‖g_t‖²]
    for every [u] of [C] ([ogd_one_step]); the steps telescope to the
    regret bound [‖u - x_1‖²/(2η) + (η/2) Σ_t ‖g_t‖²] at a constant
    step [η > 0] ([ogd_regret]), and the step [η = D/(L √T)] gives
    [D L √T] when [‖u - x_1‖ ≤ D] and every [‖g_t‖ ≤ L]
    ([ogd_regret_tuned]).

    Everything is deterministic and the losses and vectors are
    arbitrary sequences, so the bound covers an adversary that picks
    them after seeing the iterates. The losses are not assumed convex
    or differentiable: [hsub] asks only that [g_t] support [ℓ_t] at
    the iterate, which a gradient or a subgradient of a convex loss
    does (Lemma 2.31's form). Squared norms are written [ip v v], so no
    square root is taken until the tuned step. The projection is a
    hypothesis [proj] with [IsNearest] at every point; in a Hilbert
    space, for a closed convex merely inhabited [C], [NearestExists]
    provides it.

    Original, following Orabona, *Online Learning: A Modern
    Introduction Using Convex Optimization*, arXiv 1912.13213v10,
    Proposition 2.11 (p. 12), Lemma 2.12 and Theorem 2.13 (p. 13), the
    tuned step (2.1) (p. 15) and Lemma 2.31 (p. 19); printed pages.
    Orabona states these in [Rᵈ]; here any real inner product space.

    Contents:
    1. The projection does not move points away from [C]
    2. The algorithm and one step
    3. The regret bound
    4. The tuned step

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Laws Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Convex.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Analysis Require Import Sqrt SquareSums.
From Quince.Topology Require Import Parallelogram NearestPoint.

Local Open Scope hierarchy_scope.

Section OGD.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. The projection does not move points away from [C] *)

  (** Proposition 2.11: [‖p - y‖² ≤ ‖x - y‖²] for [p] nearest [x] in
      [C] and [y] in [C]. *)
  Lemma nearest_dist_le
      (C : V -> HProp) (cC : IsConvex R C) (x p y : V) (h : IsNearest ip C x p) (cy : C y)
    : ip (p - y) (p - y) ≤ ip (x - y) (x - y).
  Proof.
    pose proof (inner_of_nearest ip C cC x p h y cy) as hi.
    pose proof (inner_self_nonneg ip (x - p)) as q.
    assert (e : ip (x - y) (x - y)
                = ip (x - p) (x - p) - 2 * ip (x - p) (y - p) + ip (p - y) (p - y)).
    { inner_expand ip. rewrite ?(inner_sym ip p x), ?(inner_sym ip y x), ?(inner_sym ip y p).
      cring_paths. }
    pose proof (Rle_of_eq _ _ e^). clear - lem ua hi q X. linarith.
  Qed.

  (** * 2. The algorithm and one step *)

  Context (C : V -> HProp) (cC : IsConvex R C) (proj : V -> V).

  (** The iterates [x_1, x_2, …], indexed from [0]: [ogd eta g x1 t]
      is played in round [t], and [g t] is the vector seen there. *)
  Fixpoint ogd (eta : R) (g : nat -> V) (x1 : V) (t : nat) : V
    := match t with
       | 0%nat => x1
       | S t => proj (ogd eta g x1 t - scalar eta (g t))
       end.

  Example ogd_two (eta : R) (g : nat -> V) (x1 : V)
    : ogd eta g x1 2 = proj (proj (x1 - scalar eta (g 0%nat)) - scalar eta (g 1%nat))
    := idpath.

  Context (hproj : forall x : V,
              IsNearest ip C x (proj x)).

  (** Lemma 2.12, multiplied by [2]: the sign of [eta] plays no part. *)
  Lemma ogd_one_step
      (eta : R) (x u gt : V) (cu : C u)
    : 2 * eta * ip gt (x - u)
      ≤ ip (x - u) (x - u)
        - ip (proj (x - scalar eta gt) - u) (proj (x - scalar eta gt) - u)
        + eta * eta * ip gt gt.
  Proof.
    pose proof (nearest_dist_le C cC (x - scalar eta gt) _ u (hproj _) cu) as h.
    assert (e : ip (x - scalar eta gt - u) (x - scalar eta gt - u)
                = ip (x - u) (x - u) - 2 * eta * ip gt (x - u) + eta * eta * ip gt gt).
    { inner_expand ip. rewrite ?(inner_sym ip gt x), ?(inner_sym ip gt u), ?(inner_sym ip u x).
      cring_paths. }
    rewrite e in h. clear - lem ua h. linarith.
  Qed.

  (** * 3. The regret bound *)

  (** Theorem 2.13 at a constant step, with its last term, multiplied
      by [2 eta]. *)
  Theorem ogd_regret_sharp
      (eta : R) (he : 0 < eta) (l : nat -> V -> R) (g : nat -> V) (x1 u : V) (cu : C u)
    (hsub : forall t, l t (ogd eta g x1 t) + ip (g t) (u - ogd eta g x1 t) ≤ l t u)
    (T : nat)
    : 2 * eta * sum_range (fun t => l t (ogd eta g x1 t) - l t u) T
      + ip (ogd eta g x1 T - u) (ogd eta g x1 T - u)
      ≤ ip (x1 - u) (x1 - u) + eta * eta * sum_range (fun t => ip (g t) (g t)) T.
  Proof.
    induction T as [| T IH].
    - change (2 * eta * 0 + ip (x1 - u) (x1 - u) ≤ ip (x1 - u) (x1 - u) + eta * eta * 0).
      apply Rle_of_eq. cring_paths.
    - rewrite !sum_range_succ.
      set (x := ogd eta g x1 T) in *.
      change (ogd eta g x1 T.+1) with (proj (x - scalar eta (g T))).
      pose proof (ogd_one_step eta x u (g T) cu) as h1.
      assert (e : ip (g T) (u - x) = - ip (g T) (x - u)).
      { inner_expand ip. cring_paths. }
      pose proof (hsub T) as h2. change (ogd eta g x1 T) with x in h2. rewrite e in h2.
      assert (h3 : l T x - l T u ≤ ip (g T) (x - u)) by (clear - lem ua h2; linarith).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 he))
                    h3) as h4.
      assert (e2 : 2 * eta * (sum_range (fun t => l t (ogd eta g x1 t) - l t u) T
                              + (l T x - l T u))
                   = 2 * eta * sum_range (fun t => l t (ogd eta g x1 t) - l t u) T
                     + 2 * eta * (l T x - l T u)) by cring_paths.
      assert (e3 : eta * eta * (sum_range (fun t => ip (g t) (g t)) T + ip (g T) (g T))
                   = eta * eta * sum_range (fun t => ip (g t) (g t)) T
                     + eta * eta * ip (g T) (g T)) by cring_paths.
      rewrite e2, e3.
      assert (e4 : 2 * eta * ip (g T) (x - u) = 2 * (eta * ip (g T) (x - u)))
        by cring_paths.
      clear - lem ua IH h1 h4. linarith.
  Qed.

  (** Theorem 2.13 at a constant step [eta > 0]. *)
  Theorem ogd_regret
      (eta : R) (he : 0 < eta) (l : nat -> V -> R) (g : nat -> V) (x1 u : V) (cu : C u)
    (hsub : forall t, l t (ogd eta g x1 t) + ip (g t) (u - ogd eta g x1 t) ≤ l t u)
    (T : nat)
    : sum_range (fun t => l t (ogd eta g x1 t) - l t u) T
      ≤ ip (u - x1) (u - x1) / (2 * eta)
        + eta / 2 * sum_range (fun t => ip (g t) (g t)) T.
  Proof.
    pose proof (ogd_regret_sharp eta he l g x1 u cu hsub T) as h.
    pose proof (inner_self_nonneg ip (ogd eta g x1 T - u)) as q.
    set (S := sum_range (fun t => l t (ogd eta g x1 t) - l t u) T) in *.
    set (G := sum_range (fun t => ip (g t) (g t)) T) in *.
    assert (e : ip (u - x1) (u - x1) = ip (x1 - u) (x1 - u)).
    { inner_expand ip. rewrite ?(inner_sym ip u x1). cring_paths. }
    rewrite e.
    assert (h2 : 2 * eta * S ≤ ip (x1 - u) (x1 - u) + eta * eta * G) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _
                  (Rmult_lt_0_compat _ _ Rlt_0_2 he))) h2) as h3.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ h3)).
    - cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ he).
    - cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ he).
  Qed.

  (** * 4. The tuned step *)

  (** (2.1): the step [D/(L √T)] gives regret [D L √T]. *)
  Corollary ogd_regret_tuned
      (D L : R) (hD : 0 < D) (hL : 0 < L) (T : nat) (hT : T <> 0%nat)
    (l : nat -> V -> R) (g : nat -> V) (x1 u : V) (cu : C u)
    (hu : ip (u - x1) (u - x1) ≤ D * D) (hg : forall t, ip (g t) (g t) ≤ L * L)
    (hsub : forall t, l t (ogd (D / (L * sqrt (INR T))) g x1 t)
                      + ip (g t) (u - ogd (D / (L * sqrt (INR T))) g x1 t) ≤ l t u)
    : sum_range (fun t => l t (ogd (D / (L * sqrt (INR T))) g x1 t) - l t u) T
      ≤ D * L * sqrt (INR T).
  Proof.
    assert (hT0 : 0 < INR T).
    { destruct T as [| T]; [contradiction (hT idpath) | exact (INR_S_pos T)]. }
    pose proof (sqrt_lt_pos _ hT0) as hs.
    pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hT0)) as ss.
    set (s := sqrt (INR T)) in *.
    assert (he : 0 < D / (L * s))
      by (apply Rdiv_pos; [exact hD | exact (Rmult_lt_0_compat _ _ hL hs)]).
    set (eta := D / (L * s)) in *.
    pose proof (ogd_regret eta he l g x1 u cu hsub T) as h.
    pose proof (sum_range_le_const (fun t => ip (g t) (g t)) (L * L) hg T) as hG.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _
                  (Rinv_pos _ (Rmult_lt_0_compat _ _ Rlt_0_2 he))) hu) as h1.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ he Rlt_0_2)) hG) as h2.
    assert (e1 : ip (u - x1) (u - x1) / (2 * eta) = / (2 * eta) * ip (u - x1) (u - x1)).
    { cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ he). }
    assert (e2 : / (2 * eta) * (D * D) + eta / 2 * (INR T * (L * L)) = D * L * s).
    { rewrite <- ss. unfold eta. cfield_paths.
      exact (Rlt_neq _ hL, (Rlt_neq _ hs, (Rlt_neq _ Rlt_0_2, Rlt_neq _ hD))). }
    rewrite e1 in h. clear - lem ua h h1 h2 e2. pose proof (Rle_of_eq _ _ e2). linarith.
  Qed.

End OGD.
