(** Projected online gradient descent on strongly convex losses.
    With a step [η_t] for each round the algorithm plays [x_1] and then
    [x_{t+1} = Π_C(x_t - η_t g_t)] ([osd]); at a constant step it is
    [ogd] ([osd_const]). When each loss [ℓ_t] is [μ_t]-strongly convex
    at the iterates, [ℓ_t(u) ≥ ℓ_t(x_t) + ⟨g_t, u - x_t⟩ + (μ_t/2)
    ‖u - x_t‖²], the steps [η_t = 1/Σ_{i≤t} μ_i] make the one-step
    bound of [ogd_one_step] telescope with nothing left over, and the
    regret against every [u] of [C] is at most
    [½ Σ_t ‖g_t‖²/Σ_{i≤t} μ_i] ([osd_strongly_convex], with the last
    distance kept in [osd_strongly_convex_sharp]). For [μ_t = μ] and
    every [‖g_t‖ ≤ L] this is [(L²/2μ)(1 + ln T)]
    ([osd_strongly_convex_log]).

    As in [Learning/OnlineGradientDescent], everything is
    deterministic, the losses and vectors are arbitrary sequences, and
    [hsub] asks for the strong-convexity inequality only at the
    iterates, with [g_t] in the role of a subgradient; no derivative or
    convexity of [ℓ_t] elsewhere is assumed. Orabona's Corollary 4.8
    asks the losses to be [L]-Lipschitz; here the hypothesis is the
    bound [‖g_t‖ ≤ L] that the proof uses, which a subgradient of an
    [L]-Lipschitz loss satisfies. The first iterate need not lie in
    [C]: the first round's coefficient of [‖x_1 - u‖²] is [0].

    Original, following Orabona, *Online Learning: A Modern
    Introduction Using Convex Optimization*, arXiv 1912.13213v10,
    Theorem 4.7 (p. 37) and Corollary 4.8 (p. 38); printed pages.
    Orabona states these in [Rᵈ]; here any real inner product space.

    Contents:
    1. Steps that vary by round
    2. Strongly convex losses
    3. The logarithmic bound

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
From Quince.Analysis Require Import Ln HarmonicSeries.
From Quince.Topology Require Import Parallelogram NearestPoint.
From Quince.Learning Require Import OnlineGradientDescent.

Local Open Scope hierarchy_scope.

Section OSD.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}
    (C : V -> HProp) (cC : IsConvex R C) (proj : V -> V).

  (** * 1. Steps that vary by round *)

  (** The iterates with step [eta t] in round [t], indexed from [0]. *)
  Fixpoint osd (eta : nat -> R) (g : nat -> V) (x1 : V) (t : nat) : V
    := match t with
       | 0%nat => x1
       | S t => proj (osd eta g x1 t - scalar (eta t) (g t))
       end.

  Example osd_two (eta : nat -> R) (g : nat -> V) (x1 : V)
    : osd eta g x1 2
      = proj (proj (x1 - scalar (eta 0%nat) (g 0%nat)) - scalar (eta 1%nat) (g 1%nat))
    := idpath.

  (** A constant step is [ogd]. *)
  Lemma osd_const (eta : R) (g : nat -> V) (x1 : V) (t : nat)
    : osd (fun _ => eta) g x1 t = ogd proj eta g x1 t.
  Proof.
    induction t as [| t IH]; [reflexivity |]. simpl. rewrite IH. reflexivity.
  Qed.

  (** A sum of positive reals over a non-empty range is positive. *)
  Lemma sum_range_succ_pos (mu : nat -> R) (hmu : forall t, 0 < mu t) (n : nat)
    : 0 < sum_range mu n.+1.
  Proof.
    rewrite sum_range_succ.
    pose proof (sum_range_nonneg mu n (fun i _ => Rlt_le_incl _ _ (hmu i))) as h.
    pose proof (hmu n). clear - lem ua h X. linarith.
  Qed.

  (** * 2. Strongly convex losses *)

  Context (hproj : forall x : V, IsNearest ip C x (proj x)).

  (** Theorem 4.7 with its last term: the steps [1/Σ_{i≤t} μ_i]. *)
  Theorem osd_strongly_convex_sharp
      (mu : nat -> R) (hmu : forall t, 0 < mu t)
      (l : nat -> V -> R) (g : nat -> V) (x1 u : V) (cu : C u)
    (hsub : forall t, l t (osd (fun s => / sum_range mu s.+1) g x1 t)
                      + ip (g t) (u - osd (fun s => / sum_range mu s.+1) g x1 t)
                      + mu t / 2 * ip (u - osd (fun s => / sum_range mu s.+1) g x1 t)
                                      (u - osd (fun s => / sum_range mu s.+1) g x1 t)
                      ≤ l t u)
    (T : nat)
    : sum_range (fun t => l t (osd (fun s => / sum_range mu s.+1) g x1 t) - l t u) T
      + sum_range mu T / 2 * ip (osd (fun s => / sum_range mu s.+1) g x1 T - u)
                                (osd (fun s => / sum_range mu s.+1) g x1 T - u)
      ≤ / 2 * sum_range (fun t => ip (g t) (g t) / sum_range mu t.+1) T.
  Proof.
    induction T as [| T IH].
    - change (0 + 0 / 2 * ip (x1 - u) (x1 - u) ≤ / 2 * 0). apply Rle_of_eq. cring_paths.
    - set (eta := fun s : nat => / sum_range mu s.+1) in *.
      rewrite !sum_range_succ.
      set (Sl := sum_range (fun t => l t (osd eta g x1 t) - l t u) T) in *.
      set (Sg := sum_range (fun t => ip (g t) (g t) / sum_range mu t.+1) T) in *.
      set (x := osd eta g x1 T) in *.
      change (osd eta g x1 T.+1) with (proj (x - scalar (eta T) (g T))).
      pose proof (ogd_one_step ip C cC proj hproj (eta T) x u (g T) cu) as h1.
      pose proof (sum_range_succ_pos mu hmu T) as hS.
      pose proof (hsub T) as h2. change (osd eta g x1 T) with x in h2.
      change (eta T) with (/ sum_range mu T.+1) in *.
      rewrite !sum_range_succ in hS, h1 |- *.
      set (y := proj (x - scalar (/ (sum_range mu T + mu T)) (g T))) in *.
      set (P := sum_range mu T) in *.
      set (m := mu T) in *.
      assert (e1 : ip (g T) (u - x) = - ip (g T) (x - u)) by (inner_expand ip; cring_paths).
      assert (e2 : ip (u - x) (u - x) = ip (x - u) (x - u)).
      { inner_expand ip. rewrite ?(inner_sym ip u x). cring_paths. }
      rewrite e1, e2 in h2.
      set (a := ip (g T) (x - u)) in *. set (D := ip (x - u) (x - u)) in *.
      set (D' := ip (y - u) (y - u)) in *. set (G := ip (g T) (g T)) in *.
      (* Round [T], times [(P + m)/2]: the coefficient [m/2] of [D] is
         what strong convexity removes, leaving [P/2] for the next round. *)
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hS Rlt_0_2)) h1)
        as h3.
      assert (h4 : a ≤ P / 2 * D + m / 2 * D - (P + m) / 2 * D' + / 2 * (G / (P + m))).
      { refine (Rle_rewrite_l _ (Rle_rewrite_r _ h3)).
        - cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ hS).
        - cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ hS). }
      clear - lem ua IH h2 h4. linarith.
  Qed.

  (** Theorem 4.7. *)
  Theorem osd_strongly_convex
      (mu : nat -> R) (hmu : forall t, 0 < mu t)
      (l : nat -> V -> R) (g : nat -> V) (x1 u : V) (cu : C u)
    (hsub : forall t, l t (osd (fun s => / sum_range mu s.+1) g x1 t)
                      + ip (g t) (u - osd (fun s => / sum_range mu s.+1) g x1 t)
                      + mu t / 2 * ip (u - osd (fun s => / sum_range mu s.+1) g x1 t)
                                      (u - osd (fun s => / sum_range mu s.+1) g x1 t)
                      ≤ l t u)
    (T : nat)
    : sum_range (fun t => l t (osd (fun s => / sum_range mu s.+1) g x1 t) - l t u) T
      ≤ / 2 * sum_range (fun t => ip (g t) (g t) / sum_range mu t.+1) T.
  Proof.
    pose proof (osd_strongly_convex_sharp mu hmu l g x1 u cu hsub T) as h.
    pose proof (sum_range_nonneg mu T (fun i _ => Rlt_le_incl _ _ (hmu i))) as hP.
    pose proof (inner_self_nonneg ip (osd (fun s => / sum_range mu s.+1) g x1 T - u)) as hD.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hP (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)))
                  hD) as q.
    clear - lem ua h q. linarith.
  Qed.

  (** * 3. The logarithmic bound *)

  (** Corollary 4.8: [μ_t = μ], so the step in round [t] (from [0]) is
      [1/((t + 1) μ)], and [‖g_t‖ ≤ L]. *)
  Corollary osd_strongly_convex_log
      (mu L : R) (hmu : 0 < mu) (T : nat) (hT : T <> 0%nat)
      (l : nat -> V -> R) (g : nat -> V) (x1 u : V) (cu : C u)
      (hg : forall t, ip (g t) (g t) ≤ L * L)
    (hsub : forall t, l t (osd (fun s => / (INR s.+1 * mu)) g x1 t)
                      + ip (g t) (u - osd (fun s => / (INR s.+1 * mu)) g x1 t)
                      + mu / 2 * ip (u - osd (fun s => / (INR s.+1 * mu)) g x1 t)
                                    (u - osd (fun s => / (INR s.+1 * mu)) g x1 t)
                      ≤ l t u)
    : sum_range (fun t => l t (osd (fun s => / (INR s.+1 * mu)) g x1 t) - l t u) T
      ≤ L * L / (2 * mu) * (1 + ln (INR T)).
  Proof.
    (* The steps are those of Theorem 4.7 at [μ_t = μ]. *)
    assert (ee : (fun s : nat => / (INR s.+1 * mu))
                 = (fun s => / sum_range (fun _ => mu) s.+1)).
    { apply path_forall; intro s. rewrite sum_range_const, <- INR_of_nat. reflexivity. }
    rewrite ee in hsub |- *.
    pose proof (osd_strongly_convex (fun _ => mu) (fun _ => hmu) l g x1 u cu hsub T) as h.
    destruct T as [| n]; [contradiction (hT idpath) |].
    assert (hb : sum_range (fun t => ip (g t) (g t) / sum_range (fun _ => mu) t.+1) n.+1
                 ≤ sum_range (fun t => L * L / mu * / INR t.+1) n.+1).
    { apply sum_range_le. intros i _. rewrite sum_range_const, <- INR_of_nat.
      pose proof (INR_S_pos i) as hi.
      pose proof (Rmult_le_compat_r _ _ _
                    (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hi hmu))) (hg i)) as q.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ q));
        cfield_paths; repeat split; apply Rlt_neq; assumption. }
    (* [Σ_{t≤n} 1/(t + 1) = 1 + Σ_{k<n} 1/(k + 2) ≤ 1 + ln (n + 1)]. *)
    rewrite <- sum_range_mult_l in hb.
    rewrite (sum_range_shift (fun t => / INR t.+1)) in hb.
    pose proof (harmonic_ln_upper n) as hh.
    assert (e1 : / INR 1 = 1)
      by (change (INR 1) with (1 + 0); rewrite Rplus_0_r; cfield_paths).
    rewrite e1 in hb.
    assert (hK : 0 ≤ L * L / mu)
      by (apply Rmult_le_pos;
          [ exact (Rle_trans _ _ _ (inner_self_nonneg ip (g 0%nat)) (hg 0%nat))
          | exact (Rlt_le_incl _ _ (Rinv_pos _ hmu)) ]).
    pose proof (Rmult_le_compat_l _ _ _ hK (Rplus_le_compat_l 1 _ _ hh)) as h2.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))
                  (Rle_trans _ _ _ hb h2)) as h3.
    assert (e2 : / 2 * (L * L / mu * (1 + ln (INR n.+1)))
                 = L * L / (2 * mu) * (1 + ln (INR n.+1)))
      by (cfield_paths; repeat split; apply Rlt_neq; [exact Rlt_0_2 | exact hmu]).
    rewrite e2 in h3. exact (Rle_trans _ _ _ h h3).
  Qed.

End OSD.
