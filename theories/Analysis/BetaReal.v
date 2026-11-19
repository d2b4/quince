(** The Beta function for real [x, y > 0]: under [ExcludedMiddle],
    [B (x, y) = ∫₀¹ tˣ⁻¹ (1 - t)ʸ⁻¹ dt] as the sum of two improper
    integrals over [(0, 1/2]] ([beta]). Quince's improper integrals
    have a singular left end only (ImproperLeft), so the half over
    [[1/2, 1)] is taken as the head of the mirrored integrand: since
    [b (y, x, 1 - t) = b (x, y, t)] ([beta_integrand_flip]), it is the
    head of [b (y, x)], and [B (x, y) = B (y, x)] ([beta_sym]) holds by
    definition. On [(0, 1/2]] the factor [(1 - t)ʸ⁻¹] lies between
    [2^(-|y - 1|)] and [2^|y - 1|], so the head exists by comparison
    with ImproperPower's [tˣ⁻¹] and is positive ([beta_pos]).

    Original; the integral, Euler's first, is Artin, The Gamma Function
    (transl. M. Butler, Holt, Rinehart and Winston, 1964), p. 18,
    eq. (2.12), which notes it exists for [x, y > 0].

    Contents:
    1. The integrand
    2. Its bounds near [0]
    3. The Beta function

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Exp Ln Rpower Continuity Derivatives ChainRule Integral
  IntegralContinuous ImproperLeft ImproperPower.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The integrand *)

(** [tˣ⁻¹ (1 - t)ʸ⁻¹], the integrand of [B (x, y)]. *)
Definition beta_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) : R := Rpower t (x - 1) * Rpower (1 - t) (y - 1).

Example beta_integrand_at `{lem : ExcludedMiddle} `{ua : Univalence} (x y t : R)
  : beta_integrand x y t = exp ((x - 1) * ln t) * exp ((y - 1) * ln (1 - t)) := idpath.

Lemma beta_integrand_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) : 0 < beta_integrand x y t.
Proof. exact (Rmult_lt_0_compat _ _ (Rpower_pos t (x - 1)) (Rpower_pos (1 - t) (y - 1))). Qed.

Lemma beta_integrand_flip `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) : beta_integrand y x (1 - t) = beta_integrand x y t.
Proof.
  unfold beta_integrand. assert (e : 1 - (1 - t) = t) by cring_paths. rewrite e. cring_paths.
Qed.

(** [t + (1 - t) = 1] splits the integrand. *)
Lemma beta_integrand_split `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : beta_integrand x y t = beta_integrand (x + 1) y t + beta_integrand x (y + 1) t.
Proof.
  unfold beta_integrand.
  assert (ex : x + 1 - 1 = x) by cring_paths. assert (ey : y + 1 - 1 = y) by cring_paths.
  rewrite ex, ey, (Rpower_pred t x h0), (Rpower_pred (1 - t) y ltac:(linarith)). cring_paths.
Qed.

Lemma derivable_pt_lim_Rpower_one_minus `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) (ht : t < 1)
  : derivable_pt_lim (fun u => Rpower (1 - u) s) t (- (s * Rpower (1 - t) (s - 1))).
Proof.
  refine (transport (derivable_pt_lim _ t) _
            (derivable_pt_lim_comp (fun u => 1 - u) (fun u => Rpower u s) t _ _
               (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const 1 t) (derivable_pt_lim_id t))
               (derivable_pt_lim_Rpower s (1 - t) ltac:(linarith)))).
  cring_paths.
Qed.

Lemma continuity_beta_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : continuity_pt (beta_integrand x y) t.
Proof.
  exact (continuity_pt_mult _ _ t (continuity_Rpower (x - 1) t h0)
           (derivable_continuous_pt _ t _ (derivable_pt_lim_Rpower_one_minus (y - 1) t h1))).
Qed.

(** * 2. Its bounds near [0] *)

Lemma ln_2_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < ln 2.
Proof. pose proof (ln_increasing 1 2 Rlt_0_1 ltac:(linarith)) as h. rewrite ln_1 in h. exact h. Qed.

(** On [(0, 1/2]], [ln (1 - t)] lies in [[- ln 2, 0]]. *)
Lemma Rpower_one_minus_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) (h0 : 0 < t) (h1 : t ≤ / 2)
  : prod (Rpower 2 (- Rabs s) ≤ Rpower (1 - t) s) (Rpower (1 - t) s ≤ Rpower 2 (Rabs s)).
Proof.
  pose proof (ln_le (/ 2) (1 - t) (Rinv_pos 2 Rlt_0_2) ltac:(linarith)) as l1.
  rewrite (ln_Rinv 2 Rlt_0_2) in l1.
  pose proof (ln_le_0 (1 - t) ltac:(linarith) ltac:(linarith)) as l2.
  pose proof ln_2_pos.
  assert (hu : Rabs (ln (1 - t)) ≤ ln 2) by (apply Rabs_le; linarith).
  pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos s) hu) as hsu.
  rewrite <- Rabs_mult in hsu.
  pose proof (Rle_abs (s * ln (1 - t))). pose proof (Rle_abs (- (s * ln (1 - t)))) as hn.
  rewrite Rabs_Ropp in hn.
  unfold Rpower. split; apply exp_le; linarith.
Qed.

Lemma beta_integrand_le_Rpower `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (h0 : 0 < t) (h1 : t ≤ / 2)
  : beta_integrand x y t ≤ Rpower 2 (Rabs (y - 1)) * Rpower t (x - 1).
Proof.
  exact (Rle_rewrite_l (Rmult_comm _ _)
           (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rpower_pos t (x - 1)))
              (snd (Rpower_one_minus_bounds (y - 1) t h0 h1)))).
Qed.

Lemma beta_integrand_ge_Rpower `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (h0 : 0 < t) (h1 : t ≤ / 2)
  : Rpower 2 (- Rabs (y - 1)) * Rpower t (x - 1) ≤ beta_integrand x y t.
Proof.
  exact (Rle_rewrite_r (Rmult_comm _ _)
           (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rpower_pos t (x - 1)))
              (fst (Rpower_one_minus_bounds (y - 1) t h0 h1)))).
Qed.

Section Beta.

  Lemma beta_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y c b : R) (hc : 0 < c) (cb : c ≤ b) (b1 : b < 1)
    : Riemann_integrable (beta_integrand x y) c b.
  Proof.
    refine (continuity_implies_RiemannInt _ c b cb (fun t h1 h2 => _)).
    exact (continuity_beta_integrand x y t (Rlt_le_trans _ _ _ hc h1) (Rle_lt_trans _ _ _ h2 b1)).
  Qed.

  (** * 3. The Beta function *)

  (** The head over [(0, 1/2]], below [2^|y - 1|] times [∫₀^(1/2) tˣ⁻¹ dt]. *)
  Definition beta_head `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (hx : 0 < x)
    : {l : R & is_improper_left (beta_integrand x y) 0 (/ 2) l}
    := improper_left_comparison (beta_integrand x y)
         (fun t => Rpower 2 (Rabs (y - 1)) * Rpower t (x - 1)) 0 (/ 2)
         (Rpower 2 (Rabs (y - 1)) * (Rpower (/ 2) x / x)) (Rinv_pos 2 Rlt_0_2)
         (fun t _ _ => Rlt_le_incl _ _ (beta_integrand_pos x y t))
         (fun t h1 h2 => beta_integrand_le_Rpower x y t h1 h2)
         (fun c h1 h2 => beta_integrable x y c (/ 2) h1 h2 ltac:(linarith))
         (improper_left_scal _ _ 0 (/ 2) _ (improper_left_Rpower_to x (/ 2) hx)).

  Definition beta `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (hx : 0 < x) (hy : 0 < y) : R
    := (beta_head x y hx).1 + (beta_head y x hy).1.

  Example beta_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (hx : 0 < x) (hy : 0 < y)
    : beta x y hx hy = (beta_head x y hx).1 + (beta_head y x hy).1 := idpath.

  (** [B (x, y)] is the sum of any improper integrals of the two heads. *)
  Theorem beta_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (l m : R)
    (hl : is_improper_left (beta_integrand x y) 0 (/ 2) l)
    (hm : is_improper_left (beta_integrand y x) 0 (/ 2) m)
    : beta x y hx hy = l + m.
  Proof.
    unfold beta.
    rewrite (improper_left_unique _ 0 (/ 2) _ l (Rinv_pos 2 Rlt_0_2) (beta_head x y hx).2 hl).
    rewrite (improper_left_unique _ 0 (/ 2) _ m (Rinv_pos 2 Rlt_0_2) (beta_head y x hy).2 hm).
    reflexivity.
  Qed.

  Theorem beta_sym `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) : beta x y hx hy = beta y x hy hx.
  Proof. unfold beta. cring_paths. Qed.

  Lemma beta_head_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) : 0 < (beta_head x y hx).1.
  Proof.
    refine (Rlt_le_trans _ _ _ _
              (improper_left_le _ _ 0 (/ 2) _ _ (Rinv_pos 2 Rlt_0_2)
                 (fun t h1 h2 => beta_integrand_ge_Rpower x y t h1 h2)
                 (improper_left_scal _ _ 0 (/ 2) _ (improper_left_Rpower_to x (/ 2) hx))
                 (beta_head x y hx).2)).
    exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (Rdiv_pos _ _ (Rpower_pos _ _) hx)).
  Qed.

  Theorem beta_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) : 0 < beta x y hx hy.
  Proof.
    pose proof (beta_head_pos x y hx). pose proof (beta_head_pos y x hy). unfold beta. linarith.
  Qed.

End Beta.
