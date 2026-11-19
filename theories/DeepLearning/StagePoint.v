(** One point's term in the proof of Lemma 14 of Soudry et al. With
    [z = xₙᵀr(t)] and [u = xₙᵀw(t)], the loss enters
    [⟨r(t+1) - r(t), r(t)⟩] through [g z], [g = -ℓ'(u)].

    For a point [n ∈ S_m] (the third term of eq. 87), eq. 79 and eq. 81
    write [e^{-u} = K ψ_m e^{-s} e^{-z}] with
    [K = e^{-xₙᵀw̃}/(t ∏_{r=1}^{m-1} log∘ʳ t)] and
    [s = Σ_l xₙᵀw̌_{m,l+1}/∏_{r=m}^{l} log∘ʳ t]; eq. 67 makes the
    point's share of [-ŵ_mᵀr/(t ∏ log∘ʳ t)] equal to [-K(1 - s) z]
    (eq. 95). The point's term [g z - K(1 - s) z] is then at most
    [K(4s² + 3ε²)], [ε = 3(δ + c)] ([stage_point_le]):

    - where [u] is above a threshold [M] at which the tail bounds of
      Assumption 3 hold, [g z ≤ γ e^{-u} z] with [γ = 1 + e^{-μ₊u}]
      ([z ≥ 0]) or [γ = 1 - e^{-μ₋u}] ([z < 0]); then
      [γψ e^{-s} e^{-z} z - (1 - s) z] splits as
      [γψ (z e^{-z})(e^{-s} - (1 - s)) + (1 - s)(γψ e^{-z} - 1) z], and
      DeepLearning/StageGamma bounds the parts by [4s²]
      ([eq94_term_le], eq. 94) and [3ε²] ([stage_gamma_le], in place of
      eqs. 96-100) ([stage_point_core], [stage_point_gamma]);
    - where [u ≤ M], [z < 0] and [g ≥ δ ≥ K(1 - s)] make the term at
      most [0], as in DeepLearning/TailBounds's [tail_support_low].

    For a point of [S_m⁺] (the second term of eq. 87), eq. 88's steps
    (1)-(2) give [g z ≤ 2 e^{-v}] with [v = u - z = xₙᵀq(t)]
    ([plus_point_le]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 88-95 (pp. 32-35),
    one point at a time.

    Contents:
    1. A support point's term
    2. A point of [S_m⁺]

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.DeepLearning Require Import StageGamma.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. A support point's term *)

(** Eqs. 94-95 for one point: with [a = γψ_m], the split of
    [a e^{-s} e^{-z} z - (1 - s) z] into eq. 94's part and [Γ]'s. *)
Lemma stage_point_core (K a z s G eps : R) (hK : 0 ≤ K) (ha0 : 0 ≤ a) (haG : a ≤ G)
  (hs0 : - / 2 ≤ s) (hs1 : s ≤ / 2) (he0 : 0 ≤ eps) (he1 : eps ≤ / 2) (ha : / 4 ≤ a)
  (hp : 0 ≤ z -> a ≤ 1 + eps) (hm : - 3 ≤ z -> z ≤ 0 -> 1 - eps ≤ a)
  : K * (a * exp (- s) * exp (- z) * z) - K * (1 - s) * z
    ≤ K * (G * (s * s) + 3 * (eps * eps)).
Proof.
  pose proof (eq94_term_le a G z s ha0 haG ltac:(linarith)) as t1.
  pose proof (stage_gamma_le (1 - s) (3 / 2) a z eps ltac:(linarith) ltac:(linarith)
                he0 he1 ha hp hm) as t2.
  assert (e : a * exp (- s) * exp (- z) * z - (1 - s) * z
    = a * (z * exp (- z)) * (exp (- s) - (1 - s)) + (1 - s) * ((a * exp (- z) - 1) * z))
    by cring_paths.
  assert (e2 : 2 * (3 / 2 * (eps * eps)) = 3 * (eps * eps)).
  { cfield_paths. apply Rlt_neq. change (0 < 1 + 1). linarith. }
  assert (m : a * exp (- s) * exp (- z) * z - (1 - s) * z ≤ G * (s * s) + 3 * (eps * eps))
    by linarith.
  assert (m2 : K * (a * exp (- s) * exp (- z) * z - (1 - s) * z)
               ≤ K * (G * (s * s) + 3 * (eps * eps)))
    by (apply Rmult_le_compat_l; assumption).
  assert (e3 : K * (a * exp (- s) * exp (- z) * z - (1 - s) * z)
    = K * (a * exp (- s) * exp (- z) * z) - K * (1 - s) * z) by cring_paths.
  linarith.
Qed.

(** The same with [a = γψ] for [γ ∈ [1/2, 2]], [|γ - 1| ≤ δ] near
    [z = 0], and [exp(-c) ≤ ψ ≤ exp(c)]: [a ≤ 4] and [ε = 3(δ + c)]. *)
Lemma stage_point_gamma (K gam psi z s c dl : R) (hK : 0 ≤ K)
  (hc0 : 0 ≤ c) (hc1 : c ≤ / 2) (hpsi0 : exp (- c) ≤ psi) (hpsi1 : psi ≤ exp c)
  (hs0 : - / 2 ≤ s) (hs1 : s ≤ / 2) (hd0 : 0 ≤ dl) (he : 3 * (dl + c) ≤ / 2)
  (hg0 : / 2 ≤ gam) (hg1 : gam ≤ 2) (hg : - 3 ≤ z -> 1 - dl ≤ gam /\ gam ≤ 1 + dl)
  : K * (gam * psi * exp (- s) * exp (- z) * z) - K * (1 - s) * z
    ≤ K * (4 * (s * s) + 3 * ((3 * (dl + c)) * (3 * (dl + c)))).
Proof.
  pose proof (exp_ineq1_le (- c)) as l. pose proof (exp_le_two_lin c hc0 hc1) as u.
  assert (p0 : / 2 ≤ psi) by linarith. assert (p1 : psi ≤ 2) by linarith.
  assert (a1 : gam * / 2 ≤ gam * psi) by (apply Rmult_le_compat_l; linarith).
  assert (a2 : / 2 * / 2 ≤ gam * / 2) by (apply Rmult_le_compat_r; linarith).
  assert (a3 : gam * psi ≤ 2 * psi) by (apply Rmult_le_compat_r; linarith).
  assert (a4 : 2 * psi ≤ 2 * 2) by (apply Rmult_le_compat_l; linarith).
  assert (q : / 2 * / 2 = / 4) by linarith.
  assert (hd1 : dl ≤ 1) by linarith.
  assert (pa : 0 ≤ gam * psi) by linarith.
  assert (h4 : gam * psi ≤ 4) by linarith.
  assert (ha : / 4 ≤ gam * psi) by linarith.
  assert (e0 : 0 ≤ 3 * (dl + c)) by linarith.
  refine (stage_point_core K (gam * psi) z s 4 (3 * (dl + c)) hK pa h4 hs0 hs1 e0 he ha _ _).
  - intros z0. destruct (hg ltac:(linarith)) as [g0 g1].
    exact (snd (gamma_psi_eps dl c gam psi hd0 hd1 hc0 hc1 g0 g1 hpsi0 hpsi1)).
  - intros z0 z1. destruct (hg z0) as [g0 g1].
    exact (fst (gamma_psi_eps dl c gam psi hd0 hd1 hc0 hc1 g0 g1 hpsi0 hpsi1)).
Qed.

(** A support point's term: [g z - K(1 - s) z ≤ K(4s² + 3ε²)], from the
    tail bounds above the threshold [M] and [g ≥ δ ≥ (3/2)K] below it;
    [z ≥ 0] puts [u] above [M]. *)
Theorem stage_point_le (g u z s K psi c dl mup mum M delta : R)
  (hK : 0 ≤ K) (hc0 : 0 ≤ c) (hc1 : c ≤ / 2) (hpsi0 : exp (- c) ≤ psi) (hpsi1 : psi ≤ exp c)
  (hs0 : - / 2 ≤ s) (hs1 : s ≤ / 2) (hd0 : 0 ≤ dl) (he : 3 * (dl + c) ≤ / 2)
  (hu : exp (- u) = K * psi * exp (- s) * exp (- z))
  (hup : 0 ≤ z -> g ≤ (1 + exp (- (mup * u))) * exp (- u))
  (hum : M < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ g)
  (hlow : u ≤ M -> delta ≤ g) (hKd : K * (3 / 2) ≤ delta) (hzM : 0 ≤ z -> M < u)
  (hmup : 0 ≤ z -> exp (- (mup * u)) ≤ dl)
  (hmum1 : M < u -> exp (- (mum * u)) ≤ / 2)
  (hmum2 : M < u -> - 3 ≤ z -> exp (- (mum * u)) ≤ dl)
  : g * z - K * (1 - s) * z ≤ K * (4 * (s * s) + 3 * ((3 * (dl + c)) * (3 * (dl + c)))).
Proof.
  assert (R0 : 0 ≤ K * (4 * (s * s) + 3 * ((3 * (dl + c)) * (3 * (dl + c))))).
  { apply Rmult_le_pos; [exact hK |].
    pose proof (Rle_0_sqr s). pose proof (Rle_0_sqr (3 * (dl + c))). linarith. }
  assert (e0 : g * z - K * (1 - s) * z = (g - K * (1 - s)) * z) by cring_paths.
  destruct (Rle_lt_dec u M) as [low | high].
  - destruct (Rle_lt_dec 0 z) as [z0 | z0]; [pose proof (hzM z0); linarith |].
    assert (k1 : K * (1 - s) ≤ K * (3 / 2)) by (apply Rmult_le_compat_l; linarith).
    pose proof (hlow low) as gl.
    assert (m : (g - K * (1 - s)) * z ≤ (g - K * (1 - s)) * 0)
      by (apply Rmult_le_compat_l; linarith).
    assert (z1 : (g - K * (1 - s)) * 0 = 0) by cring_paths.
    linarith.
  - pose proof (exp_pos (- u)) as eu.
    destruct (Rle_lt_dec 0 z) as [z0 | z0].
    + pose proof (Rlt_le_incl _ _ (exp_pos (- (mup * u)))) as E0.
      pose proof (hmup z0) as E1.
      assert (m : g * z ≤ (1 + exp (- (mup * u))) * exp (- u) * z)
        by (apply Rmult_le_compat_r; [exact z0 | exact (hup z0)]).
      assert (e1 : (1 + exp (- (mup * u))) * exp (- u) * z
                   = K * ((1 + exp (- (mup * u))) * psi * exp (- s) * exp (- z) * z))
        by (rewrite hu; cring_paths).
      assert (g0 : / 2 ≤ 1 + exp (- (mup * u))) by linarith.
      assert (g1 : 1 + exp (- (mup * u)) ≤ 2) by linarith.
      assert (g2 : 1 - dl ≤ 1 + exp (- (mup * u))) by linarith.
      assert (g3 : 1 + exp (- (mup * u)) ≤ 1 + dl) by linarith.
      pose proof (stage_point_gamma K _ psi z s c dl hK hc0 hc1 hpsi0 hpsi1 hs0 hs1 hd0 he
                    g0 g1 (fun _ => (g2, g3))) as t.
      linarith.
    + pose proof (Rlt_le_incl _ _ (exp_pos (- (mum * u)))) as E0.
      pose proof (hmum1 high) as E1.
      pose proof (hum high) as gl.
      assert (m : (g - (1 - exp (- (mum * u))) * exp (- u)) * z
                  ≤ (g - (1 - exp (- (mum * u))) * exp (- u)) * 0)
        by (apply Rmult_le_compat_l; linarith).
      assert (z1 : (g - (1 - exp (- (mum * u))) * exp (- u)) * 0 = 0) by cring_paths.
      assert (e2 : (g - (1 - exp (- (mum * u))) * exp (- u)) * z
                   = g * z - (1 - exp (- (mum * u))) * exp (- u) * z) by cring_paths.
      assert (e1 : (1 - exp (- (mum * u))) * exp (- u) * z
                   = K * ((1 - exp (- (mum * u))) * psi * exp (- s) * exp (- z) * z))
        by (rewrite hu; cring_paths).
      assert (g0 : / 2 ≤ 1 - exp (- (mum * u))) by linarith.
      assert (g1 : 1 - exp (- (mum * u)) ≤ 2) by linarith.
      assert (g3 : 1 - exp (- (mum * u)) ≤ 1 + dl) by linarith.
      assert (g2 : - 3 ≤ z -> 1 - dl ≤ 1 - exp (- (mum * u)))
        by (intros h3; pose proof (hmum2 high h3); linarith).
      pose proof (stage_point_gamma K _ psi z s c dl hK hc0 hc1 hpsi0 hpsi1 hs0 hs1 hd0 he
                    g0 g1 (fun h3 => (g2 h3, g3))) as t.
      linarith.
Qed.

(** * 2. A point of [S_m⁺] *)

(** Eq. 88's steps (1)-(2): with [u = v + z], [v ≥ 0] and the upper
    tail bound for [z ≥ 0], [g z ≤ 2 e^{-v}]. *)
Theorem plus_point_le (g u v z mup : R) (hmup : 0 < mup) (hu : u = v + z) (hv : 0 ≤ v)
  (hg0 : 0 ≤ g) (hup : 0 ≤ z -> g ≤ (1 + exp (- (mup * u))) * exp (- u))
  : g * z ≤ 2 * exp (- v).
Proof.
  pose proof (exp_pos (- v)) as ev.
  destruct (Rle_lt_dec 0 z) as [z0 | z0].
  - assert (u0 : 0 ≤ mup * u) by (apply Rmult_le_pos; linarith).
    assert (E1 : exp (- (mup * u)) ≤ 1) by (rewrite <- exp_0; apply exp_le; linarith).
    pose proof (exp_pos (- u)) as eu.
    assert (m1 : g ≤ 2 * exp (- u)).
    { pose proof (hup z0) as h.
      assert (m : (1 + exp (- (mup * u))) * exp (- u) ≤ 2 * exp (- u))
        by (apply Rmult_le_compat_r; linarith).
      linarith. }
    assert (e1 : exp (- u) = exp (- v) * exp (- z))
      by (rewrite <- exp_plus; apply ap; rewrite hu; cring_paths).
    assert (m2 : g * z ≤ 2 * exp (- u) * z) by (apply Rmult_le_compat_r; assumption).
    pose proof (mul_exp_neg_le_one z) as y.
    assert (m3 : 2 * exp (- v) * (z * exp (- z)) ≤ 2 * exp (- v) * 1)
      by (apply Rmult_le_compat_l; [linarith | exact y]).
    assert (e2 : 2 * exp (- u) * z = 2 * exp (- v) * (z * exp (- z)))
      by (rewrite e1; cring_paths).
    linarith.
  - assert (m : g * z ≤ g * 0) by (apply Rmult_le_compat_l; linarith).
    assert (z1 : g * 0 = 0) by cring_paths.
    linarith.
Qed.

End Classical.
