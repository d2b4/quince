(** Depth separation, in the [L¹] form. If [4 (w + 1)ᴸ ≤ 2ᵏ], every
    one-variable ReLU network of width at most [w] and depth at most
    [L + 1] is at [L¹] distance at least [1/64] from [Δᵏ⁺¹] on [[0, 1]]
    ([depth_separation_l1]), while [Δᵏ⁺¹] is a network of depth [k + 2]
    and width [3] ([depth_separation_l1_net]). The network has fewer
    than [2ᵏ⁻¹] knots (DeepLearning/DepthSeparation's [ffnet_knots]),
    so at least half of the [2ᵏ] cells of mesh [2⁻ᵏ] are free of them;
    on each, the network is affine and [Δᵏ⁺¹] a tent of height [1]
    (DeepLearning/Triangle's [tri_cell]), and DeepLearning/CellIntegral
    gives [2ᵏ⁻¹ · 2⁻ᵏ/32 = 1/64]. The integrand is piecewise linear, so
    integrable without excluded middle
    ([depth_separation_integrable], by DeepLearning/PwlIntegral).

    Original, following Telgarsky, *Deep learning theory lecture
    notes*, version 2021-10-27 v0.0-e7150f2d, section 5.2: Theorem 5.1,
    p. 35, which bounds the [L¹] distance by [1/32] for networks of at
    most [2ᴸ] nodes and [L] layers; here the widths are bounded
    uniformly, as in DeepLearning/DepthSeparation, and the constant
    comes from the cell count above.

    Contents:
    1. Depth separation in [L¹]

    Layer: DeepLearning.
    Dependencies: DeepLearning CellIntegral, PwlIntegral,
    DepthSeparation, Triangle, ReluRepresent, NetworkPiecewiseLinear,
    PiecewiseLinear, Feedforward; Analysis Integral; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, Pow, Archimedean; Numbers
    Linarith; Hierarchy List, Operations, Notations; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Integral.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear NetworkPiecewiseLinear
  ReluRepresent Triangle DepthSeparation PwlIntegral CellIntegral.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Depth separation in [L¹] *)

(** Depth separation, in the [L¹] form: if [4 (w + 1)ᴸ ≤ 2ᵏ], every
    one-variable ReLU network of width at most [w] and depth at most
    [L + 1] is at [L¹] distance at least [1/64] from [Δᵏ⁺¹] on
    [[0, 1]]. The network has fewer than [2ᵏ⁻¹] knots
    ([ffnet_knots]), so at least half of the [2ᵏ] cells of width
    [8d = 2⁻ᵏ] are free of them ([cells_integral]); on each such cell
    the network is affine and [Δᵏ⁺¹] a tent of height [1]
    ([tri_cell]), and [cell_bound] gives [d/4 = 2⁻ᵏ/32]. *)
Theorem depth_separation_l1 (w L k : nat)
  (hk : (nat_mul (nat_pow (S w) L) 4 <= nat_pow 2 k)%nat)
  (N : ffnet 1 1) (hw : ffnet_width_le N w) (hL : (ffnet_depth N <= S L)%nat)
  (pr : Riemann_integrable (fun x => Rabs (net1 N x - tri_iter (S k) x)) 0 1)
  : / (2 * 2 * 2 * 2 * 2 * 2) ≤ RiemannInt _ 0 1 pr.
Proof.
  destruct (ffnet_knots w L N hw hL 0 1) as [l [hpwl hlen]].
  set (P := pow 2 k).
  pose proof (pow_lt 2 k ltac:(linarith)) as hp. fold P in hp.
  assert (hn : 2 * INR (length l) + 4 ≤ P).
  { pose proof (INR_le _ _ hlen) as h1. pose proof (INR_le _ _ hk) as h2.
    rewrite INR_add, INR_mul_nat in h1. rewrite INR_mul_nat, (INR_nat_pow 2), INR_2 in h2.
    cbn [INR] in h1, h2. fold P in h2. linarith. }
  set (u := / (2 * 2)).
  assert (h4 : 0 < 2 * 2) by linarith.
  assert (hu0 : 0 < u) by (unfold u; apply Rinv_pos; linarith).
  assert (hu1 : u + u + u + u = 1) by (unfold u; field_paths; exact (Rlt_Req_neq' _ h4)).
  set (d := u * / (2 * P)).
  assert (h2P : 0 < 2 * P) by linarith.
  assert (hd : 0 < d) by (unfold d; apply Rmult_lt_0_compat; [exact hu0 | apply Rinv_pos; exact h2P]).
  assert (hdP : 2 * (d * P) = u)
    by (unfold d; field_paths; repeat split;
        first [exact (Rlt_Req_neq' _ hp) | exact (Rlt_Req_neq' _ Rlt_0_2)]).
  assert (hS : pow 2 (S k) = 2 * P) by exact (pow_S 2 k).
  set (phi := fun x => Rabs (net1 N x - tri_iter (S k) x)) in *.
  assert (hmain : (P - INR (length l)) * (d * u) ≤ RiemannInt phi 0 1 pr).
  { refine (cells_integral phi (d * u) (8 * d) _ _ (fun t => Rabs_pos _) k 0 l _ 1 _ pr).
    - exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hd) (Rlt_le_incl _ _ hu0)).
    - linarith.
    - (* one cell [[x, x + 8d]] free of knots *)
      intros j x y ex ey hj kf pr'. destruct (ey^). fold P in hj.
      assert (hxP : x * P = INR j).
      { rewrite ex. transitivity (INR j * (4 * (2 * (d * P)))); [ring_paths|].
        rewrite hdP. transitivity (INR j * (u + u + u + u)); [ring_paths|].
        rewrite hu1. ring_paths. }
      assert (hx0 : 0 ≤ x).
      { apply (Rmult_le_reg_r _ _ P hp). rewrite hxP.
        pose proof (INR_nonneg j). assert (e : 0 * P = 0) by ring_paths. rewrite e. linarith. }
      assert (hy1 : x + 8 * d ≤ 1).
      { apply (Rmult_le_reg_r _ _ P hp).
        assert (e : (x + 8 * d) * P = x * P + 4 * (2 * (d * P))) by ring_paths.
        rewrite e, hxP, hdP. assert (e' : 1 * P = P) by ring_paths. rewrite e'. linarith. }
      (* the cell, scaled by [2ᵏ⁺¹] *)
      assert (hsc_le : forall t a, t ≤ x + a * d -> t * (2 * P) ≤ 2 * INR j + a * u).
      { intros t a h. pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2P) h) as h'.
        assert (e : (x + a * d) * (2 * P) = 2 * (x * P) + a * (2 * (d * P))) by ring_paths.
        rewrite e, hxP, hdP in h'. exact h'. }
      assert (hsc_ge : forall t a, x + a * d ≤ t -> 2 * INR j + a * u ≤ t * (2 * P)).
      { intros t a h. pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2P) h) as h'.
        assert (e : (x + a * d) * (2 * P) = 2 * (x * P) + a * (2 * (d * P))) by ring_paths.
        rewrite e, hxP, hdP in h'. exact h'. }
      assert (hle1 : forall t, t ≤ x + 8 * d -> t * (2 * P) ≤ 2 * P).
      { intros t h. pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2P)
                                  (Rle_trans _ _ _ h hy1)) as h'.
        assert (e : 1 * (2 * P) = 2 * P) by ring_paths. rewrite e in h'. exact h'. }
      assert (hrise : forall t, x ≤ t -> t ≤ x + 4 * d
                      -> tri_iter (S k) t = t * (2 * P) - 2 * INR j).
      { intros t h1 h2.
        pose proof (hsc_ge t 0 ltac:(linarith)). pose proof (hsc_le t 4 h2).
        pose proof (hle1 t ltac:(linarith)).
        apply (fst (tri_cell (S k)) j); [linarith | linarith | rewrite hS; linarith |].
        rewrite hS. ring_paths. }
      assert (hfall : forall t, x + 4 * d ≤ t -> t ≤ x + 8 * d
                      -> tri_iter (S k) t = 1 - (t * (2 * P) - 2 * INR j - 1)).
      { intros t h1 h2.
        pose proof (hsc_ge t 4 h1). pose proof (hsc_le t 8 h2). pose proof (hle1 t h2).
        apply (snd (tri_cell (S k)) j); [linarith | linarith | rewrite hS; linarith |].
        rewrite hS. ring_paths. }
      apply (cell_bound (net1 N) (tri_iter (S k)) x d hd).
      + intros p t q h1 h2 h3 h5. refine (hpwl p t q _ h2 h3 _ _); [linarith | linarith |].
        intros s hs hps hsq. exact (kf s hs ltac:(linarith) ltac:(linarith)).
      + intros t h1 h2. rewrite (hrise t h1 ltac:(linarith)).
        pose proof (hsc_le t 1 ltac:(linarith)). linarith.
      + assert (hu2 : / 2 = u + u)
          by (unfold u; field_paths; split; [exact (Rlt_Req_neq' _ h4) | exact (Rlt_Req_neq' _ Rlt_0_2)]).
        rewrite hu2. intros t h1 h2.
        destruct (Rle_lt_dec t (x + 4 * d)) as [ht | ht].
        * rewrite (hrise t ltac:(linarith) ht). pose proof (hsc_ge t 3 h1). linarith.
        * rewrite (hfall t ltac:(linarith) ltac:(linarith)). pose proof (hsc_le t 5 h2). linarith.
      + intros t h1 h2. rewrite (hfall t ltac:(linarith) h2).
        pose proof (hsc_ge t 7 h1). linarith.
    - fold P. transitivity (4 * (2 * (d * P))); [rewrite hdP; linarith | ring_paths]. }
  assert (eP : P * (d * u) = / (2 * 2 * 2 * 2 * 2)).
  { unfold d, u. field_paths.
    assert (h32 : 0 < 2 * (2 * (2 * (2 * 2)))) by linarith.
    repeat split; first [exact (Rlt_Req_neq' _ hp) | exact (Rlt_Req_neq' _ Rlt_0_2)
      | exact (Rlt_Req_neq' _ h4) | exact (Rlt_Req_neq' _ h32)]. }
  assert (e64 : 2 * / (2 * 2 * 2 * 2 * 2 * 2) = / (2 * 2 * 2 * 2 * 2)).
  { assert (h32 : 0 < 2 * (2 * (2 * (2 * 2)))) by linarith.
    assert (h64 : 0 < 2 * (2 * (2 * (2 * (2 * 2))))) by linarith.
    field_paths. repeat split; first [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ h4)
      | exact (Rlt_Req_neq' _ h32) | exact (Rlt_Req_neq' _ h64)]. }
  pose proof (Rmult_le_compat_r (d * u) (2 * INR (length l)) P
                (Rmult_le_pos _ _ (Rlt_le_incl _ _ hd) (Rlt_le_incl _ _ hu0)) ltac:(linarith)) as hc.
  assert (e1 : (P - INR (length l)) * (d * u) = P * (d * u) - INR (length l) * (d * u)) by ring_paths.
  assert (e2 : 2 * INR (length l) * (d * u) = 2 * (INR (length l) * (d * u))) by ring_paths.
  rewrite e1 in hmain. rewrite e2 in hc. linarith.
Qed.

(** The integrand is piecewise linear, so integrable, with no excluded
    middle. *)
Lemma depth_separation_integrable (k : nat) (N : ffnet 1 1)
  : Riemann_integrable (fun x => Rabs (net1 N x - tri_iter (S k) x)) 0 1.
Proof.
  destruct (net1_pwl N 0 1) as [l1 h1].
  destruct (tri_iter_pwl (S k) 0 1) as [l2 h2].
  pose proof (pwl_plus_app _ _ 0 1 l1 l2 h1 (pwl_scal (-1) _ 0 1 l2 h2)) as h.
  assert (h' : IsPwlOn (fun x => net1 N x - tri_iter (S k) x) 0 1 (l1 ++ l2))
    by (refine (pwl_ext _ _ 0 1 _ (fun x => _) h); cbv beta; ring_paths).
  destruct (pwl_abs _ 0 1 _ h') as [l3 h3].
  exact (pwl_integrable _ l3 0 1 (Rlt_le_incl _ _ Rlt_0_1) h3).
Qed.

(** The separation with its witness: when [4 (w + 1)ᴸ ≤ 2ᵏ], a ReLU
    network of depth [k + 2] and width [3] is at [L¹] distance at least
    [1/64] on [[0, 1]] from every network of width at most [w] and
    depth at most [L + 1]. With [w = 3] it needs [k ≥ 2L + 2]. *)
Corollary depth_separation_l1_net `{Funext} (w L k : nat)
  (hk : (nat_mul (nat_pow (S w) L) 4 <= nat_pow 2 k)%nat)
  : {M : ffnet 1 1 & ((ffnet_depth M = S (S k)) * ffnet_width_le M 3
      * forall N : ffnet 1 1, ffnet_width_le N w -> (ffnet_depth N <= S L)%nat
        -> {pr : Riemann_integrable (fun x => Rabs (net1 N x - net1 M x)) 0 1
            & / (2 * 2 * 2 * 2 * 2 * 2) ≤ RiemannInt _ 0 1 pr})%type}.
Proof.
  destruct (tri_iter_net (S k)) as [M [[hd hw3] hM]].
  refine (M; ((hd, hw3), _)). intros N hw hL.
  assert (e : (fun x => Rabs (net1 N x - net1 M x)) = (fun x => Rabs (net1 N x - tri_iter (S k) x)))
    by (apply path_forall; intro x; rewrite hM; reflexivity).
  rewrite e.
  exact (depth_separation_integrable k N; depth_separation_l1 w L k hk N hw hL _).
Qed.
