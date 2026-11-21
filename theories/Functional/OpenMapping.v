(** The open mapping theorem and the bounded inverse theorem: for a
    surjective bounded linear map [T] between Banach spaces, every point
    of some ball [B(0, e)] is [T v] for a [v] of norm at most some [C]
    ([open_mapping_ball]), so [T] maps open sets to open sets
    ([open_mapping]), and the inverse of a bijective one is bounded
    ([bounded_inverse]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 6.81 (Open Mapping Theorem) and its proof,
    pp. 186–187, and 6.83 (Bounded Inverse Theorem), p. 188. The first
    half of Axler's proof, to 6.82, is [OpenMappingBaire]'s
    [open_mapping_closure]: every [w] of norm [< e] is approximated by
    [T v] with [‖v‖ ≤ M]. Axler rescales it to every scale; here
    [approx_scaled] does, by a scalar [c] of absolute value [s] and a
    right inverse [d] of it, from [w = c (d w)] ([rescale_down]), and
    [preimage_scaled] rescales exact preimages in the same way. So the
    scalars are any ring with a surjective absolute value in which a
    scalar of positive absolute value has a right inverse
    ([scalar_right_inverses]), as in [R] ([scalar_right_inverses_R]),
    where Axler's are [R] or [C]. Axler's series [f = Σ f_k] is the
    sequence of its partial sums, chosen by staged dependent choice at
    [nat * V] ([succ_approx]): [‖g - T s_n‖ < e / 2^n] and
    [‖s_(n+1) - s_n‖ ≤ M / 2^n], so the partial sums are Cauchy
    ([iscauchy_half_steps]), their limit has norm at most [2M] and maps
    to [g]. Axler proves the bounded inverse theorem through the
    continuity of [T^(-1)]; here [open_mapping_ball] bounds [T^(-1)] on
    a sphere and [BoundedLinear]'s [bound_of_scaled] rescales the bound.
    Excluded middle is used throughout, and Baire's theorem takes
    dependent choice at [nat * (W * R)].

    Contents:
    1. Sequences with halving steps
    2. Rescaling
    3. Successive approximations
    4. The theorems
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Laws.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import PowLimit.
From Quince.Analysis Require Import LimitAlgebra.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import ClosedLimit.
From Quince.Topology Require Import LinearFunctional.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OpenMappingBaire.

Local Open Scope hierarchy_scope.

(** * 1. Sequences with halving steps *)

Section HalvingSteps.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  (** Steps of at most [M / 2^n] add up to at most [2M (2^(-n) - 2^(-m))]. *)
  Lemma dist_half_steps `{lem : ExcludedMiddle} `{ua : Univalence} (M : R) (u : nat -> X)
    (step : forall n, d (u n) (u (S n)) ≤ M * pow (/ 2) n) (n m : nat) (l : (n <= m)%nat)
    : d (u n) (u m) ≤ 2 * M * (pow (/ 2) n - pow (/ 2) m).
  Proof.
    induction l as [| m l IH].
    - rewrite dist_self. refine (Rle_rewrite_r (x := 0) _ (Rle_refl 0)). cring_paths.
    - pose proof (dist_tri (u n) (u m) (u (S m))). pose proof (step m).
      change (pow (/ 2) (S m)) with (/ 2 * pow (/ 2) m).
      assert (e : 2 * M * (pow (/ 2) n - / 2 * pow (/ 2) m)
                  = 2 * M * (pow (/ 2) n - pow (/ 2) m) + M * pow (/ 2) m).
      { cfield_paths. positivity. }
      rewrite e. linarith.
  Qed.

  Lemma iscauchy_half_steps `{lem : ExcludedMiddle} `{ua : Univalence} (M : R) (u : nat -> X)
    (step : forall n, d (u n) (u (S n)) ≤ M * pow (/ 2) n)
    : IsCauchy d u.
  Proof.
    assert (hM : 0 ≤ M).
    { pose proof (step 0%nat) as s0. pose proof (dist_nonneg d (u 0%nat) (u 1%nat)).
      rewrite pow_0 in s0. linarith. }
    intros eps heps.
    assert (h1 : 0 < / 2) by positivity. assert (h2 : / 2 < 1) by linarith.
    assert (conv : Un_cv (fun n => 4 * M * pow (/ 2) n) 0).
    { refine (transport (Un_cv _) _ (CV_scal (4 * M) _ 0 (pow_lt_1_zero_pos (/ 2) h1 h2))).
      cring_paths. }
    refine (Trunc_functor (-1) _ (conv eps heps)). intros [N h]. exists N. intros m k hm hk.
    pose proof (h N (leq_refl N)) as hN. unfold Rdist in hN.
    pose proof (Rle_abs (4 * M * pow (/ 2) N - 0)).
    pose proof (dist_half_steps M u step N m hm). pose proof (dist_half_steps M u step N k hk).
    pose proof (dist_tri (u m) (u N) (u k)). pose proof (dist_sym (u m) (u N)).
    assert (0 ≤ M * pow (/ 2) m) by (pose proof (pow_lt (/ 2) m h1); positivity).
    assert (0 ≤ M * pow (/ 2) k) by (pose proof (pow_lt (/ 2) k h1); positivity).
    linarith.
  Qed.

End HalvingSteps.

Section OpenMapping.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {V W : Type} `{Plus V, Zero V, Neg V, Scalar K V} `{Plus W, Zero W, Neg W, Scalar K W}
    (nV : V -> R) (nW : W -> R) `{!IsNormedModule V abs nV} `{!IsNormedModule W abs nW}.

  #[local] Instance open_V : Open V := open_metric (norm_dist nV).
  #[local] Instance open_W : Open W := open_metric (norm_dist nW).

  (** * 2. Rescaling *)

  (** A scalar of positive absolute value has a right inverse. *)
  Definition scalar_right_inverses : Type
    := forall c : K, 0 < abs c -> merely {d : K & c * d = 1}.

  (** For [nW w < e s]: a scalar [c] of absolute value [s] and a right
      inverse [d] of it, so that [w = c (d w)] and [nW (d w) < e]. *)
  Lemma rescale_down `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      (hinv : scalar_right_inverses) (e s : R) (hs : 0 < s) (w : W) (hw : nW w < e * s)
    : merely {c : K & {d : K & prod (abs c = s)
                (prod (scalar c (scalar d w) = w) (nW (scalar d w) < e))}}.
  Proof.
    pose proof (absval_surjective s hs) as a. strip_truncations. destruct a as [c hc].
    pose proof (hinv c ltac:(rewrite hc; exact hs)) as b. strip_truncations. destruct b as [d hcd].
    assert (wc : scalar c (scalar d w) = w).
    { rewrite <- (scalar_mult c d w), hcd. exact (scalar_one w). }
    refine (tr (c; (d; (hc, (wc, _))))).
    assert (nd : nW w = s * nW (scalar d w)).
    { rewrite <- hc, <- (normed_scalar c (scalar d w)), wc. reflexivity. }
    apply (Rmult_lt_reg_l s _ _ hs). rewrite <- nd. refine (Rlt_rewrite_r _ hw). cring_paths.
  Qed.

  (** The approximation on [B(0, e)] with bound [M] holds on [B(0, e s)]
      with bound [M s]: for [abs c = s] and [c d = 1], approximate
      [d w] and multiply by [c]. *)
  Lemma approx_scaled `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      (hinv : scalar_right_inverses) (T : V -> W) `{!IsModuleHom (R := K) T} (M e : R)
    (hT : approx_on_ball nV nW T M e) (s : R) (hs : 0 < s)
    : approx_on_ball nV nW T (M * s) (e * s).
  Proof.
    intros w hw eps heps.
    pose proof (rescale_down hinv e s hs w hw) as a. strip_truncations.
    destruct a as [c [d [hc [wc hd]]]].
    pose proof (hT _ hd (eps / s) (Rdiv_pos _ _ heps hs)) as a. strip_truncations.
    destruct a as [v [hv hvw]].
    refine (tr (scalar c v; (_, _))).
    - rewrite (normed_scalar c v), hc.
      exact (Rle_rewrite_r (Rmult_comm _ _) (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hs) hv)).
    - assert (eq : w - T (scalar c v) = scalar c (scalar d w - T v)).
      { rewrite (modulehom_scalar (R := K) T), (scalar_plus_r c), (scalar_neg_r c), wc.
        reflexivity. }
      rewrite eq, (normed_scalar c), hc.
      refine (Rlt_rewrite_r (y := s * (eps / s)) _ (Rmult_lt_compat_l _ _ _ hs hvw)).
      cfield_paths. positivity.
  Qed.

  (** Exact preimages on [B(0, e)] with bound [C] give exact preimages
      on [B(0, e s)] with bound [C s], in the same way. *)
  Lemma preimage_scaled `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      (hinv : scalar_right_inverses) (T : V -> W) `{!IsModuleHom (R := K) T} (C e : R)
    (hb : forall w, nW w < e -> merely {v : V & prod (nV v ≤ C) (T v = w)}) (s : R) (hs : 0 < s)
    : forall w, nW w < e * s -> merely {v : V & prod (nV v ≤ C * s) (T v = w)}.
  Proof.
    intros w hw.
    pose proof (rescale_down hinv e s hs w hw) as a. strip_truncations.
    destruct a as [c [d [hc [wc hd]]]].
    refine (Trunc_functor (-1) (fun vv => (scalar c vv.1; (_, _))) (hb _ hd)).
    - rewrite (normed_scalar c), hc.
      exact (Rle_rewrite_r (Rmult_comm _ _)
               (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hs) (fst vv.2))).
    - rewrite (modulehom_scalar (R := K) T), (snd vv.2). exact wc.
  Qed.

  (** * 3. Successive approximations *)

  (** One step: from [a] with [‖g - T a‖ < e / 2^n], a [b] within
      [M / 2^n] of [a] with [‖g - T b‖ < e / 2^(n+1)]. *)
  Definition approx_rel `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) (M e : R) (g : W) (n : nat) (a b : V)
    : HProp
    := Build_HProp (nW (g - T a) < e * pow (/ 2) n
                    -> prod (nW (g - T b) < e * pow (/ 2) (S n))
                            (norm_dist nV a b ≤ M * pow (/ 2) n)).

  Lemma succ_approx `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      `{HasDependentChoice (nat * V)} (hinv : scalar_right_inverses)
      (T : V -> W) `{!IsModuleHom (R := K) T} (M e : R) (hT : approx_on_ball nV nW T M e)
    (g : W) (hg : nW g < e)
    : merely {u : nat -> V & prod (u 0%nat = 0)
                (forall n, prod (nW (g - T (u n)) < e * pow (/ 2) n)
                                (norm_dist nV (u n) (u (S n)) ≤ M * pow (/ 2) n))}.
  Proof.
    assert (he : 0 < e) by (pose proof (normed_nonneg (nrm := nW) g); linarith).
    assert (tot : forall n a, merely {b : V & approx_rel T M e g n a b}).
    { intros n a. destruct (LEM (nW (g - T a) < e * pow (/ 2) n) _) as [i | ni].
      - assert (hq : 0 < pow (/ 2) n) by (apply pow_lt; positivity).
        assert (h2 : 0 < / 2) by positivity.
        assert (hen : 0 < e * pow (/ 2) (S n))
          by (pose proof (pow_lt (/ 2) (S n) h2); positivity).
        pose proof (approx_scaled hinv T M e hT (pow (/ 2) n) hq (g - T a) i _ hen) as a'.
        strip_truncations. destruct a' as [v [hv hvw]].
        refine (tr (a + v; fun _ => (_, _))).
        + rewrite (modulehom_plus (R := K) T).
          rewrite (abgroup_inv_op (op := plus) (T a) (T v)), (sg_assoc (op := plus)). exact hvw.
        + unfold norm_dist.
          rewrite (normed_minus_sym abs nV), (abgroup_comm a v),
            (group_op_inv_cancel_r (op := plus) v a).
          exact hv.
      - exact (tr (a; fun i => Empty_rec (ni i))). }
    pose proof (dependent_choice_staged (A := V) (approx_rel T M e g) tot 0) as dc.
    strip_truncations. destruct dc as [u [u0 hu]].
    assert (inv : forall n, nW (g - T (u n)) < e * pow (/ 2) n).
    { induction n as [| n IH].
      - rewrite u0, (modulehom_zero (R := K) T).
        refine (Rlt_rewrite_l
                  (ap nW (ap (plus g) (group_inv_unit (op := plus) (unit := 0) (inv := neg))
                          @ monoid_unit_r (op := plus) g))^ _).
        rewrite pow_0. refine (Rlt_rewrite_r _ hg). cring_paths.
      - exact (fst (hu n IH)). }
    exact (tr (u; (u0, fun n => (inv n, snd (hu n (inv n)))))).
  Qed.

  (** A limit of halving steps from [0] has norm at most [2M]. *)
  Lemma norm_lim_half_steps `{lem : ExcludedMiddle} `{ua : Univalence} (M : R) (u : nat -> V)
    (u0 : u 0%nat = 0) (step : forall n, norm_dist nV (u n) (u (S n)) ≤ M * pow (/ 2) n)
    (f : V) (lf : is_lim u eventually f)
    : nV f ≤ 2 * M.
  Proof.
    assert (hM : 0 ≤ M).
    { pose proof (step 0%nat) as s0. pose proof (dist_nonneg (norm_dist nV) (u 0%nat) (u 1%nat)).
      rewrite pow_0 in s0. linarith. }
    assert (du : forall n, norm_dist nV 0 (u n) < 2 * M + / INR (S n)).
    { intros n. pose proof (dist_half_steps (norm_dist nV) M u step 0 n (leq_zero_l n)) as h.
      rewrite u0, pow_0 in h. assert (h2 : 0 < / 2) by positivity. pose proof (pow_lt (/ 2) n h2).
      assert (0 < / INR (S n)) by positivity. assert (0 ≤ M * pow (/ 2) n) by positivity.
      linarith. }
    pose proof (lim_dist_le (norm_dist nV) 0 (2 * M) u du f lf) as h.
    unfold norm_dist in h. rewrite (monoid_unit_l (op := plus)), (normed_neg abs nV) in h. exact h.
  Qed.

  (** If [‖g - T u_n‖ < e / 2^n] and [u_n → f], then [T f = g]:
      [‖T f - g‖ ≤ c ‖f - u_n‖ + e / 2^n] for [T]'s bound [c]. *)
  Lemma lim_approx_image `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) `{!IsBoundedLinear (K := K) nV nW T} (e : R) (g : W) (u : nat -> V)
    (hu : forall n, nW (g - T (u n)) < e * pow (/ 2) n) (f : V) (lf : is_lim u eventually f)
    : T f = g.
  Proof.
    pose proof (bounded_const nV nW T) as bc.
    apply (dist_eq_small (norm_dist nW) (T f) g). intros eps heps.
    strip_truncations. destruct bc as [c [hc hb]].
    assert (he2 : 0 < eps / 2) by positivity.
    assert (he3 : 0 < eps / 2 * / (c + 1)) by (assert (0 < c + 1) by linarith; positivity).
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nV) u f) lf _ he3) as l1.
    assert (h1 : 0 < / 2) by positivity. assert (h2 : / 2 < 1) by linarith.
    assert (conv : Un_cv (fun n => e * pow (/ 2) n) 0).
    { refine (transport (Un_cv _) _ (CV_scal e _ 0 (pow_lt_1_zero_pos (/ 2) h1 h2))).
      cring_paths. }
    pose proof (conv _ he2) as l2. strip_truncations. destruct l1 as [N1 l1], l2 as [N2 l2].
    set (n := (N1 + N2)%nat).
    pose proof (l1 n (leq_add_r N1 N2)) as a1. pose proof (l2 n (leq_add_l N2 N1)) as a2.
    unfold Rdist in a2. pose proof (Rle_abs (e * pow (/ 2) n - 0)).
    pose proof (mult_lt_of_lt_div c (eps / 2) _ hc he2 a1).
    pose proof (hb (f - u n)) as a5. rewrite (modulehom_minus (R := K) T) in a5.
    pose proof (normed_minus_split abs nW (T f) (T (u n)) g) as a6.
    rewrite (normed_minus_sym abs nW (T (u n)) g) in a6.
    pose proof (hu n). unfold norm_dist in *. linarith.
  Qed.

  (** The limit of the successive approximations is a preimage of norm
      at most [2M]. *)
  Lemma approx_preimage `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      `{!IsComplete (norm_dist nV)} `{HasDependentChoice (nat * V)}
      (hinv : scalar_right_inverses) (T : V -> W) `{!IsBoundedLinear (K := K) nV nW T}
    (M e : R) (hT : approx_on_ball nV nW T M e) (g : W) (hg : nW g < e)
    : merely {f : V & prod (nV f ≤ 2 * M) (T f = g)}.
  Proof.
    pose proof (succ_approx hinv T M e hT g hg) as sa. strip_truncations.
    destruct sa as [u [u0 hu]].
    assert (step : forall n, norm_dist nV (u n) (u (S n)) ≤ M * pow (/ 2) n)
      by exact (fun n => snd (hu n)).
    destruct (lim_complete (norm_dist nV) u (iscauchy_half_steps (norm_dist nV) M u step))
      as [f lf].
    exact (tr (f; (norm_lim_half_steps M u u0 step f lf,
                   lim_approx_image T e g u (fun n => fst (hu n)) f lf))).
  Qed.

  (** * 4. The theorems *)

  (** Axler's [B(0, r/2) ⊆ T(B)], with [B(0, e)] and [T(C B)]. *)
  Theorem open_mapping_ball `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      `{!IsComplete (norm_dist nV)} `{!IsComplete (norm_dist nW)}
      `{HasDependentChoice (nat * V)} `{HasDependentChoice (nat * (W * R))}
      (hinv : scalar_right_inverses) (T : V -> W) `{!IsBoundedLinear (K := K) nV nW T}
    (sT : forall w, merely {v : V & T v = w})
    : merely {C : R & {e : R & prod (0 ≤ C) (prod (0 < e)
        (forall w, nW w < e -> merely {v : V & prod (nV v ≤ C) (T v = w)}))}}.
  Proof.
    pose proof (open_mapping_closure abs nV nW T sT) as oc. strip_truncations.
    destruct oc as [M [e [hM [he hT]]]].
    refine (tr (2 * M; (e; (_, (he, fun w hw => approx_preimage hinv T M e hT w hw))))).
    linarith.
  Qed.

  (** Axler's 6.81. *)
  Theorem open_mapping `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      `{!IsComplete (norm_dist nV)} `{!IsComplete (norm_dist nW)}
      `{HasDependentChoice (nat * V)} `{HasDependentChoice (nat * (W * R))}
      (hinv : scalar_right_inverses) (T : V -> W) `{!IsBoundedLinear (K := K) nV nW T}
    (sT : forall w, merely {v : V & T v = w}) (G : V -> HProp) (oG : is_open G)
    : is_open (fun w => Build_HProp (merely {v : V & prod (G v) (T v = w)})).
  Proof.
    pose proof (open_mapping_ball hinv T sT) as ob.
    apply (snd (open_metric_iff (norm_dist nW) _)). intros w iw. cbn in iw.
    strip_truncations. destruct ob as [C [e [hC [he hb]]]], iw as [v [gv tv]].
    pose proof (fst (open_metric_iff (norm_dist nV) G) oG v gv) as ov. strip_truncations.
    destruct ov as [a [ha sa]].
    assert (hs : 0 < a / (C + 1)) by (assert (0 < C + 1) by linarith; positivity).
    assert (hd : 0 < e * (a / (C + 1))) by positivity.
    refine (tr (e * (a / (C + 1)); (hd, _))).
    intros y hy. unfold ball, norm_dist in hy; cbn in hy. rewrite (normed_minus_sym abs nW) in hy.
    pose proof (preimage_scaled hinv T C e hb _ hs (y - w) hy) as pu. strip_truncations.
    destruct pu as [u [hu tu]].
    refine (tr (v + u; (sa _ _, _))).
    - unfold ball, norm_dist; cbn.
      rewrite (normed_minus_sym abs nV), (abgroup_comm v u),
        (group_op_inv_cancel_r (op := plus) u v).
      assert (eq : C * (a / (C + 1)) = a - a / (C + 1)) by (cfield_paths; positivity).
      linarith.
    - rewrite (modulehom_plus (R := K) T), tv, tu. exact (abgroup_op_inv_cancel (op := plus) w y).
  Qed.

  (** Axler's 6.83. *)
  Theorem bounded_inverse `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      `{!IsComplete (norm_dist nV)} `{!IsComplete (norm_dist nW)}
      `{HasDependentChoice (nat * V)} `{HasDependentChoice (nat * (W * R))}
      (hinv : scalar_right_inverses) (T : V -> W) `{!IsBoundedLinear (K := K) nV nW T}
    (S : W -> V) (hTS : forall w, T (S w) = w) (hST : forall v, S (T v) = v)
    : IsBoundedLinear (K := K) nW nV S.
  Proof.
    assert (hS : IsModuleHom (R := K) S).
    { constructor.
      - intros x y.
        exact (ap S (ap011 plus (hTS x)^ (hTS y)^ @ (modulehom_plus (R := K) T _ _)^) @ hST _).
      - intros r x.
        exact (ap S (ap (scalar r) (hTS x)^ @ (modulehom_scalar (R := K) T _ _)^) @ hST _). }
    pose proof (open_mapping_ball hinv T (fun w => tr (S w; hTS w))) as ob.
    apply Build_IsBoundedLinear; [exact hS |].
    strip_truncations. destruct ob as [C [e [hC [he hb]]]].
    assert (he2 : 0 < e / 2) by positivity.
    assert (sph : forall w, nW w = e / 2 -> nV (S w) ≤ C).
    { intros w hw. pose proof (hb w ltac:(rewrite hw; linarith)) as p. strip_truncations.
      destruct p as [f [hf tf]]. rewrite <- tf, hST. exact hf. }
    refine (tr (C * / (e / 2); (_, bound_of_scaled abs nW nV S (e / 2) C he2 sph))). positivity.
  Qed.

End OpenMapping.

(** * 5. Examples *)

(** The reals: a nonzero real has an inverse. *)
Lemma scalar_right_inverses_R `{lem : ExcludedMiddle} `{ua : Univalence}
  : scalar_right_inverses Rabs.
Proof.
  intros c hc. refine (tr (/ c; _)). cfield_paths. intro p. rewrite p, Rabs_R0 in hc. linarith.
Qed.

Example scalar_right_inverses_at `{lem : ExcludedMiddle} `{ua : Univalence}
  : scalar_right_inverses Rabs = forall c : R, 0 < Rabs c -> merely {d : R & c * d = 1}
  := idpath.

Example approx_rel_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {V W : Type} `{Plus V, Neg V, Plus W, Neg W}
    (nV : V -> R) (nW : W -> R) (T : V -> W) (M e : R) (g : W) (n : nat) (a b : V)
  : approx_rel nV nW T M e g n a b
    = Build_HProp (nW (g - T a) < e * pow (/ 2) n
                   -> prod (nW (g - T b) < e * pow (/ 2) (S n))
                           (norm_dist nV a b ≤ M * pow (/ 2) n))
  := idpath.
