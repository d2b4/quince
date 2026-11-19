(** Continuous real functions on a metric space. A map [f : X -> R]
    from a metric space is continuous, for the metric topology on [X]
    and [Topology/RealMetric]'s topology on [R], exactly when it is
    continuous in the epsilon-delta sense: for each [x] and [e > 0]
    some ball around [x] is sent within [e] of [f x]
    ([continuous_real_iff]). Constants are continuous, and so are sums,
    negations, differences, constant multiples, absolute values, maxima
    and minima of continuous functions. The set where one continuous
    function lies strictly below another is open ([open_lt]), so the
    rays of [R] are open ([open_R_gt], [open_R_lt]), and a
    continuous function is bounded on each compact subset
    ([continuous_bounded_on]), so on a compact space
    ([continuous_bounded]).

    Original; the statements are the textbook ones (Rudin, Principles of
    Mathematical Analysis, 4.9 and 4.15), with Mathlib's
    [Continuous.add], [Continuous.max] and [isOpen_lt] read for the
    shapes.

    Contents:
    1. The epsilon-delta form
    2. Constants, sums and multiples
    3. Absolute values, maxima and minima
    4. Strict-inequality sets
    5. Boundedness on a compact space
    6. Examples
    7. The open rays of [R]

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric MetricLimit RealMetric Compact MetricCompact.

Local Open Scope hierarchy_scope.

Section RealContinuous.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Existing Instance open_R.

  (** * 1. The epsilon-delta form *)

  Definition continuous_real_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (x : X) : Type
    := forall e : R, 0 < e
       -> merely {r : R & (0 < r) * (forall y, d x y < r -> Rabs (f y - f x) < e)}%type.

  Lemma continuous_real_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) : IsContinuous f <-> (forall x, continuous_real_at f x).
  Proof.
    split.
    - intros c x e p. pose proof (fst (continuous_at_metric_iff d Rdist f x)
                                     (fst (continuous_metric_iff d f) c x) e p) as h.
      strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
      exact (Rlt_rewrite_l (Rabs_minus_sym _ _) (h y b)).
    - intros c. apply (snd (continuous_metric_iff d f)). intros x.
      apply (snd (continuous_at_metric_iff d Rdist f x)). intros e p.
      pose proof (c x e p) as h. strip_truncations. destruct h as [r [q h]].
      refine (tr (r; (q, fun y b => _))).
      exact (Rlt_rewrite_l (Rabs_minus_sym _ _) (h y b)).
  Qed.

  (** Two moduli give a common one, their minimum. *)

  Lemma continuous_real_at_two `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (x : X) (cf : continuous_real_at f x)
    (cg : continuous_real_at g x) (e : R) (p : 0 < e)
    : merely {r : R & (0 < r) * (forall y, d x y < r
                                  -> (Rabs (f y - f x) < e) * (Rabs (g y - g x) < e))}%type.
  Proof.
    pose proof (cf e p) as hf. pose proof (cg e p) as hg. strip_truncations.
    destruct hf as [r1 [q1 hf]], hg as [r2 [q2 hg]].
    refine (tr (Rmin r1 r2; (Rmin_pos _ _ q1 q2, fun y b => _))).
    pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2).
    split; [apply hf | apply hg]; linarith.
  Qed.

  (** * 2. Constants, sums and multiples *)

  Lemma continuous_real_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) : IsContinuous (fun _ : X => c).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p. refine (tr (1; (Rlt_0_1, fun y _ => _))).
    assert (e1 : c - c = 0) by cring_paths. rewrite e1, Rabs_R0. exact p.
  Qed.

  Lemma continuous_real_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x + g x).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p.
    assert (p2 : 0 < e / 2) by linarith.
    pose proof (continuous_real_at_two f g x (fst (continuous_real_iff f) cf x)
                  (fst (continuous_real_iff g) cg x) (e / 2) p2) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    destruct (h y b) as [h1 h2].
    pose proof (Rabs_triang (f y - f x) (g y - g x)) as t.
    assert (e1 : f y + g y - (f x + g x) = f y - f x + (g y - g x)) by cring_paths.
    rewrite e1. linarith.
  Qed.

  Lemma continuous_real_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f) : IsContinuous (fun x => - f x).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p.
    pose proof (fst (continuous_real_iff f) cf x e p) as h. strip_truncations.
    destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    assert (e1 : - f y - - f x = - (f y - f x)) by cring_paths.
    rewrite e1, Rabs_Ropp. exact (h y b).
  Qed.

  Lemma continuous_real_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => f x - g x).
  Proof. exact (continuous_real_plus f _ cf (continuous_real_opp g cg)). Qed.

  Lemma continuous_real_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => c * f x).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p. pose proof (Rabs_pos c) as hc.
    assert (k : 0 < Rabs c + 1) by linarith.
    pose proof (fst (continuous_real_iff f) cf x (e / (Rabs c + 1)) (Rdiv_pos _ _ p k)) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    pose proof (Rmult_lt_compat_l _ _ _ k (h y b)) as h1.
    assert (e1 : (Rabs c + 1) * (e / (Rabs c + 1)) = e) by (cfield_paths; exact (Rlt_neq _ k)).
    assert (e2 : (Rabs c + 1) * Rabs (f y - f x) = Rabs c * Rabs (f y - f x) + Rabs (f y - f x))
      by cring_paths.
    assert (e3 : c * f y - c * f x = c * (f y - f x)) by cring_paths.
    rewrite e1, e2 in h1. rewrite e3, Rabs_mult. pose proof (Rabs_pos (f y - f x)). linarith.
  Qed.

  (** * 3. Absolute values, maxima and minima *)

  Lemma continuous_real_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f)
    : IsContinuous (fun x => Rabs (f x)).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p.
    pose proof (fst (continuous_real_iff f) cf x e p) as h. strip_truncations.
    destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    exact (Rle_lt_trans _ _ _ (Rabs_triang_inv2 (f y) (f x)) (h y b)).
  Qed.

  Lemma continuous_real_max `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => Rmax (f x) (g x)).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p.
    pose proof (continuous_real_at_two f g x (fst (continuous_real_iff f) cf x)
                  (fst (continuous_real_iff g) cg x) e p) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    destruct (h y b) as [h1 h2].
    destruct (Rabs_def2 _ _ h1) as [a1 a2], (Rabs_def2 _ _ h2) as [b1 b2].
    pose proof (Rmax_l (f x) (g x)). pose proof (Rmax_r (f x) (g x)).
    pose proof (Rmax_l (f y) (g y)). pose proof (Rmax_r (f y) (g y)).
    assert (u : Rmax (f y) (g y) < Rmax (f x) (g x) + e) by (apply Rmax_lub_lt; linarith).
    assert (v : Rmax (f x) (g x) < Rmax (f y) (g y) + e) by (apply Rmax_lub_lt; linarith).
    apply Rabs_def1; linarith.
  Qed.

  Lemma continuous_real_min `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
    : IsContinuous (fun x => Rmin (f x) (g x)).
  Proof.
    apply (snd (continuous_real_iff _)). intros x e p.
    pose proof (continuous_real_at_two f g x (fst (continuous_real_iff f) cf x)
                  (fst (continuous_real_iff g) cg x) e p) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    destruct (h y b) as [h1 h2].
    destruct (Rabs_def2 _ _ h1) as [a1 a2], (Rabs_def2 _ _ h2) as [b1 b2].
    pose proof (Rmin_l (f x) (g x)). pose proof (Rmin_r (f x) (g x)).
    pose proof (Rmin_l (f y) (g y)). pose proof (Rmin_r (f y) (g y)).
    assert (u : Rmin (f x) (g x) - e < Rmin (f y) (g y)) by (apply Rmin_glb_lt; linarith).
    assert (v : Rmin (f y) (g y) - e < Rmin (f x) (g x)) by (apply Rmin_glb_lt; linarith).
    apply Rabs_def1; linarith.
  Qed.

  (** * 4. Strict-inequality sets *)

  Lemma open_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : X -> R) (cu : IsContinuous u) (cv : IsContinuous v)
    : is_open (fun t => Build_HProp (u t < v t)).
  Proof.
    apply (open_of_locally d). intros t p. apply (snd (locally_metric_iff d t _)).
    assert (p2 : 0 < (v t - u t) / 2) by (cbn in p; linarith).
    pose proof (continuous_real_at_two u v t (fst (continuous_real_iff u) cu t)
                  (fst (continuous_real_iff v) cv t) _ p2) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    destruct (h y b) as [h1 h2].
    destruct (Rabs_def2 _ _ h1) as [a1 a2], (Rabs_def2 _ _ h2) as [b1 b2].
    cbn. linarith.
  Qed.

  (** * 5. Boundedness on a compact space *)

  (** The image of [K] is compact, so it lies in a ball around [0]. *)
  Theorem continuous_bounded_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f) (K : X -> HProp)
    (cK : IsCompact K)
    : merely {M : R & forall x, K x -> Rabs (f x) ≤ M}.
  Proof.
    pose proof (compact_bounded Rdist _ (compact_image f _ cK) 0) as e.
    strip_truncations. destruct e as [M s]. refine (tr (M; fun x k => _)).
    pose proof (s (f x) (tr (x; (k, idpath)))) as b. cbn in b.
    rewrite Rdist_sym, Rdist_0_r in b. exact (Rlt_le_incl _ _ b).
  Qed.

  Corollary continuous_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (cf : IsContinuous f)
    (cK : IsCompact (⊤ : X -> HProp))
    : merely {M : R & forall x, Rabs (f x) ≤ M}.
  Proof.
    pose proof (continuous_bounded_on f cf ⊤ cK) as e. strip_truncations.
    exact (tr (e.1; fun x => e.2 x tt)).
  Qed.

  (** * 6. Examples *)

  Example continuous_real_at_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) (x : X)
    : continuous_real_at f x
      = forall e : R, 0 < e
        -> merely {r : R & (0 < r) * (forall y, d x y < r -> Rabs (f y - f x) < e)}%type
    := idpath.

End RealContinuous.

(** * 7. The open rays of [R] *)

#[local] Existing Instance open_R.

Lemma open_R_gt `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (r : R) : is_open (fun y : R => Build_HProp (r < y)).
Proof.
  exact (open_lt Rdist (fun _ => r) idmap (continuous_real_const Rdist r) continuous_idmap).
Qed.

Lemma open_R_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (r : R) : is_open (fun y : R => Build_HProp (y < r)).
Proof.
  exact (open_lt Rdist idmap (fun _ => r) continuous_idmap (continuous_real_const Rdist r)).
Qed.
