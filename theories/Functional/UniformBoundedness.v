(** The principle of uniform boundedness: a family of bounded linear
    maps from a Banach space into a normed space, bounded at each
    vector, is bounded uniformly, by one constant for every map
    ([uniform_boundedness]), so its operator norms are bounded
    ([uniform_boundedness_op_norm]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 6.86 (Principle of Uniform Boundedness) and its
    proof, p. 190 (page rendered). As there, the level sets
    [V_n = {f : ‖T f‖ ≤ n for all T}] are closed ([closed_level_set],
    each [‖T ·‖] being continuous) and cover [V] ([level_set_cover]),
    so Baire's theorem, section 12's [Baire.baire_closed], gives one
    with a ball [B(h, r)] inside it. Axler bounds [‖T g‖ ≤ 2n / r] for
    [‖g‖ < 1] from [r g + h] and [h]; here [g + h] and [h], for [g] of
    norm [r / 2], bound [‖T g‖ ≤ 2n] ([ball_in_level_half]), and
    [BoundedLinear]'s [bound_of_scaled] rescales that to
    [‖T v‖ ≤ (4n / r) ‖v‖] ([ball_in_level_bound]): a constant twice
    Axler's, which the theorem does not see. The scalars are any ring with a surjective
    absolute value, as [R] and [C] are, where Axler's are [R] or [C].
    Axler's [V] Banach is [V] normed with its distance complete, which
    [Normed.IsBanachModule] gives. Baire's theorem takes dependent
    choice at [nat * (V * R)] and excluded middle; so does this one,
    which also uses excluded middle to decide whether a uniform bound
    exists: if none does, no level set contains a ball, against Baire's
    theorem.

    Contents:
    1. Level sets
    2. A ball in a level set bounds the family
    3. The theorem
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Laws.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import RealMetric.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import RealContinuous.
From Quince.Topology Require Import MetricClosed.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import LinearFunctional.
From Quince.Topology Require Import Baire.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OperatorNorm.

Local Open Scope hierarchy_scope.

Section UniformBoundedness.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {V W : Type} `{Plus V, Zero V, Neg V, Scalar K V} `{Plus W, Zero W, Neg W, Scalar K W}
    (nV : V -> R) (nW : W -> R) `{!IsNormedModule V abs nV} `{!IsNormedModule W abs nW}.

  #[local] Instance open_V : Open V := open_metric (norm_dist nV).
  #[local] Existing Instance open_R.

  (** * 1. Level sets *)

  (** Axler's [V_n]: the vectors at which every map of the family has
      norm at most [n]. *)
  Definition level_set `{ua : Univalence} {I : Type} (T : I -> V -> W) (n : nat) : V -> HProp
    := fun v => Build_HProp (forall i, nW (T i v) ≤ INR n).

  (** [v ↦ ‖A v‖] is continuous: it moves by at most [‖A (y - x)‖]. *)
  Lemma continuous_norm_image `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : V -> W) `{!IsBoundedLinear (K := K) nV nW A}
    : IsContinuous (fun v => nW (A v)).
  Proof.
    apply (snd (continuous_real_iff (norm_dist nV) _)). intros x e he.
    pose proof (bounded_const nV nW A) as b. strip_truncations. destruct b as [c [hc hb]].
    refine (tr (e / (c + 1); (Rdiv_pos _ _ he (ltac:(linarith) : 0 < c + 1), fun y hy => _))).
    pose proof (normed_triangle_inv abs nW (A y) (A x)) as t.
    rewrite <- (modulehom_minus (R := K) A) in t.
    pose proof (hb (y - x)) as h1. rewrite <- (normed_minus_sym abs nV x y) in h1.
    pose proof (mult_lt_of_lt_div c e _ hc he hy) as h2. unfold norm_dist in h2.
    exact (Rle_lt_trans _ _ _ (Rle_trans _ _ _ t h1) h2).
  Qed.

  Lemma closed_level_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {I : Type} (T : I -> V -> W) `{bT : forall i, IsBoundedLinear (K := K) nV nW (T i)}
    (n : nat)
    : closed (level_set T n).
  Proof.
    exact (closed_forall (norm_dist nV) (fun i v => Build_HProp (nW (T i v) ≤ INR n))
             (fun i => closed_sublevel (norm_dist nV) _ (continuous_norm_image (T i)) (INR n))).
  Qed.

  Lemma level_set_cover `{ua : Univalence} {I : Type} (T : I -> V -> W)
    (pb : forall v, merely {M : R & forall i, nW (T i v) ≤ M}) (v : V)
    : merely {n : nat & level_set T n v}.
  Proof.
    pose proof (pb v) as b. strip_truncations. destruct b as [M hM].
    refine (Trunc_functor (-1) (fun nm : {n : nat & M < INR n}
                                => (nm.1; fun i => Rle_trans _ _ _ (hM i) (Rlt_le_incl _ _ nm.2)))
              (archimedes M)).
  Qed.

  (** * 2. A ball in a level set bounds the family *)

  (** For [g] of norm [e / 2], [g + x] and [x] lie in the ball, so
      [‖T g‖ = ‖T (g + x) - T x‖ ≤ 2n]. *)
  Lemma ball_in_level_half `{lem : ExcludedMiddle} `{ua : Univalence}
      {I : Type} (T : I -> V -> W) `{hT : forall i, IsModuleHom (R := K) (T i)}
    (n : nat) (x : V) (e : R) (he : 0 < e)
    (hs : subset (ball (norm_dist nV) x e) (level_set T n))
    (i : I) (g : V) (hg : nV g = e / 2)
    : nW (T i g) ≤ 2 * INR n.
  Proof.
    assert (inb : forall y, nV (y - x) < e -> level_set T n y).
    { intros y hy. apply hs. unfold ball, norm_dist; cbn.
      rewrite (normed_minus_sym abs nV x y). exact hy. }
    pose proof (inb x ltac:(rewrite (group_inv_r (op := plus) x), (normed_norm_zero abs nV);
                            exact he) i) as h0.
    pose proof (inb (g + x) ltac:(rewrite (group_op_inv_cancel_r (op := plus) g x), hg;
                                  pose proof (Rdiv_pos _ _ he Rlt_0_2); linarith) i) as h1.
    assert (eg : T i g = T i (g + x) - T i x).
    { rewrite <- (modulehom_minus (R := K) (T i)).
      exact (ap (T i) (group_op_inv_cancel_r (op := plus) g x)^). }
    rewrite eg.
    pose proof (normed_triangle (abs := abs) (nrm := nW) (T i (g + x)) (- T i x)) as t.
    rewrite (normed_neg abs nW) in t. cbn in h0, h1. linarith.
  Qed.

  (** [bound_of_scaled] rescales the bound on the vectors of norm
      [e / 2]. *)
  Lemma ball_in_level_bound `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsAbsSurjective abs}
      {I : Type} (T : I -> V -> W) `{hT : forall i, IsModuleHom (R := K) (T i)}
    (n : nat) (x : V) (e : R) (he : 0 < e)
    (hs : subset (ball (norm_dist nV) x e) (level_set T n))
    : forall i v, nW (T i v) ≤ 4 * INR n / e * nV v.
  Proof.
    intros i v.
    pose proof (bound_of_scaled abs nV nW (T i) (e / 2) (2 * INR n) (Rdiv_pos _ _ he Rlt_0_2)
                  (ball_in_level_half T n x e he hs i) v) as h.
    refine (Rle_rewrite_r _ h). apply (ap (fun c => c * nV v)).
    cfield_paths. repeat split; positivity.
  Qed.

  (** * 3. The theorem *)

  (** Were there no uniform bound, no level set would contain a ball,
      against Baire's theorem. *)
  Theorem uniform_boundedness `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsAbsSurjective abs} `{!IsComplete (norm_dist nV)} `{HasDependentChoice (nat * (V * R))}
      {I : Type} (T : I -> V -> W) `{bT : forall i, IsBoundedLinear (K := K) nV nW (T i)}
    (pb : forall v, merely {M : R & forall i, nW (T i v) ≤ M})
    : merely {M : R & prod (0 ≤ M) (forall i v, nW (T i v) ≤ M * nV v)}.
  Proof.
    destruct (LEM (merely {M : R & prod (0 ≤ M) (forall i v, nW (T i v) ≤ M * nV v)}) _)
      as [y | no]; [exact y |].
    apply Empty_rec.
    refine (baire_closed (norm_dist nV) (tr 0) (level_set T) (closed_level_set T) _
              (level_set_cover T pb)).
    intros n x e he hs. apply no.
    refine (tr (4 * INR n / e; (_, ball_in_level_bound T n x e he hs))).
    pose proof (INR_nonneg n). pose proof (Rlt_le_incl _ _ he). positivity.
  Qed.

  (** Axler's form: the operator norms of the family are bounded. *)
  Corollary uniform_boundedness_op_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsAbsSurjective abs} `{!IsComplete (norm_dist nV)} `{HasDependentChoice (nat * (V * R))}
      {I : Type} (T : I -> V -> W) `{bT : forall i, IsBoundedLinear (K := K) nV nW (T i)}
    (pb : forall v, merely {M : R & forall i, nW (T i v) ≤ M})
    : merely {M : R & forall i, op_norm nV nW (T i) ≤ M}.
  Proof.
    refine (Trunc_functor (-1) _ (uniform_boundedness T pb)). intros [M [hM b]].
    exact (M; fun i => op_norm_least nV nW (T i) M hM (b i)).
  Qed.

End UniformBoundedness.

(** * 4. Examples *)

Example level_set_at `{ua : Univalence} {V W : Type} (nW : W -> R) {I : Type} (T : I -> V -> W)
    (n : nat) (v : V)
  : level_set nW T n v = Build_HProp (forall i, nW (T i v) ≤ INR n)
  := idpath.
