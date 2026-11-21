(** A compact self-adjoint operator on a nonzero real inner product
    space has [‖T‖] or [−‖T‖] as an eigenvalue, with a unit eigenvector
    ([compact_selfadjoint_eigen]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.99 and the proof of 10.96, p. 326. Axler proves
    10.99 from 10.96 ([T*T − ‖T‖² I] is not invertible) and the Fredholm
    alternative 10.85, which is row (c) of the map. Here the sequence of
    10.96's proof is used directly: unit vectors [v_n] with
    [‖T‖ − ‖T v_n‖ < 1/(n+1)], chosen by dependent choice at [nat * V],
    satisfy [‖T² v_n − ‖T‖² v_n‖² ≤ ‖T‖² (‖T‖² − ‖T v_n‖²)]
    ([SelfAdjointDefect.square_defect_le]); compactness gives a subsequence along which
    [v_n] converges to a unit [e] with [T² e = ‖T‖² e]
    ([square_eigen]); and Axler's factorisation
    [T² − ‖T‖² I = (T − ‖T‖ I)(T + ‖T‖ I)] gives the eigenvector
    [T e + ‖T‖ e], or [e] itself when that is [0]. The space is a real
    inner product space, not assumed complete, and [T] is bounded as an
    argument ([CompactBounded.isboundedlinear_compact] supplies it for a
    compact linear [T]). "Nonzero" is a mere nonzero vector, and
    excluded middle decides [‖T‖ = 0] and [T e + ‖T‖ e = 0].

    Contents:
    1. Unit eigenvectors
    2. An eigenvector of [T²]
    3. The theorem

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
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import MonotoneSubsequence.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OperatorNorm.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import SelfAdjointDefect.

Local Open Scope hierarchy_scope.

Section Eigen.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  #[local] Instance open_eigen_V : Open V := open_metric (norm_dist (inner_norm ip)).

  (** * 1. Unit eigenvectors *)

  (** A nonzero eigenvector, scaled to norm [1]. *)
  Lemma eigen_unit (T : V -> V) `{!IsModuleHom (R := R) T} (a : R) (g : V) (hg : g <> 0)
      (hT : T g = scalar a g)
    : {e : V & prod (inner_norm ip e = 1) (T e = scalar a e)}.
  Proof.
    assert (hn : 0 < inner_norm ip g).
    { destruct (ordered_field_trichotomy 0 (inner_norm ip g)) as [[l | e] | l]; [exact l | |].
      - elim (hg (inner_norm_zero_eq ip g e^)).
      - elim (Rlt_not_le _ _ l (inner_norm_nonneg ip g)). }
    refine (scalar (/ inner_norm ip g) g; (_, _)).
    - rewrite (inner_norm_scalar ip), (Rabs_right _ (Rlt_le_incl _ _ (Rinv_pos _ hn))).
      cfield_paths. positivity.
    - rewrite (modulehom_scalar (R := R) T), hT, <- !(scalar_mult (R := R)).
      apply (ap (fun r => scalar r g)). cring_paths.
  Qed.

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T}.

  Local Notation a := (op_norm (inner_norm ip) (inner_norm ip) T).

  Context (sT : IsSelfAdjoint ip T).

  (** * 2. An eigenvector of [T²] *)

  (** A limit of unit vectors is a unit vector. *)
  Lemma unit_limit (u : nat -> V) (x : V) (hu : forall k, inner_norm ip (u k) = 1)
      (l : is_lim u eventually x)
    : inner_norm ip x = 1.
  Proof.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist (inner_norm ip)) u x) l) as h.
    destruct (ordered_field_trichotomy (inner_norm ip x) 1) as [[lt | e] | gt]; [| exact e |].
    - assert (he : 0 < 1 - inner_norm ip x) by linarith.
      pose proof (h _ he) as hN. strip_truncations. destruct hN as [N hN].
      pose proof (hN N (leq_refl N)) as d. unfold norm_dist in d.
      pose proof (normed_triangle_inv Rabs (inner_norm ip) (u N) x) as t.
      rewrite (normed_minus_sym Rabs (inner_norm ip) (u N) x), (hu N) in t.
      pose proof (Rle_abs (1 - inner_norm ip x)). linarith.
    - assert (he : 0 < inner_norm ip x - 1) by linarith.
      pose proof (h _ he) as hN. strip_truncations. destruct hN as [N hN].
      pose proof (hN N (leq_refl N)) as d. unfold norm_dist in d.
      pose proof (normed_triangle_inv Rabs (inner_norm ip) x (u N)) as t. rewrite (hu N) in t.
      pose proof (Rle_abs (inner_norm ip x - 1)). linarith.
  Qed.

  (** Along a subsequence on which [T v_n → w], the vectors [‖T‖² v_n]
      converge to [T w]. *)
  Lemma square_limit (ha : 0 < a) (v : nat -> V) (hv : forall k, inner_norm ip (v k) = 1)
      (hd : forall k, a - inner_norm ip (T (v k)) < / INR (S k)) (phi : nat -> nat)
      (hphi : increasing_index phi) (w : V) (lw : is_lim (fun k => T (v (phi k))) eventually w)
    : is_lim (fun k => scalar (a * a) (v (phi k))) eventually (T w).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist (inner_norm ip)) _ _)). intros e he.
    pose proof (is_lim_bounded_image Rabs (inner_norm ip) (inner_norm ip) T _ w lw) as lT.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist (inner_norm ip)) _ _) lT _
                  (Rhalf_pos e he)) as h1.
    assert (he' : 0 < e / 2 * (e / 2) / (a * a * (2 * a))) by positivity.
    pose proof (Rinv_INR_lt _ he') as h2.
    strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
    refine (tr ((N1 + N2)%nat; fun k hk => _)).
    pose proof (h1 k (leq_trans (leq_add_r N1 N2) hk)) as d1.
    pose proof (h2 (phi k) (leq_trans (leq_trans (leq_add_l N2 N1) hk)
                              (increasing_index_ge phi hphi k))) as d2.
    pose proof (square_defect_norm_lt ip T sT ha _ (hv (phi k)) _ (hd (phi k)) e he d2) as d3.
    pose proof (normed_minus_split Rabs (inner_norm ip) (T w) (T (T (v (phi k))))
                  (scalar (a * a) (v (phi k)))) as t.
    unfold norm_dist in *. pose proof (Rhalf_sum e). linarith.
  Qed.

  (** Undoing a nonzero scale. *)
  Lemma scalar_inv_scalar (c : R) (hc : c <> 0) (x : V) : scalar (/ c) (scalar c x) = x.
  Proof.
    rewrite <- (scalar_mult (R := R)).
    refine (ap (fun r => scalar r x) (_ : / c * c = one) @ scalar_one x). cfield_paths. exact hc.
  Qed.

  (** Unit vectors [v_n] with [‖T‖ − ‖T v_n‖ < 1/(n+1)] have a
      subsequence converging to a unit [e]; [T² e = ‖T‖² e]. *)
  Lemma square_eigen `{HasDependentChoice (nat * V)} (ha : 0 < a)
      (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
    : merely {e : V & prod (inner_norm ip e = 1) (T (T e) = scalar (a * a) e)}.
  Proof.
    pose proof (nat_choice_of_dependent_choice
                  (fun n v => Build_HProp (prod (inner_norm ip v = 1)
                                            (a - inner_norm ip (T v) < / INR (S n))))
                  (unit_near ip T ha)) as c.
    strip_truncations. pose (v := fun k => (c k).1).
    pose proof (cT v (tr ((1 : R); fun k => Rle_rewrite_l (fst (c k).2)^ (Rle_refl (1 : R))))) as s.
    strip_truncations. destruct s as [phi [hphi [w lw]]].
    pose proof (square_limit ha v (fun k => fst (c k).2) (fun k => snd (c k).2) phi hphi w lw)
      as l1.
    assert (haa : a * a <> 0) by positivity.
    pose proof (is_lim_norm_scalar Rabs (inner_norm ip) (/ (a * a)) _ _ l1) as l2.
    pose proof (transport (fun f => is_lim f eventually _)
                  (path_forall _ _ (fun k => scalar_inv_scalar _ haa (v (phi k)))) l2) as l3.
    refine (tr (scalar (/ (a * a)) (T w); (unit_limit _ _ (fun k => fst (c (phi k)).2) l3, _))).
    pose proof (is_lim_bounded_image Rabs (inner_norm ip) (inner_norm ip) T _ w lw) as m1.
    pose proof (is_lim_bounded_image Rabs (inner_norm ip) (inner_norm ip) (fun x => T (T x))
                  _ _ l3) as m2.
    refine (lim_unique (norm_dist (inner_norm ip)) _ _ _ m2 m1 @ _).
    rewrite <- (scalar_mult (R := R)).
    refine ((scalar_one _)^ @ ap (fun r => scalar r (T w)) (_ : one = a * a * / (a * a))).
    cfield_paths. positivity.
  Qed.

  (** * 3. The theorem *)

  (** Axler's factorisation: [(T − a)(T + a) e = 0], so [T e + a e] is
      an eigenvector for [a] unless it is [0]. *)
  Lemma eigen_of_square (e : V) (he : inner_norm ip e = 1) (hTe : T (T e) = scalar (a * a) e)
    : {e' : V & {lam : R & prod (prod (inner_norm ip e' = 1) (T e' = scalar lam e'))
                            ((lam = a) + (lam = - a))}}.
  Proof.
    destruct (LEM (inner_norm ip (T e + scalar a e) = 0) _) as [z | nz].
    - refine (e; (- a; ((he, _), inr idpath))).
      rewrite (scalar_neg_l (R := R)).
      exact (group_inv_unique (op := plus) _ _ (abgroup_comm _ _ @ inner_norm_zero_eq ip _ z)).
    - assert (nz' : T e + scalar a e <> 0).
      { intro z. apply nz. rewrite z. exact (inner_norm_zero ip). }
      assert (hg : T (T e + scalar a e) = scalar a (T e + scalar a e)).
      { rewrite (modulehom_plus (R := R) T), (modulehom_scalar (R := R) T), hTe,
          (scalar_plus_r (R := R)), <- (scalar_mult (R := R)).
        exact (abgroup_comm _ _). }
      destruct (eigen_unit T a _ nz' hg) as [e' [he' hTe']].
      exact (e'; (a; ((he', hTe'), inl idpath))).
  Qed.

  (** Axler's 10.99. *)
  Theorem compact_selfadjoint_eigen `{HasDependentChoice (nat * V)}
      (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T) (hV : merely {v : V & v <> 0})
    : merely {e : V & {lam : R & prod (prod (inner_norm ip e = 1) (T e = scalar lam e))
                                   ((lam = a) + (lam = - a))}}.
  Proof.
    destruct (ordered_field_trichotomy 0 a) as [[ha | ea] | ga].
    - refine (Trunc_functor (-1) _ (square_eigen ha cT)). intros [e [he hTe]].
      exact (eigen_of_square e he hTe).
    - strip_truncations. destruct hV as [v hv].
      assert (z : forall x, T x = 0).
      { intro x. apply (inner_norm_zero_eq ip). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
        refine (Rle_rewrite_r _ (op_norm_le Rabs (inner_norm ip) (inner_norm ip) T x)).
        rewrite <- ea. cring_paths. }
      destruct (eigen_unit T 0 v hv (z v @ (scalar_zero_l (R := R) v)^)) as [e [he hTe]].
      exact (tr (e; (0; ((he, hTe), inl ea)))).
    - elim (Rlt_not_le _ _ ga (op_norm_nonneg (inner_norm ip) (inner_norm ip) T)).
  Qed.

End Eigen.
