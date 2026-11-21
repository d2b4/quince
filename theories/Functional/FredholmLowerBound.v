(** For a compact [T] and [α ≠ 0], the map [T − α] is bounded below on
    the vectors orthogonal to every eigenvector for [α]: some [r > 0]
    has [‖f‖ ≤ r ‖T f − α f‖] for all such [f]
    ([compact_lower_bound]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), the claim 10.78 in the proof of 10.77, p. 317.
    Axler states it on [(null(T − αI))^⊥]; here that is the hypothesis
    [forall u, T u = α u -> ⟨f, u⟩ = 0], which needs no closed subspace.
    Axler's proof is followed: were the claim false, excluded middle
    gives for each [n] a unit [f_n] of that kind with
    [‖(T − α) f_n‖ < 1/(n+1)], chosen at once by countable choice
    ([HasTrChoice 0 nat]); compactness gives a subsequence with
    [T f_{n_k} → g], so [f_{n_k} → g/α], a unit eigenvector for [α]
    orthogonal to every [f_n], against [‖g/α − f_{n_k}‖ ≥ 1]. The space
    is a real inner product space, not assumed complete, and [T] is
    bounded as an argument.

    Contents:
    1. Unit vectors with a small defect
    2. The bound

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
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import Projective.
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
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import CompactEigen.
From Quince.Functional Require Import FredholmSeparated.

Local Open Scope hierarchy_scope.

Section LowerBound.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  #[local] Instance open_lower_V : Open V := open_metric (norm_dist (inner_norm ip)).

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T}
    (a : R) (ha : a <> 0).

  (** * 1. Unit vectors with a small defect *)

  (** [T − α] commutes with scalars. *)
  Lemma defect_scalar (c : R) (f : V)
    : T (scalar c f) - scalar a (scalar c f) = scalar c (T f - scalar a f).
  Proof.
    rewrite (modulehom_scalar (R := R) T), <- !(scalar_mult (R := R)), (scalar_plus_r (R := R)),
      (scalar_neg_r (R := R)), <- (scalar_mult (R := R)).
    refine (ap (fun r => _ - scalar r f) _). cring_paths.
  Qed.

  (** Without the bound, each [n] has a unit vector orthogonal to the
      eigenvectors with defect below [1/(n+1)]. *)
  Lemma small_defect_unit
      (nb : ~ merely {r : R & prod (0 < r) (forall f, (forall u, T u = scalar a u -> ip f u = 0)
                                -> inner_norm ip f ≤ r * inner_norm ip (T f - scalar a f))})
      (n : nat)
    : merely {e : V & prod (prod (forall u, T u = scalar a u -> ip e u = 0) (inner_norm ip e = 1))
                        (inner_norm ip (T e - scalar a e) < / INR (S n))}.
  Proof.
    destruct (LEM (merely {f : V & prod (forall u, T u = scalar a u -> ip f u = 0)
                       (INR (S n) * inner_norm ip (T f - scalar a f) < inner_norm ip f)}) _)
      as [m | nm].
    - strip_truncations. destruct m as [f [hf lt]]. apply tr.
      pose proof (INR_S_pos n) as hN. pose proof (inner_norm_nonneg ip (T f - scalar a f)).
      assert (hp : 0 < inner_norm ip f).
      { refine (Rle_lt_trans _ _ _ _ lt). positivity. }
      refine (scalar (/ inner_norm ip f) f; ((fun u hu => _, _), _)).
      + rewrite (inner_scalar_l ip), (hf u hu). cring_paths.
      + rewrite (inner_norm_scalar ip), (Rabs_right _ (Rlt_le_incl _ _ (Rinv_pos _ hp))).
        cfield_paths. positivity.
      + rewrite defect_scalar, (inner_norm_scalar ip),
          (Rabs_right _ (Rlt_le_incl _ _ (Rinv_pos _ hp))).
        apply (Rmult_lt_reg_l (INR (S n) * inner_norm ip f)); [positivity |].
        refine (Rlt_rewrite_l (_ : INR (S n) * inner_norm ip (T f - scalar a f) = _)
                  (Rlt_rewrite_r (_ : inner_norm ip f = _) lt)); cfield_paths; positivity.
    - elim nb. refine (tr (INR (S n); (INR_S_pos n, fun f hf => _))).
      destruct (ordered_field_trichotomy (INR (S n) * inner_norm ip (T f - scalar a f))
                  (inner_norm ip f)) as [[l | l] | l];
        [elim (nm (tr (f; (hf, l)))) | exact (Rle_rewrite_l l (Rle_refl _)) |
         exact (Rlt_le_incl _ _ l)].
  Qed.

  (** * 2. The bound *)

  (** Axler's claim 10.78. *)
  Theorem compact_lower_bound (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
    : merely {r : R & prod (0 < r) (forall f, (forall u, T u = scalar a u -> ip f u = 0)
                                   -> inner_norm ip f ≤ r * inner_norm ip (T f - scalar a f))}.
  Proof.
    destruct (LEM (merely {r : R & prod (0 < r) (forall f, (forall u, T u = scalar a u
                  -> ip f u = 0) -> inner_norm ip f ≤ r * inner_norm ip (T f - scalar a f))}) _)
      as [b | nb]; [exact b |].
    apply Empty_rec.
    pose (B := fun n => {e : V & prod (prod (forall u, T u = scalar a u -> ip e u = 0)
                                        (inner_norm ip e = 1))
                                  (inner_norm ip (T e - scalar a e) < / INR (S n))}).
    pose proof (ishset_metric (norm_dist (inner_norm ip))).
    assert (hB : forall n, IsHSet (B n)) by (intros n; exact _).
    pose proof (hasochoice B hB (small_defect_unit nb)) as c. strip_truncations.
    pose (e := fun k => (c k).1).
    pose proof (cT e (tr ((1 : R); fun k => Rle_rewrite_l (snd (fst (c k).2))^ (Rle_refl (1 : R)))))
      as s.
    strip_truncations. destruct s as [phi [hphi [g lg]]].
    (* [α f_{n_k} → g] *)
    assert (l1 : is_lim (fun k => scalar a (e (phi k))) eventually g).
    { apply (snd (is_lim_sequence_metric_iff (norm_dist (inner_norm ip)) _ _)). intros d hd.
      pose proof (fst (is_lim_sequence_metric_iff (norm_dist (inner_norm ip)) _ _) lg _
                    (Rhalf_pos d hd)) as h1.
      pose proof (Rinv_INR_lt _ (Rhalf_pos d hd)) as h2.
      strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
      refine (tr ((N1 + N2)%nat; fun k hk => _)).
      pose proof (h1 k (leq_trans (leq_add_r N1 N2) hk)) as d1.
      pose proof (h2 (phi k) (leq_trans (leq_trans (leq_add_l N2 N1) hk)
                                (increasing_index_ge phi hphi k))) as d2.
      pose proof (snd (c (phi k)).2
        : inner_norm ip (T (e (phi k)) - scalar a (e (phi k))) < _) as d3.
      pose proof (normed_minus_split Rabs (inner_norm ip) g (T (e (phi k)))
                    (scalar a (e (phi k)))) as t.
      unfold norm_dist in *. pose proof (Rhalf_sum d). linarith. }
    pose proof (is_lim_norm_scalar Rabs (inner_norm ip) (/ a) _ _ l1) as l2.
    pose proof (transport (fun f => is_lim f eventually _)
                  (path_forall _ _ (fun k => scalar_inv_scalar ip _ ha (e (phi k)))) l2) as l3.
    pose (h := scalar (/ a) g).
    pose proof (unit_limit ip _ h (fun k => snd (fst (c (phi k)).2)) l3) as hh.
    (* [h = g/α] is an eigenvector *)
    assert (Th : T h = scalar a h).
    { pose proof (is_lim_bounded_image Rabs (inner_norm ip) (inner_norm ip) T _ h l3) as m.
      refine (lim_unique (norm_dist (inner_norm ip)) _ _ _ m lg @ _).
      unfold h. rewrite <- (scalar_mult (R := R)).
      refine ((scalar_one _)^ @ ap (fun r => scalar r g) _). cfield_paths. exact ha. }
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist (inner_norm ip)) _ _) l3 _
                  (Rhalf_pos 1 Rlt_0_1)) as m. strip_truncations. destruct m as [N m].
    pose proof (m N (leq_refl N) : inner_norm ip (h - e (phi N)) < 1 / 2) as d1.
    assert (ho : ip h (- e (phi N)) = 0).
    { rewrite (inner_neg_r ip), (inner_sym ip), (fst (fst (c (phi N)).2) h Th). cring_paths. }
    pose proof (norm_ge_orthogonal_unit ip 1 h _ hh ho) as d2.
    rewrite (scalar_one h), Rabs_R1 in d2. pose proof (Rhalf_lt_self 1 Rlt_0_1). linarith.
  Qed.

End LowerBound.
