(** The mean value inequality for curves. If [g : R -> F] has at each
    [t ∈ [0, 1]] a derivative [D t] with [‖D t 1‖ ≤ M], then
    [‖g t - g 0‖ ≤ M t] on [[0, 1]] ([mvi_curve]). MeanValueIneq carries it
    to segments of a normed space.

    The proof is a continuous induction, without an integral or a
    Hahn–Banach functional. Fix [ε > 0] and let [c] be the least upper
    bound of the [t] up to which [‖g s - g 0‖ ≤ (M + ε) s] holds. Below
    [c] the inequality holds, since a failure at [s] would make [s] an
    upper bound ([below_lub]). The derivative at [c] extends it to [c] and
    a little past it ([curve_increment]), so [c] cannot stop short of [1]
    ([mvi_curve_eps]). Each case split is on the order of two reals
    ([Rle_lt_dec]), under [ExcludedMiddle], and no choice is used: the least
    upper bound is data ([Reals/Completeness.completeness]).

    Original; a weaker form of C.-L. Wang's mean value theorem, *Banach
    Calculus*, lecture notes, National Taiwan University (dated 2012-04-26),
    2.2.3, p. 7, for a curve, read in the author's PDF on 2026-11-07: Wang bounds the
    increment by [‖f' (c)‖ ‖x - y‖] for some [c] on the segment, this file by
    a bound [M] on every derivative along it. The continuous induction is
    the route of docs/hints/23-calculus.md.

    Contents:
    1. The increment near a point
    2. Continuous induction
    3. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid CompleteField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Abs
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Analysis Require Import Sequences.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv FDerivChain.

Local Open Scope hierarchy_scope.

Section MeanValueCurve.

  Context {F : Type} `{Plus F} `{Zero F} `{Neg F} `{Scalar R F} (nF : F -> R).

  Section Curve.

    Context (g : R -> F) (D : R -> R -> F) (M : R) (hM : forall t, 0 ≤ t -> t ≤ 1 -> nF (D t 1) ≤ M).

    (** * 1. The increment near a point *)

    (** Near [c] the increment of [g] is at most [(M + ε) |s - c|]. *)
    Lemma curve_increment `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed0 : !IsNormed F nF}
        (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t (D t))
        (eps : R) (pe : 0 < eps) (c : R) (c0 : 0 ≤ c) (c1 : c ≤ 1)
      : merely {d : R & prod (0 < d)
          (forall s, Rabs (s - c) < d -> nF (g s - g c) ≤ (M + eps) * Rabs (s - c))}.
    Proof.
      destruct (hd c c0 c1) as [bl sm].
      refine (Trunc_functor (-1) _ (sm eps pe)). intros [d [pd hr]].
      refine (d; (pd, fun s hs => _)).
      pose proof (hr (s - c) hs) as b.
      pose proof (fremainder_split nF g c (D c) (s - c)) as e.
      assert (es : c + (s - c) = s) by cring_paths.
      rewrite es in e. rewrite e.
      assert (eD : D c (s - c) = scalar (s - c) (D c 1)).
      { rewrite <- (modulehom_scalar (D c)). apply ap. exact (Rmult_1_r _)^. }
      pose proof (normed_triangle (abs := Rabs) (nrm := nF) (fremainder g c (D c) (s - c))
                    (D c (s - c))) as t.
      rewrite eD, (normed_scalar (abs := Rabs) (nrm := nF)) in t.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (s - c)) (hM c c0 c1)) as bM.
      assert (k : (M + eps) * Rabs (s - c) = Rabs (s - c) * M + eps * Rabs (s - c))
        by cring_paths.
      rewrite k, eD. linarith.
    Qed.

    (** * 2. Continuous induction *)

    Section Eps.

      Context (eps : R) (pe : 0 < eps).

      Let P (t : R) : Type := nF (g t - g 0) ≤ (M + eps) * t.

      Let S (t : R) : HProp
        := Build_HProp (merely (prod (prod (0 ≤ t) (t ≤ 1)) (forall s, 0 ≤ s -> s ≤ t -> P s))).

      Lemma curve_start `{lem : ExcludedMiddle} `{ua : Univalence}
          `{IsNormed0 : !IsNormed F nF} (s : R) (s0 : 0 ≤ s) (s1 : s ≤ 0) : P s.
      Proof.
        unfold P. rewrite (Rle_antisym _ _ s1 s0), (group_inv_r (op := plus) (g 0)),
          (normed_norm_zero Rabs nF).
        linarith.
      Qed.

      (** A failure at [s] would make [s] an upper bound of [S]. *)
      Lemma below_lub `{lem : ExcludedMiddle} `{ua : Univalence}
          (c : R) (hc : is_lub_pred S c) (s : R) (s0 : 0 ≤ s) (sc : s < c) : P s.
      Proof.
        destruct (Rle_lt_dec (nF (g s - g 0)) ((M + eps) * s)) as [ok | bad]; [exact ok |].
        apply Empty_rec.
        assert (ub : is_upper_bound_pred S s).
        { intros u hu. refine (Trunc_rec _ hu). intros [[u0 u1] hP].
          destruct (Rle_lt_dec u s) as [us | su]; [exact us |].
          pose proof (hP s s0 (Rlt_le_incl _ _ su)) as q. unfold P in q. apply Empty_rec. linarith. }
        pose proof (snd hc s ub). linarith.
      Qed.

      Lemma mvi_curve_eps `{lem : ExcludedMiddle} `{ua : Univalence}
          `{IsNormed0 : !IsNormed F nF}
          (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t (D t))
          (t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1) : P t.
      Proof.
        assert (S0 : S 0).
        { refine (tr ((Rle_refl _, Rlt_le_incl _ _ Rlt_0_1), fun s s0 s1 => curve_start s s0 s1)). }
        assert (bd : bound S).
        { refine (tr (1; fun u hu => _)). refine (Trunc_rec _ hu). intros [[_ u1] _]. exact u1. }
        destruct (completeness S bd (tr (exist (fun x => S x) 0 S0))) as [c hc].
        pose proof (fst hc 0 S0) as c0.
        assert (c1 : c ≤ 1).
        { refine (snd hc 1 _). intros u hu. refine (Trunc_rec _ hu). intros [[_ u1] _]. exact u1. }
        refine (Trunc_rec _ (curve_increment hd eps pe c c0 c1)). intros [d [pd hd']].
        assert (Pc : P c).
        { destruct (Rle_lt_dec c 0) as [cn | cp]; [exact (curve_start c c0 cn) |].
          pose proof (Rmin_pos _ _ pd cp) as pm.
          set (h := Rmin d c / 2).
          assert (h0 : 0 < h) by (unfold h; linarith).
          assert (hdc : h < Rmin d c) by (unfold h; linarith).
          pose proof (Rlt_le_trans _ _ _ hdc (Rmin_l _ _)) as hd1.
          pose proof (Rlt_le_trans _ _ _ hdc (Rmin_r _ _)) as hc1.
          assert (sh : Rabs ((c - h) - c) = h).
          { assert (e : (c - h) - c = - h) by cring_paths.
            rewrite e, Rabs_Ropp. exact (Rabs_pos_eq _ (Rlt_le_incl _ _ h0)). }
          pose proof (below_lub c hc (c - h) ltac:(linarith) ltac:(linarith)) as Ps.
          pose proof (hd' (c - h) ltac:(rewrite sh; exact hd1)) as inc. rewrite sh in inc.
          pose proof (normed_minus_split Rabs nF (g c) (g (c - h)) (g 0)) as tri.
          rewrite (normed_minus_sym Rabs nF (g c) (g (c - h))) in tri.
          unfold P in Ps |- *.
          assert (k : (M + eps) * c = (M + eps) * (c - h) + (M + eps) * h) by cring_paths.
          rewrite k. linarith. }
        assert (fwd : forall s, 0 ≤ s -> s < c + d -> P s).
        { intros s s0 sd. destruct (Rle_lt_dec c s) as [cs | sc]; [| exact (below_lub c hc s s0 sc)].
          assert (sh : Rabs (s - c) = s - c) by (apply Rabs_pos_eq; linarith).
          pose proof (hd' s ltac:(rewrite sh; linarith)) as inc. rewrite sh in inc.
          pose proof (normed_minus_split Rabs nF (g s) (g c) (g 0)) as tri.
          unfold P in Pc |- *.
          assert (k : (M + eps) * s = (M + eps) * (s - c) + (M + eps) * c) by cring_paths.
          rewrite k. linarith. }
        destruct (Rle_lt_dec (c + d) t) as [far | near]; [| exact (fwd t t0 near)].
        apply Empty_rec.
        assert (Su : S (c + d / 2)).
        { refine (tr ((_, _), fun s s0 s1 => fwd s s0 _)); linarith. }
        pose proof (fst hc _ Su). linarith.
      Qed.

    End Eps.

    (** [‖g t - g 0‖ ≤ (M + ε) t ≤ M t + ε] for every [ε > 0]. *)
    Theorem mvi_curve `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed0 : !IsNormed F nF}
        (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t (D t))
        (t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1) : nF (g t - g 0) ≤ M * t.
    Proof.
      assert (e : nF (g t - g 0) - M * t ≤ 0).
      { apply Rle_0_epsilon. intros e pe.
        assert (pe2 : 0 < e / 2) by linarith.
        pose proof (mvi_curve_eps (e / 2) pe2 hd t t0 t1) as b.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe2) t1) as q.
        assert (k : (M + e / 2) * t = M * t + e / 2 * t) by cring_paths.
        cbn beta in b. rewrite k in b. linarith. }
      linarith.
    Qed.

  End Curve.

End MeanValueCurve.

(** * 3. Example *)

(** A constant curve has derivative [0], so its increments vanish. *)
Example mvi_curve_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1)
  : Rabs ((fun _ : R => c) t - (fun _ : R => c) 0) ≤ 0 * t
  := mvi_curve Rabs (fun _ => c) (fun _ _ => 0) 0 (fun _ _ _ => ltac:(rewrite Rabs_R0; exact (Rle_refl _)))
       (fun t _ _ => fderiv_const Rabs Rabs c t) t t0 t1.
