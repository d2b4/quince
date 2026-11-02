(** Differentiation under the Lebesgue integral. Let [f s : X -> R] be
    integrable for every [s], derivable in [s] at each point with
    derivative [f' s], and let [|f' s| ≤ g] for an integrable [g] and
    every [s] within [delta] of [th]. Then [f' th] is integrable and
    [s ↦ ∫ f s] is derivable at [th] with derivative [∫ f' th]
    ([derivable_integral]). By the mean value theorem the difference
    quotients [(f (th + h) - f th) / h] are dominated by [g] for
    [|h| < delta] ([abs_increment_le_near]), so dominated convergence
    gives the limit along every sequence [h n → 0] avoiding [0]; and a
    limit along every such sequence is a limit ([limit_pt_of_seq]),
    with the sequence chosen by countable choice ([HasTrChoice 0 nat]).

    Original. The statement is that of Mathlib's
    [hasDerivAt_integral_of_dominated_loc_of_deriv_le]
    (Mathlib/Analysis/Calculus/ParametricIntegral.lean, commit
    56a0058), for real parameters, a bound on a ball and derivability
    everywhere; Mathlib proves it through Lipschitz bounds and the
    Fréchet form, here through sequences.

    Contents:
    1. A derivative bounded near a point
    2. Limits along sequences
    3. Differentiation under the integral

    Layer: Measure.
    Dependencies: DominatedConvergence, IntegralLinear, Integrable,
    Integral, MeasurableReal, Measure, ExtendedReal, Borel,
    MeasurableMap, SigmaAlgebra; Analysis Sequences, FunctionLimits,
    Continuity, Derivatives, MeanValue; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Dist, MinMax,
    Archimedean; Hierarchy Operations, Notations, Orders, Projective;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax
  Archimedean.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives MeanValue.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integral Integrable IntegralLinear DominatedConvergence.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section DerivableIntegral.

  Context `{ExcludedMiddle}.

  (** * 1. A derivative bounded near a point *)

  (** [|f y - f x| ≤ B |y - x|] for [x], [y] within [delta] of [th],
      when [|f'| ≤ B] there. *)
  Lemma abs_increment_le_near (f f' : R -> R) (hd : forall s, derivable_pt_lim f s (f' s))
    (th delta B : R) (hb : forall s, Rabs (s - th) < delta -> Rabs (f' s) ≤ B)
    (x y : R) (hx : Rabs (x - th) < delta) (hy : Rabs (y - th) < delta)
    : Rabs (f y - f x) ≤ B * Rabs (y - x).
  Proof.
    assert (key : forall a b, Rabs (a - th) < delta -> Rabs (b - th) < delta -> a ≤ b ->
              (f b - f a ≤ B * (b - a)) * (f a - f b ≤ B * (b - a))).
    { intros a b ha hb' ab.
      assert (bnd : forall s, a < s -> s < b -> Rabs (f' s) ≤ B).
      { intros s as_ sb. apply hb.
        destruct (Rabs_def2 _ _ ha) as [a1 a2]. destruct (Rabs_def2 _ _ hb') as [b1 b2].
        apply Rabs_def1; linarith. }
      split.
      - assert (n1 : forall s, a < s -> s < b -> 0 ≤ B * 1 - f' s).
        { intros s as_ sb. pose proof (Rle_trans _ _ _ (Rle_abs _) (bnd s as_ sb)). linarith. }
        pose proof (increasing_of_deriv_on (fun s => B * s - f s) (fun s => B * 1 - f' s) a b
          (fun s _ _ => derivable_pt_lim_plus _ _ s _ _
             (derivable_pt_lim_scal B idmap s 1 (derivable_pt_lim_id s))
             (derivable_pt_lim_opp f s _ (hd s)))
          n1 ab) as m.
        cbv beta in m. linarith.
      - assert (n1 : forall s, a < s -> s < b -> 0 ≤ B * 1 + f' s).
        { intros s as_ sb.
          pose proof (Rle_trans _ _ _ (Rle_rewrite_r (Rabs_Ropp _) (Rle_abs _)) (bnd s as_ sb)).
          linarith. }
        pose proof (increasing_of_deriv_on (fun s => B * s + f s) (fun s => B * 1 + f' s) a b
          (fun s _ _ => derivable_pt_lim_plus _ _ s _ _
             (derivable_pt_lim_scal B idmap s 1 (derivable_pt_lim_id s)) (hd s))
          n1 ab) as m.
        cbv beta in m. linarith. }
    destruct (Rle_lt_dec x y) as [xy | yx].
    - destruct (key x y hx hy xy) as [k1 k2]. rewrite (Rabs_pos_eq (y - x)) by linarith.
      apply Rabs_le; linarith.
    - destruct (key y x hy hx (Rlt_le_incl _ _ yx)) as [k1 k2].
      rewrite (Rabs_left (y - x)) by linarith.
      apply Rabs_le; linarith.
  Qed.

  (** * 2. Limits along sequences *)

  Lemma limit_pt_seq (f : R -> R) (x0 l : R) (hl : limit_pt f x0 l) (u : nat -> R)
    (hu : forall n, u n <> x0) (cu : Un_cv u x0) : Un_cv (fun n => f (u n)) l.
  Proof.
    intros eps he. pose proof (hl eps he) as h. strip_truncations. destruct h as [d [hd h]].
    pose proof (cu d hd) as c. strip_truncations. destruct c as [N c].
    exact (tr (N; fun n p => h (u n) (hu n) (c n p))).
  Qed.

  (** The converse, for sequences within [d] of [x0]: if the limit
      fails, countable choice picks a bad point within [min d (1/(n+1))]
      for each [n]. *)
  Lemma limit_pt_of_seq `{HasTrChoice 0 nat} (f : R -> R) (x0 l d : R) (hd : 0 < d)
    (h : forall u : nat -> R, (forall n, u n <> x0) -> (forall n, Rdist (u n) x0 < d) ->
         Un_cv u x0 -> Un_cv (fun n => f (u n)) l)
    : limit_pt f x0 l.
  Proof.
    intros eps he.
    destruct (LEM (near x0 (fun x => Rdist (f x) l < eps)) _) as [yes | no]; [exact yes |].
    apply Empty_rec.
    set (r := fun n : nat => Rmin d (/ INR n.+1)).
    assert (rpos : forall n, 0 < r n).
    { intro n. exact (Rmin_glb_lt _ _ _ hd (Rinv_pos _ (INR_S_pos n))). }
    pose (B := fun n => {x : R & ((0 < Rdist x x0) * (Rdist x x0 < r n)
                                  * (eps ≤ Rdist (f x) l))%type}).
    assert (hB : forall n, IsHSet (B n)) by (intro n; exact _).
    assert (bad : forall n, merely (B n)).
    { intro n. destruct (LEM (merely (B n)) _) as [b | nb]; [exact b |].
      apply Empty_rec, no, tr. exists (r n). refine (rpos n, fun x nx dx => _).
      assert (px : 0 < Rdist x x0).
      { destruct (Rle_lt_dec (Rdist x x0) 0) as [le0 | gt0]; [| exact gt0].
        apply Empty_rec, nx, (fst (Rdist_refl x x0)), (Rle_antisym _ _ le0 (Rabs_pos _)). }
      destruct (Rle_lt_dec eps (Rdist (f x) l)) as [ge | lt];
        [exact (Empty_rec (nb (tr (x; (px, dx, ge))))) | exact lt]. }
    refine (Trunc_rec (fun u : forall n, B n => _) (hasochoice B hB bad)).
    assert (c : Un_cv (fun n => f (u n).1) l).
    { apply (h (fun n => (u n).1)).
      - intros n e. pose proof (fst (fst (u n).2)) as p. rewrite e, Rdist_eq in p.
        exact (Rlt_irrefl _ p).
      - intro n. exact (Rlt_le_trans _ _ _ (snd (fst (u n).2)) (Rmin_l _ _)).
      - intros e' he'. pose proof (archimedes_inv e' he') as a. strip_truncations.
        destruct a as [N a]. refine (tr (N; fun n p => _)).
        refine (Rlt_trans _ _ _ (Rlt_le_trans _ _ _ (snd (fst (u n).2)) (Rmin_r _ _))
                  (Rle_lt_trans _ _ _ _ a)).
        exact (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le _ _ (leq_succ p))). }
    pose proof (c eps he) as cN. strip_truncations. destruct cN as [N cN].
    exact (Rlt_irrefl _ (Rle_lt_trans _ _ _ (snd (u N).2) (cN N (leq_refl N)))).
  Qed.

End DerivableIntegral.

(** * 3. Differentiation under the integral *)

Section Integral.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  Theorem derivable_integral (f f' : R -> X -> R) (th : R)
    (hf : forall s, IsIntegrable mu (f s))
    (hd : forall s x, derivable_pt_lim (fun u => f u x) s (f' s x))
    (g : X -> R) `{!IsIntegrable mu g} (delta : R) (hdelta : 0 < delta)
    (hdom : forall s x, Rabs (s - th) < delta -> Rabs (f' s x) ≤ g x)
    : IsIntegrable mu (f' th)
      * derivable_pt_lim (fun s => integral mu (f s)) th (integral mu (f' th)).
  Proof.
    (* the difference quotient, written as a scalar multiple *)
    pose (q := fun (h : R) (x : X) => / h * (f (th + h) x - f th x)).
    assert (qmeas : forall h, IsMeasurableMap (q h)).
    { intro h. unfold q. pose proof (integrable_measurable mu (f := f (th + h))).
      pose proof (integrable_measurable mu (f := f th)).
      apply measurable_real_scal, measurable_real_plus; [exact _ | apply measurable_real_opp; exact _]. }
    assert (qbound : forall h x, h <> 0 -> Rabs h < delta -> Rabs (q h x) ≤ g x).
    { intros h x h0 hh. unfold q.
      assert (z : Rabs (th - th) < delta).
      { change (Rdist th th < delta). rewrite Rdist_eq. exact hdelta. }
      assert (e : th + h - th = h) by ring_paths.
      assert (z' : Rabs (th + h - th) < delta) by (rewrite e; exact hh).
      pose proof (abs_increment_le_near (fun s => f s x) (fun s => f' s x) (fun s => hd s x) th delta
                    (g x) (fun s hs => hdom s x hs) th (th + h) z z') as a.
      cbv beta in a. rewrite e in a.
      rewrite Rabs_mult, (Rabs_inv _ h0).
      assert (ph : 0 < Rabs h) by exact (Rabs_pos_lt _ h0).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ph)) a) _).
      assert (e2 : / Rabs h * (g x * Rabs h) = g x) by (field_paths; exact (Rlt_Req_neq' _ ph)).
      rewrite e2. apply Rle_refl. }
    assert (qconv : forall u : nat -> R, (forall n, u n <> 0) -> Un_cv u 0 ->
                    forall x, Un_cv (fun n => q (u n) x) (f' th x)).
    { intros u hu cu x. refine (Un_cv_ext _ _ _ (fun n => _) (limit_pt_seq _ 0 _ (hd th x) u hu cu)).
      unfold q. cbv beta. ring_paths. }
    (* dominated convergence along one sequence *)
    assert (step : forall u : nat -> R, (forall n, u n <> 0) -> (forall n, Rdist (u n) 0 < delta) ->
              Un_cv u 0 ->
              IsIntegrable mu (f' th) * Un_cv (fun n => integral mu (q (u n))) (integral mu (f' th))).
    { intros u hu du cu.
      assert (hb : forall n x, Rabs (q (u n) x) ≤ g x).
      { intros n x. refine (qbound _ _ (hu n) _). rewrite <- Rdist_0_r. exact (du n). }
      exact (integrable_dominated_limit mu (fun n => q (u n)) (fun n => qmeas _) _ (qconv u hu cu) g hb,
             dominated_convergence mu (fun n => q (u n)) (fun n => qmeas _) _ (qconv u hu cu) g hb). }
    assert (qint : forall h, integral mu (q h) = (integral mu (f (th + h)) - integral mu (f th)) / h).
    { intro h. unfold q. pose proof (integrable_measurable mu (f := f (th + h))).
      pose proof (integrable_measurable mu (f := f th)).
      rewrite (integral_scal mu (/ h) (fun x => f (th + h) x - f th x)),
        (integral_minus mu (f (th + h)) (f th)).
      ring_paths. }
    (* one sequence, [min (delta / 2) (1 / (n + 1))], for integrability *)
    set (u0 := fun n : nat => Rmin (delta / 2) (/ INR n.+1)).
    assert (pu0 : forall n, 0 < u0 n).
    { intro n. apply Rmin_glb_lt; [linarith | exact (Rinv_pos _ (INR_S_pos n))]. }
    assert (hu0 : forall n, u0 n <> 0).
    { intros n e. pose proof (pu0 n) as p. rewrite e in p. exact (Rlt_irrefl _ p). }
    assert (du0 : forall n, Rdist (u0 n) 0 < delta).
    { intro n. rewrite Rdist_0_r, (Rabs_pos_eq _ (Rlt_le_incl _ _ (pu0 n))).
      pose proof (Rmin_l (delta / 2) (/ INR n.+1)).
      change (Rmin (delta / 2) (/ INR n.+1) < delta). linarith. }
    assert (cu0 : Un_cv u0 0).
    { intros e' he'. pose proof (archimedes_inv e' he') as a. strip_truncations.
      destruct a as [N a]. refine (tr (N; fun n p => _)).
      rewrite Rdist_0_r, (Rabs_pos_eq _ (Rlt_le_incl _ _ (pu0 n))).
      refine (Rle_lt_trans _ _ _ (Rle_trans _ _ _ (Rmin_r _ _) _) a).
      exact (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le _ _ (leq_succ p))). }
    refine (fst (step u0 hu0 du0 cu0), _).
    (* every sequence, for the derivative *)
    apply (limit_pt_of_seq _ 0 _ delta hdelta). intros u hu du cu.
    refine (Un_cv_ext _ _ _ (fun n => _) (snd (step u hu du cu))).
    rewrite qint. cbv beta. ring_paths.
  Qed.

End Integral.
