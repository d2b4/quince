(** The Jacobian at a point of an open subset of the half-space. It is the
    derivative of any differentiable map agreeing with the given map on [A] near
    that point, boundary points included ([HasHalfJacobian]). It is unique
    ([hashalfjacobian_unique]), since [A] contains a one-sided segment in each
    direction [e_j] for [j ≠ 0], and in [- e₀], so two functions agreeing on [A]
    have one partial there ([rpartial_half_unique]); it exists for a smooth map
    ([hashalfjacobian_of_smooth]) and obeys the chain rule
    ([hashalfjacobian_compose]).

    Original, over [Differential/HalfSpace], for Michor, *Topics in Differential
    Geometry* (2008), author's PDF, 10.10 (p. 129), whose matrix [du_αβ(x)] at a
    boundary point this makes precise.

    Contents:
    1. The Jacobian
    2. Uniqueness
    3. Existence and the chain rule

    Layer: Differential.
    Dependencies: CkOn, C1On, HalfSpace; Analysis Derivatives, FunctionLimits,
    FrechetDerivative, VecChainRule, PartialIncrement, DirectionalDerivative, OpenVec;
    LinearAlgebra DotProduct; Algebra Module, FreeModule, Matrix, MatrixRing; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Dist, MinMax;
    Hierarchy FinSets, Operations, Notations, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FunctionLimits FrechetDerivative
  DirectionalDerivative VecChainRule PartialIncrement OpenVec.
From Quince.Differential Require Import CkOn C1On HalfSpace.

Local Open Scope hierarchy_scope.

(** * 1. The Jacobian *)

(** [J] is the derivative at [y] of a map agreeing with [f] on [A] near [y]. *)
Definition HasHalfJacobian {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
  (f : fvec (R := R) n.+1 -> fvec (R := R) m) (y : fvec (R := R) n.+1)
  (J : matrix (R := R) m n.+1) : Type
  := merely {F : fvec (R := R) n.+1 -> fvec (R := R) m & {r : R
       & prod (0 < r) (prod (forall k, dot k k < r -> A (y + k) -> F (y + k) = f (y + k))
                        (HasDerivativeAt F y (matrix_apply J)))}}.

Example hashalfjacobian_at {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
  (f : fvec (R := R) n.+1 -> fvec (R := R) m) (y : fvec (R := R) n.+1)
  (J : matrix (R := R) m n.+1)
  : HasHalfJacobian A f y J
    = merely {F : fvec (R := R) n.+1 -> fvec (R := R) m & {r : R
        & prod (0 < r) (prod (forall k, dot k k < r -> A (y + k) -> F (y + k) = f (y + k))
                         (HasDerivativeAt F y (matrix_apply J)))}}
  := idpath.

Section HalfJacobian.

  Context `{ExcludedMiddle} `{Funext}.

  (** * 2. Uniqueness *)

  Lemma limit_le_frequent (q q' : R -> R) (l l' : R) (hq : limit_pt q 0 l) (hq' : limit_pt q' 0 l')
    (hf : forall d, 0 < d -> merely {t : R & prod (t <> 0) (prod (Rdist t 0 < d) (q t = q' t))})
    : l ≤ l'.
  Proof.
    apply Rle_of_lt_plus. intros eps pe.
    assert (p2 : 0 < eps / 2) by linarith.
    pose proof (hq _ p2) as h1. pose proof (hq' _ p2) as h2. strip_truncations.
    destruct h1 as [d1 [pd1 h1]], h2 as [d2 [pd2 h2]].
    pose proof (hf (Rmin d1 d2) (Rmin_pos _ _ pd1 pd2)) as ht. strip_truncations.
    destruct ht as [t [nt [dt et]]].
    pose proof (Rdist_lt_bounds _ _ _ (h1 t nt (Rlt_le_trans _ _ _ dt (Rmin_l _ _)))) as [b1 _].
    pose proof (Rdist_lt_bounds _ _ _ (h2 t nt (Rlt_le_trans _ _ _ dt (Rmin_r _ _)))) as [_ b2].
    rewrite et in b1. linarith.
  Qed.

  Lemma limit_eq_frequent (q q' : R -> R) (l l' : R) (hq : limit_pt q 0 l) (hq' : limit_pt q' 0 l')
    (hf : forall d, 0 < d -> merely {t : R & prod (t <> 0) (prod (Rdist t 0 < d) (q t = q' t))})
    : l = l'.
  Proof.
    apply Rle_antisym.
    - exact (limit_le_frequent q q' l l' hq hq' hf).
    - refine (limit_le_frequent q' q l' l hq' hq _).
      intros d pd. pose proof (hf d pd) as h. strip_truncations.
      destruct h as [t [nt [dt et]]]. exact (tr (t; (nt, (dt, et^)))).
  Qed.

  (** Two functions agreeing on [A] near [y] have one partial there: a line
      through [y] stays in the half-space on one side of [0]. *)
  Theorem rpartial_half_unique {n : nat} (A : fvec (R := R) n.+1 -> HProp)
    (oA : IsOpenHalf A) (f g : fvec (R := R) n.+1 -> R) (y : fvec (R := R) n.+1)
    (ay : A y) (j : Fin n.+1) (l l' : R) (r : R) (pr : 0 < r)
    (e : forall k, dot k k < r -> A (y + k) -> f (y + k) = g (y + k))
    (hf : rpartial f y j l) (hg : rpartial g y j l')
    : l = l'.
  Proof.
    pose proof (snd oA y ay) as hs. strip_truncations. destruct hs as [s [ps hs]].
    refine (limit_eq_frequent _ _ _ _ hf hg _).
    intros d pd.
    set (a := Rmin r s).
    assert (pa : 0 < a) by exact (Rmin_pos _ _ pr ps).
    set (b := Rmin d (Rmin 1 a)).
    assert (pb : 0 < b) by exact (Rmin_pos _ _ pd (Rmin_pos _ _ Rlt_0_1 pa)).
    (* a point [t] of the small ball, on the side of [0] that stays in the half-space *)
    assert (key : forall t : R, t <> 0 -> Rabs t < b
              -> y fin_zero + t * fbasis n.+1 j fin_zero ≤ 0
              -> merely {t : R & prod (t <> 0) (prod (Rdist t 0 < d)
                   ((f (y + scalar (0 + t) (fbasis n.+1 j))
                     - f (y + scalar 0 (fbasis n.+1 j))) / t
                    = (g (y + scalar (0 + t) (fbasis n.+1 j))
                       - g (y + scalar 0 (fbasis n.+1 j))) / t))}).
    { intros t nt ht hh. apply tr. exists t. refine (nt, (_, _)).
      - unfold Rdist. assert (e0 : t - 0 = t) by ring_paths. rewrite e0.
        exact (Rlt_le_trans _ _ _ ht (Rmin_l _ _)).
      - assert (h0 : forall u : R, u * u < a -> y fin_zero + u * fbasis n.+1 j fin_zero ≤ 0
                  -> f (y + scalar u (fbasis n.+1 j)) = g (y + scalar u (fbasis n.+1 j))).
        { intros u hu hu'.
          assert (hd : dot (scalar u (fbasis n.+1 j)) (scalar u (fbasis n.+1 j)) = u * u)
            by exact (dot_scalar_basis u j).
          pose proof (Rmin_l r s) as a1. pose proof (Rmin_r r s) as a2.
          assert (u1 : dot (scalar u (fbasis n.+1 j)) (scalar u (fbasis n.+1 j)) < s)
            by (rewrite hd; unfold a in hu; linarith).
          assert (u2 : dot (scalar u (fbasis n.+1 j)) (scalar u (fbasis n.+1 j)) < r)
            by (rewrite hd; unfold a in hu; linarith).
          exact (e _ u2 (hs _ u1 hu')). }
        assert (ht' : t * t < a).
        { refine (sq_lt_of_abs_lt t a pa (Rlt_le_trans _ _ _ ht (Rmin_r _ _))). }
        assert (z0 : (0 + t) = t :> R) by ring_paths.
        rewrite z0.
        assert (m0 : 0 * 0 < a).
        { assert (e0 : 0 * 0 = 0 :> R) by ring_paths. rewrite e0. exact pa. }
        rewrite (h0 t ht' hh).
        assert (hy0 : y fin_zero + 0 * fbasis n.+1 j fin_zero ≤ 0).
        { pose proof (fst oA y ay) as hy. change (y fin_zero ≤ 0) in hy.
          assert (e0 : y fin_zero + 0 * fbasis n.+1 j fin_zero = y fin_zero) by ring_paths.
          rewrite e0. exact hy. }
        rewrite (h0 0 m0 hy0). reflexivity. }
    pose proof (fst oA y ay) as hy. change (y fin_zero ≤ 0) in hy.
    assert (p2 : 0 < b / 2) by linarith.
    assert (l2 : b / 2 < b) by linarith.
    destruct (dec_paths j fin_zero) as [e' | ne].
    - refine (key (- (b / 2)) _ _ _).
      + intro z. linarith.
      + rewrite (Rabs_Ropp (b / 2)), (Rabs_pos_eq (b / 2) ltac:(linarith)). exact l2.
      + rewrite e'. assert (e1 : fbasis n.+1 fin_zero fin_zero = 1 :> R)
          by exact (kronecker_refl n.+1 fin_zero).
        rewrite e1. linarith.
    - refine (key (b / 2) _ _ _).
      + intro z. linarith.
      + rewrite (Rabs_pos_eq (b / 2) ltac:(linarith)). exact l2.
      + assert (e1 : fbasis n.+1 j fin_zero = 0 :> R)
          by exact (kronecker_neq n.+1 fin_zero j (fun p => ne p^)).
        rewrite e1. assert (e0 : y fin_zero + b / 2 * 0 = y fin_zero) by ring_paths.
        rewrite e0. exact hy.
  Qed.

  Theorem hashalfjacobian_unique {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
    (oA : IsOpenHalf A) (f : fvec (R := R) n.+1 -> fvec (R := R) m) (y : fvec (R := R) n.+1)
    (ay : A y) (J J' : matrix (R := R) m n.+1)
    (hJ : HasHalfJacobian A f y J) (hJ' : HasHalfJacobian A f y J')
    : J = J'.
  Proof.
    strip_truncations. destruct hJ as [F [r [pr [eF dF]]]], hJ' as [F' [r' [pr' [eF' dF']]]].
    apply path_forall; intro i; apply path_forall; intro j.
    refine (rpartial_half_unique A oA (fun z => F z i) (fun z => F' z i) y ay j _ _ (Rmin r r')
              (Rmin_pos _ _ pr pr') (fun k hk az => _)
              (rpartial_of_deriv F J y dF i j) (rpartial_of_deriv F' J' y dF' i j)).
    pose proof (Rmin_l r r') as a1. pose proof (Rmin_r r r') as a2.
    exact (ap (fun v => v i) (eF k ltac:(linarith) az @ (eF' k ltac:(linarith) az)^)).
  Qed.

  (** * 3. Existence and the chain rule *)

  Theorem hashalfjacobian_of_smooth {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
    (f : fvec (R := R) n.+1 -> fvec (R := R) m) (hf : IsSmoothHalf A f)
    (y : fvec (R := R) n.+1) (ay : A y)
    : merely {J : matrix (R := R) m n.+1 & HasHalfJacobian A f y J}.
  Proof.
    pose proof (hf y ay) as h. strip_truncations.
    destruct h as [W [F [[oW wy] [sF eF]]]].
    pose proof (oW y wy) as hr.
    pose proof (deriv_of_isckmapon W oW 0 F (fun i => issmoothon_isckon W _ (sF i) 1)) as hD.
    strip_truncations. destruct hr as [r [pr hr]], hD as [D [hD _]].
    apply tr. exists (D y). apply tr. exists F, r.
    exact (pr, (fun k hk ak => eF _ (hr k hk) ak, hD y wy)).
  Qed.

  Lemma hashalfjacobian_at_point {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
    (F f : fvec (R := R) n.+1 -> fvec (R := R) m) (y : fvec (R := R) n.+1) (ay : A y) (r : R)
    (pr : 0 < r) (e : forall k, dot k k < r -> A (y + k) -> F (y + k) = f (y + k))
    : F y = f y.
  Proof.
    assert (z : y + 0 = y)
      by (apply path_forall; intro i; change (y i + 0 = y i :> R); ring_paths).
    assert (h0 : dot (0 : fvec (R := R) n.+1) 0 < r) by (rewrite (dot_zero_l 0); exact pr).
    pose proof (e 0 h0 (transport A z^ ay)) as h. rewrite z in h. exact h.
  Qed.

  Theorem hashalfjacobian_compose {n m k : nat} (A : fvec (R := R) n.+1 -> HProp)
    (B : fvec (R := R) m.+1 -> HProp) (f : fvec (R := R) n.+1 -> fvec (R := R) m.+1)
    (g : fvec (R := R) m.+1 -> fvec (R := R) k) (hAB : forall y, A y -> B (f y))
    (y : fvec (R := R) n.+1) (ay : A y) (J : matrix (R := R) m.+1 n.+1)
    (K : matrix (R := R) k m.+1) (hJ : HasHalfJacobian A f y J) (hK : HasHalfJacobian B g (f y) K)
    : HasHalfJacobian A (fun z => g (f z)) y (matrix_mult K J).
  Proof.
    strip_truncations.
    destruct hJ as [F [r [pr [eF dF]]]], hK as [G [s [ps [eG dG]]]].
    pose proof (hashalfjacobian_at_point A F f y ay r pr eF) as e0.
    pose proof (deriv_continuous F y _ dF s ps) as hc. strip_truncations.
    destruct hc as [d [pd hc]].
    apply tr. exists (fun z => G (F z)), (Rmin r d).
    refine (Rmin_pos _ _ pr pd, (_, _)).
    - intros v hv av.
      pose proof (hc v (Rlt_le_trans _ _ _ hv (Rmin_r _ _))) as hd.
      rewrite (eF v (Rlt_le_trans _ _ _ hv (Rmin_l _ _)) av) in hd. rewrite e0 in hd.
      rewrite (eF v (Rlt_le_trans _ _ _ hv (Rmin_l _ _)) av).
      assert (z : f y + (f (y + v) - f y) = f (y + v)).
      { apply path_forall; intro i. change (f y i + (f (y + v) i - f y i) = f (y + v) i :> R).
        ring_paths. }
      pose proof (eG (f (y + v) - f y) hd (transport B z^ (hAB _ av))) as h.
      rewrite z in h. exact h.
    - assert (e1 : (fun v => matrix_apply K (matrix_apply J v)) = matrix_apply (matrix_mult K J)).
      { apply path_forall; intro v. exact (matrix_apply_mult K J v)^. }
      rewrite <- e1. rewrite <- e0 in dG.
      exact (deriv_compose F G y _ _ dF dG).
  Qed.

End HalfJacobian.
