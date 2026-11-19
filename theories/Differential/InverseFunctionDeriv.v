(** The local inverse of the inverse function theorem is Lipschitz and
    differentiable. Let [g = ift_inverse] (InverseFunction), the fixed
    point of [φ_y x = B (y - (f x - A x))] in the ball [‖x - x₀‖ ≤ r], for
    [‖y - f x₀‖ ≤ s]. It sends [f x₀] to [x₀] ([ift_inverse_center]).

    Since [φ_y] halves distances and [φ_y x - φ_{y'} x = B (y - y')],
    [‖g y - g y'‖ ≤ ½ ‖g y - g y'‖ + K ‖y - y'‖], so
    [‖g y - g y'‖ ≤ 2 K ‖y - y'‖] ([inverse_function_lipschitz]). At
    [y = f x₀ + k], the remainder [g y - x₀ - B k] is
    [φ_y (g y) - φ_y x₀ = B ((f x₀ - A x₀) - (f (g y) - A (g y)))]; strict
    differentiability makes it [ε ‖g y - x₀‖]-small, and the Lipschitz
    bound turns that into [2 K ε ‖k‖], so [B] is the derivative of [g] at
    [f x₀] ([inverse_function_deriv]).

    No excluded middle and no choice are used.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), 3.2, p. 11, read in the author's PDF on 2026-11-07, the case
    [b = f x₀] of his [(f⁻¹)' (b) = f' (f⁻¹ (b))⁻¹]: he proves it at every
    [b] of the ball, with [f⁻¹] of class [Cᵖ], and this file at [f x₀]
    only. The Lipschitz bound is his [|x₁ - x₂| < 2 |y₁ - y₂|], with [K]
    for the norm of [f' (x₀)⁻¹].

    Contents:
    1. The centre and the fixed points
    2. The Lipschitz bound
    3. The derivative
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv StrictDeriv InverseFunction.

Local Open Scope hierarchy_scope.

Section Telescope.

  Context {G : Type} `{Plus G, Zero G, Neg G} `{!IsAbGroup (A := G) plus zero neg}.

  Lemma minus_telescope (u v w : G) : u - w = (u - v) + (v - w).
  Proof.
    symmetry. rewrite <- (sg_assoc (op := plus) u). apply ap.
    exact (group_inv_op_cancel_l (op := plus) _ _).
  Qed.

  Lemma plus_minus_cancel_l (a k : G) : (a + k) - a = k.
  Proof.
    rewrite (abgroup_comm (op := plus) a k). exact (group_op_inv_cancel_r (op := plus) _ _).
  Qed.

End Telescope.

Section InverseFunctionDeriv.

  Context `{Funext} {E F : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} (nE : E -> R) (nF : F -> R) (f : E -> F) (A : E -> F) (B : F -> E)
    `{!IsBoundedLinear (K := R) nE nF A} `{!IsBoundedLinear (K := R) nF nE B}
    (hBA : forall v, B (A v) = v) (hAB : forall w, A (B w) = w) (KB : R) (hK0 : 0 ≤ KB)
    (hK : forall w, nE (B w) ≤ KB * nF w) (x0 : E) (r : R) (pr : 0 < r).

  Local Notation g hr := (ift_inverse nE nF f A B hBA KB hK0 hK x0 r pr hr : F -> E).
  Let s `{lem : ExcludedMiddle} `{ua : Univalence} : R := ift_radius KB r.
  Local Notation spec hr := (ift_inverse_spec nE nF f A B hBA hAB KB hK0 hK x0 r pr hr).

  (** * 1. The centre and the fixed points *)

  Lemma ift_inverse_center `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} `{IsNormed0 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      : (g hr) (f x0) = x0.
  Proof.
    assert (h0 : nF (f x0 - f x0) ≤ s).
    { rewrite (group_inv_r (op := plus) (f x0)), (normed_norm_zero Rabs nF).
      exact (Rlt_le_incl _ _ (ift_radius_pos KB hK0 r pr)). }
    assert (c0 : nE (x0 - x0) ≤ r).
    { rewrite (group_inv_r (op := plus) x0), (normed_norm_zero Rabs nE).
      exact (Rlt_le_incl _ _ pr). }
    exact (snd ((spec hr) (f x0) h0) x0 c0 idpath)^.
  Qed.

  Lemma ift_inverse_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} `{IsNormed0 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (y : F) (hy : nF (y - f x0) ≤ s)
    : ift_step f A B y ((g hr) y) = (g hr) y.
  Proof. exact (ift_step_of_fixed nF f A B hBA y ((g hr) y) (snd (fst ((spec hr) y hy)))). Qed.

  (** * 2. The Lipschitz bound *)

  Theorem inverse_function_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} `{IsNormed0 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (y y' : F) (hy : nF (y - f x0) ≤ s)
    (hy' : nF (y' - f x0) ≤ s)
    : nE ((g hr) y - (g hr) y') ≤ 2 * KB * nF (y - y').
  Proof.
    pose proof (ift_step_half nE nF f A B KB hK0 hK x0 r pr hr y ((g hr) y) ((g hr) y')
                  (fst (fst ((spec hr) y hy))) (fst (fst ((spec hr) y' hy')))) as b1.
    pose proof (hK (y - y')) as b2.
    rewrite <- (ift_step_shift nE nF f A B y y' ((g hr) y')) in b2.
    pose proof (normed_minus_split Rabs nE (ift_step f A B y ((g hr) y)) (ift_step f A B y ((g hr) y'))
                  (ift_step f A B y' ((g hr) y'))) as tri.
    rewrite (ift_inverse_fixed hr y hy) in tri, b1.
    rewrite (ift_inverse_fixed hr y' hy') in tri, b2.
    linarith.
  Qed.

  (** * 3. The derivative *)

  Theorem inverse_function_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} `{IsNormed0 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (hs : IsStrictAt nE nF f A x0) : HasFDerivAt nF nE (g hr) (f x0) B.
  Proof.
    refine (_, fun eps pe => _).
    assert (pc : 0 < 2 * (KB * KB) + 1).
    { pose proof (Rmult_le_compat_l _ _ _ hK0 hK0) as q.
      assert (e0 : KB * 0 = 0) by cring_paths. rewrite e0 in q. linarith. }
    pose proof (Rdiv_pos _ _ pe pc) as pe'.
    set (eps' := eps / (2 * (KB * KB) + 1)) in *.
    assert (e : (2 * (KB * KB)) * eps' = eps - eps').
    { unfold eps'. cfield_paths. repeat split; positivity. }
    refine (Trunc_functor (-1) _ (hs eps' pe')). intros [d [pd hd]].
    assert (pK : 0 < 2 * KB + 1) by linarith.
    pose proof (Rdiv_pos _ _ pd pK) as pdK.
    pose proof (ift_radius_pos KB hK0 r pr) as ps.
    refine (Rmin s (d / (2 * KB + 1)); (Rmin_pos _ _ ps pdK, fun k hk => _)).
    set (y := f x0 + k).
    assert (ey : y - f x0 = k) by exact (plus_minus_cancel_l (f x0) k).
    assert (hy : nF (y - f x0) ≤ s).
    { rewrite ey. exact (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ hk (Rmin_l _ _))). }
    assert (h0 : nF (f x0 - f x0) ≤ s).
    { rewrite (group_inv_r (op := plus) (f x0)), (normed_norm_zero Rabs nF). exact (Rlt_le_incl _ _ ps). }
    pose proof (inverse_function_lipschitz hr y (f x0) hy h0) as lip.
    rewrite (ift_inverse_center hr), ey in lip.
    unfold fremainder. fold y. rewrite (ift_inverse_center hr).
    set (a := (g hr) y) in *.
    assert (fa : ift_step f A B y a = a) by exact (ift_inverse_fixed hr y hy).
    assert (f0 : ift_step f A B (f x0) x0 = x0)
      by exact (ift_step_of_fixed nF f A B hBA (f x0) x0 idpath).
    assert (sh : ift_step f A B y x0 - ift_step f A B (f x0) x0 = B k).
    { rewrite (ift_step_shift nE nF f A B y (f x0) x0), ey. reflexivity. }
    assert (ea : a - x0 - B k = ift_step f A B y a - ift_step f A B y x0).
    { transitivity ((ift_step f A B y a - ift_step f A B y x0)
                    + (ift_step f A B y x0 - ift_step f A B (f x0) x0) - B k).
      - rewrite fa, f0. apply (ap (fun z => z - B k)). exact (minus_telescope _ _ _).
      - rewrite sh. exact (group_op_inv_cancel_r (op := plus) _ _). }
    rewrite ea, (ift_step_diff nE nF f A B y a x0).
    pose proof (hK ((f x0 - A x0) - (f a - A a))) as b1.
    assert (ha : nE (a - x0) < d).
    { pose proof (Rlt_le_trans _ _ _ hk (Rmin_r _ _)) as q.
      pose proof (Rmult_lt_compat_l _ _ _ pK q) as q2.
      assert (e2 : (2 * KB + 1) * (d / (2 * KB + 1)) = d).
      { cfield_paths. repeat split; positivity. }
      rewrite e2 in q2. pose proof (normed_nonneg (abs := Rabs) (nrm := nF) k). linarith. }
    assert (hx0 : nE (x0 - x0) < d).
    { rewrite (group_inv_r (op := plus) x0), (normed_norm_zero Rabs nE). exact pd. }
    pose proof (hd x0 a hx0 ha) as b2.
    rewrite (normed_minus_sym Rabs nE x0 a) in b2.
    pose proof (Rmult_le_compat_l _ _ _ hK0 b2) as m1.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe') lip) as m2.
    pose proof (Rmult_le_compat_l _ _ _ hK0 m2) as m3.
    assert (m4 : KB * (eps' * (2 * KB * nF k)) = (2 * (KB * KB)) * eps' * nF k) by cring_paths.
    rewrite m4, e in m3.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe')
                  (normed_nonneg (abs := Rabs) (nrm := nF) k)) as m6.
    assert (m7 : (eps - eps') * nF k = eps * nF k - eps' * nF k) by cring_paths.
    rewrite m7 in m3. linarith.
  Qed.

End InverseFunctionDeriv.

(** The inverse function theorem with the derivative of the inverse:
    [inverse_function]'s local inverse, differentiable at [f x₀] with
    derivative [B = A⁻¹]. *)
Theorem inverse_function_fderiv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} (nE : E -> R) (nF : F -> R) `{!IsBanach E nE}
  `{!IsNormed F nF} (f : E -> F) (A : E -> F) (B : F -> E) `{!IsBoundedLinear (K := R) nE nF A}
  `{!IsBoundedLinear (K := R) nF nE B} (hBA : forall v, B (A v) = v)
  (hAB : forall w, A (B w) = w) (KB : R) (hK0 : 0 ≤ KB) (hK : forall w, nE (B w) ≤ KB * nF w)
  (x0 : E) (hs : IsStrictAt nE nF f A x0)
  : merely {r : R & {s : R & {g : F -> E & prod (prod (prod (0 < r) (0 < s))
      (forall y, nF (y - f x0) < s
        -> prod (prod (nE (g y - x0) ≤ r) (f (g y) = y))
             (forall x, nE (x - x0) ≤ r -> f x = y -> x = g y)))
      (HasFDerivAt nF nE g (f x0) B)}}}.
Proof.
  assert (p1 : 0 < KB + 1) by linarith.
  pose proof (Rdiv_pos _ _ Rlt_0_1 (Rmult_lt_0_compat _ _ Rlt_0_2 p1)) as pq.
  refine (Trunc_functor (-1) _ (hs _ pq)). intros [d [pd hd]].
  assert (pr : 0 < d / 2) by linarith.
  assert (hr : forall u w, nE (u - x0) ≤ d / 2 -> nE (w - x0) ≤ d / 2
               -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w)).
  { intros u w hu hw. exact (hd u w ltac:(linarith) ltac:(linarith)). }
  refine (d / 2; (ift_radius KB (d / 2); (ift_inverse nE nF f A B hBA KB hK0 hK x0 (d / 2) pr hr;
    (((pr, ift_radius_pos KB hK0 (d / 2) pr), fun y hy => _), _)))).
  - exact (ift_inverse_spec nE nF f A B hBA hAB KB hK0 hK x0 (d / 2) pr hr y (Rlt_le_incl _ _ hy)).
  - exact (inverse_function_deriv nE nF f A B hBA hAB KB hK0 hK x0 (d / 2) pr hr hs).
Qed.

(** * 4. Examples *)

Example minus_telescope_R `{ua : Univalence} (u v w : R) : u - w = (u - v) + (v - w)
  := minus_telescope u v w.

Example plus_minus_cancel_l_R `{ua : Univalence}
    (a k : R) : (a + k) - a = k := plus_minus_cancel_l a k.
