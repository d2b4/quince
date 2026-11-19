(** The operator norm of a bounded linear map: the supremum of [0] and
    the ratios [nF (A v) / nE v] at [nE v > 0], data with no choice since
    least upper bounds are unique. It is the least bound ([op_norm_le],
    [op_norm_least]) over any scalars, and submultiplicative under
    composition ([op_norm_compose]).

    Axler defines the norm as the supremum of [nF (A v)] over [nE v ≤ 1].
    That is the same number when the absolute value takes every positive
    value ([op_norm_lub], under [IsAbsSurjective], which [R] and [C]
    satisfy), and not in general. Take the field with two elements, [abs]
    being [1] off [0], and the finitely supported sequences, with [h v] the
    number of nonzero terms. From the norm [2 * h] to the norm [h], the
    identity is not zero, yet its unit-ball supremum is [0], since only [0]
    has norm at most [1].

    Original; Axler, *Measure, Integration & Real Analysis*, Springer
    GTM 282 (2020), author's PDF dated 12 June 2026, 6.43 (p. 167), for
    the statement; Mathlib's [ContinuousLinearMap.opNorm] read for its
    shape, an extremum that needs no unit ball.

    Contents:
    1. The operator norm
    2. The least bound
    3. Agreement with the unit ball
    4. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Ring OrderedRing OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Completeness.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.

Local Open Scope hierarchy_scope.

(** * 1. The operator norm *)

Section OpNorm.

  Context {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
    (nE : E -> R) (nF : F -> R).

  Definition op_set `{lem : ExcludedMiddle} `{ua : Univalence} (A : E -> F) : R -> HProp
    := fun r => Build_HProp (merely ((r = 0) + {v : E & prod (0 < nE v) (r = nF (A v) / nE v)})).

  Lemma op_set_inhabited `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> F) : merely {r : R & op_set A r}.
  Proof. exact (tr (0; tr (inl idpath))). Qed.

  Lemma op_set_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> F) (c : R) (hc : 0 ≤ c) (h : forall v : E, nF (A v) ≤ c * nE v)
    : is_upper_bound (op_set A) c.
  Proof.
    intros r p. strip_truncations. destruct p as [p | [v [hv p]]].
    - exact (transport (fun w => w ≤ c) p^ hc).
    - exact (transport (fun w => w ≤ c) p^ (div_le_of_le_mult _ _ _ hv (h v))).
  Qed.

  Context (A : E -> F) `{!IsBoundedLinear (K := K) nE nF A}.

  Lemma op_set_bound `{lem : ExcludedMiddle} `{ua : Univalence} : bound (op_set A).
  Proof.
    pose proof (bounded_const nE nF A) as b. strip_truncations. destruct b as [c [hc h]].
    exact (tr (c; op_set_le A c hc h)).
  Qed.

  Definition op_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := (completeness (op_set A) op_set_bound (op_set_inhabited A)).1.

  Definition op_norm_is_lub `{lem : ExcludedMiddle} `{ua : Univalence} : is_lub (op_set A) op_norm
    := (completeness (op_set A) op_set_bound (op_set_inhabited A)).2.

  Lemma op_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ op_norm.
  Proof. exact (fst op_norm_is_lub 0 (tr (inl idpath))). Qed.

  Lemma op_norm_least `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (hc : 0 ≤ c) (h : forall v : E, nF (A v) ≤ c * nE v) : op_norm ≤ c.
  Proof. exact (snd op_norm_is_lub c (op_set_le A c hc h)). Qed.

End OpNorm.

#[global] Arguments op_norm {K E F _ _ _ _} nE nF A {_} {lem ua}.
#[global] Arguments op_norm_nonneg {K E F _ _ _ _} nE nF A {_} {lem ua}.
#[global] Arguments op_norm_least {K E F _ _ _ _} nE nF A {_} {lem ua} c hc h.

(** * 2. The least bound *)

Section LeastBound.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  Context (A : E -> F) `{!IsBoundedLinear (K := K) nE nF A}.

  Lemma op_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : E) : nF (A v) ≤ op_norm nE nF A * nE v.
  Proof.
    destruct (ordered_field_trichotomy 0 (nE v)) as [[l | e] | g].
    - apply le_mult_of_div_le; [exact l |].
      exact (fst (op_norm_is_lub nE nF A) _ (tr (inr (v; (l, idpath))))).
    - rewrite (norm_image_of_norm_zero abs nE nF A v e^), <- e.
      refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
    - elim (Rlt_not_le _ _ g (normed_nonneg (abs := abs) (nrm := nE) v)).
  Qed.

  Lemma op_norm_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : E) (h : nE v ≤ 1) : nF (A v) ≤ op_norm nE nF A.
  Proof.
    refine (Rle_trans _ _ _ (op_norm_le v) _).
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (op_norm_nonneg nE nF A) h)).
    cring_paths.
  Qed.

End LeastBound.

Lemma op_norm_compose `{lem : ExcludedMiddle} `{ua : Univalence}
    {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
  {E F G : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
  `{Plus G, Zero G, Neg G, Scalar K G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsNormedModule G abs nG}
  (A : E -> F) (B : F -> G) `{!IsBoundedLinear (K := K) nE nF A}
  `{!IsBoundedLinear (K := K) nF nG B}
  : op_norm nE nG (fun v => B (A v)) ≤ op_norm nF nG B * op_norm nE nF A.
Proof.
  apply op_norm_least.
  - exact (Rmult_le_pos _ _ (op_norm_nonneg _ _ _) (op_norm_nonneg _ _ _)).
  - intro v.
    refine (Rle_trans _ _ _ (op_norm_le abs nF nG B (A v)) _).
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (op_norm_nonneg _ _ _) (op_norm_le abs nE nF A v))).
    cring_paths.
Qed.

(** * 3. Agreement with the unit ball *)

Section UnitBall.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs} `{!IsAbsSurjective abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  Definition op_unit_set (A : E -> F) : R -> HProp
    := fun r => Build_HProp (merely {v : E & prod (nE v ≤ 1) (r = nF (A v))}).

  (** Axler's 6.43: the operator norm is the supremum over the unit ball,
      under [IsAbsSurjective], which [R] and [C] satisfy. *)
  Theorem op_norm_lub `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> F) `{!IsBoundedLinear (K := K) nE nF A}
    : is_lub (op_unit_set A) (op_norm nE nF A).
  Proof.
    split.
    - intros r p. strip_truncations. destruct p as [v [hv p]].
      exact (transport (fun w => w ≤ _) p^ (op_norm_unit abs nE nF A v hv)).
    - intros b hb.
      assert (b0 : 0 ≤ b).
      { refine (hb 0 (tr (0; (_, _)))).
        - rewrite (normed_norm_zero abs nE). exact (Rlt_le_incl _ _ Rlt_0_1).
        - rewrite (modulehom_zero (R := K) A). exact (normed_norm_zero abs nF)^. }
      apply (op_norm_least _ _ _ _ b0). intro v.
      refine (Rle_rewrite_r _ (bound_of_scaled abs nE nF A 1 b Rlt_0_1
                (fun w e => hb _ (tr (w; (Rle_rewrite_l e^ (Rle_refl 1), idpath)))) v)).
      cfield_paths.
  Qed.

End UnitBall.

(** * 4. Examples *)

(** The ratio at [1] lies in the set for the identity of [R]. *)
Example op_set_idmap_R `{lem : ExcludedMiddle} `{ua : Univalence} : op_set Rabs Rabs idmap 1.
Proof.
  refine (tr (inr (1; (_, _)))).
  - rewrite (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)). exact Rlt_0_1.
  - refine (_ @ (ap (fun x => x / x) (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)))^).
    cfield_paths.
Qed.

(** The identity of [R] has norm [1]. *)
Example op_norm_idmap_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : op_norm (K := R) Rabs Rabs idmap = 1.
Proof.
  apply Rle_antisym.
  - apply op_norm_least; [exact (Rlt_le_incl _ _ Rlt_0_1) |].
    intro v. refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
  - exact (fst (op_norm_is_lub (K := R) Rabs Rabs idmap) 1 op_set_idmap_R).
Qed.

(** The zero map has norm [0]. *)
Example op_norm_zero_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : op_norm (K := R) Rabs Rabs (fun _ : R => 0) = 0.
Proof.
  apply Rle_antisym.
  - apply op_norm_least; [exact (Rle_refl 0) | intro v].
    rewrite Rabs_R0. refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
  - exact (op_norm_nonneg _ _ _).
Qed.
