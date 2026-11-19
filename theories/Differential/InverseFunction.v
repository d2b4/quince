(** The inverse function theorem in Banach spaces, by the contraction
    principle: the local inverse. Let [B] invert [A], with
    [‖B w‖ ≤ K ‖w‖], and let [f : E -> F] be strictly differentiable at
    [x₀] with derivative [A] (StrictDeriv's [IsStrictAt]).

    The step [φ_y x = B (y - (f x - A x))] has the solutions of [f x = y]
    as its fixed points ([ift_step_fixed], [ift_step_of_fixed]). On a
    closed ball [‖x - x₀‖ ≤ r] where [f - A] is [1 / (2 (K + 1))]-Lipschitz,
    [φ_y] halves distances ([ift_step_half]), and for
    [‖y - f x₀‖ ≤ r / (2 (K + 1))] it maps the ball into itself
    ([ift_step_maps]). Its fixed point in the complete ball
    (Functional/NormBall) is the local inverse [ift_inverse y], the only
    solution in the ball ([ift_inverse_spec], [inverse_function]).
    InverseFunctionDeriv bounds its increments and differentiates it.

    No excluded middle and no choice are used: the fixed point is data
    (Topology/Contraction's [banach_fixed_point]), and the inverse is
    defined on all of [F] by deciding [‖y - f x₀‖ ≤ s] ([Rle_lt_dec]).

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), 3.2, pp. 10–11, and J. Lebl, *Basic
    Analysis II*, version 6.3, Theorem 8.5.1, p. 51 (the [Rⁿ] case), for
    the contraction, read in the author's PDF on 2026-11-07 and in the text. The
    statement is weaker than theirs in its conclusion: a local inverse for
    [y] near [f x₀], unique in a closed ball about [x₀], with no open sets
    [V], [W] such that [f (V) = W] and no continuity or differentiability
    of the inverse, which InverseFunctionDeriv adds at [f x₀] only. Their
    inverses are [Cᵖ] and [C¹]. Its hypothesis is weaker too: [f] strictly
    differentiable at [x₀], not [C¹] near it.

    Contents:
    1. The step
    2. The contraction of the ball
    3. The local inverse
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Topology Require Import Contraction CompactSubspace.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear NormBall.
From Quince.Differential Require Import StrictDeriv OperatorInverse.

Local Open Scope hierarchy_scope.

Section InverseFunction.

  Context {E F : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} (nE : E -> R) (nF : F -> R) (f : E -> F) (A : E -> F) (B : F -> E)
    `{!IsBoundedLinear (K := R) nE nF A} `{!IsBoundedLinear (K := R) nF nE B}
    (hBA : forall v, B (A v) = v) (hAB : forall w, A (B w) = w) (KB : R) (hK0 : 0 ≤ KB)
    (hK : forall w, nE (B w) ≤ KB * nF w).

  (** * 1. The step *)

  Definition ift_step (y : F) (x : E) : E := B (y - (f x - A x)).

  Lemma ift_step_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (y : F) (x : E) (p : ift_step y x = x) : f x = y.
  Proof.
    pose proof (ap A p) as q. unfold ift_step in q. rewrite hAB in q.
    refine ((abgroup_op_inv_cancel (op := plus) (A x) (f x))^ @ _).
    refine (ap (fun z => z + (f x - A x)) q^ @ _).
    exact (group_inv_op_cancel_r (op := plus) _ _).
  Qed.

  Lemma ift_step_of_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (y : F) (x : E) (p : f x = y) : ift_step y x = x.
  Proof.
    unfold ift_step. rewrite <- p, (minus_minus_cancel (f x) (A x)). exact (hBA x).
  Qed.

  Lemma minus_minus_shift {G : Type} `{Plus G, Zero G, Neg G} `{!IsAbGroup (A := G) plus zero neg}
    (a b c : G) : (a - c) - (b - c) = a - b.
  Proof.
    refine (abgroup_minus_interchange (op := plus) a (- c) b (- c) @ _).
    rewrite (group_inv_r (op := plus) (- c)). exact (monoid_unit_r (op := plus) _).
  Qed.

  Lemma ift_step_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} (y : F) (u w : E)
    : ift_step y u - ift_step y w = B ((f w - A w) - (f u - A u)).
  Proof.
    unfold ift_step. rewrite <- (modulehom_minus B). apply ap.
    refine (abgroup_minus_interchange (op := plus) y _ y _ @ _).
    rewrite (group_inv_r (op := plus) y), (monoid_unit_l (op := plus)), (group_inv_inv (op := plus)).
    exact (abgroup_comm (op := plus) _ _).
  Qed.

  Lemma ift_step_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (y y' : F) (x : E) : ift_step y x - ift_step y' x = B (y - y').
  Proof.
    unfold ift_step. rewrite <- (modulehom_minus B). exact (ap B (minus_minus_shift _ _ _)).
  Qed.

  (** * 2. The contraction of the ball *)

  Lemma half_bound `{lem : ExcludedMiddle} `{ua : Univalence} : KB * (1 / (2 * (KB + 1))) ≤ 1 / 2.
  Proof.
    assert (p1 : 0 < KB + 1) by linarith.
    assert (e : 1 / 2 - KB * (1 / (2 * (KB + 1))) = 1 / (2 * (KB + 1))).
    { cfield_paths. repeat split; positivity. }
    pose proof (Rdiv_pos _ _ Rlt_0_1 (Rmult_lt_0_compat _ _ Rlt_0_2 p1)). linarith.
  Qed.

  Context (x0 : E) (r : R) (pr : 0 < r).

  Lemma ift_step_half `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (y : F) (u w : E) (hu : nE (u - x0) ≤ r) (hw : nE (w - x0) ≤ r)
    : nE (ift_step y u - ift_step y w) ≤ (1 / 2) * nE (u - w).
  Proof.
    rewrite ift_step_diff.
    pose proof (Rmult_le_compat_l _ _ _ hK0 (hr w u hw hu)) as b.
    rewrite (normed_minus_sym Rabs nE w u) in b.
    pose proof (Rmult_le_compat_r _ _ _ (normed_nonneg (abs := Rabs) (nrm := nE) (u - w))
                  half_bound) as h.
    pose proof (hK ((f w - A w) - (f u - A u))) as k.
    assert (e : KB * (1 / (2 * (KB + 1)) * nE (u - w))
                = KB * (1 / (2 * (KB + 1))) * nE (u - w)) by cring_paths.
    rewrite e in b. linarith.
  Qed.

  Definition ift_radius `{lem : ExcludedMiddle} `{ua : Univalence} : R := r / (2 * (KB + 1)).

  Lemma ift_radius_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < ift_radius.
  Proof.
    assert (p1 : 0 < KB + 1) by linarith.
    exact (Rdiv_pos _ _ pr (Rmult_lt_0_compat _ _ Rlt_0_2 p1)).
  Qed.

  Lemma ift_step_maps `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (y : F) (hy : nF (y - f x0) ≤ ift_radius) (x : E) (hx : nE (x - x0) ≤ r)
    : nE (ift_step y x - x0) ≤ r.
  Proof.
    assert (p1 : 0 < KB + 1) by linarith.
    assert (h0 : nE (x0 - x0) ≤ r).
    { rewrite (group_inv_r (op := plus) x0), (normed_norm_zero Rabs nE). linarith. }
    pose proof (ift_step_half hr y x x0 hx h0) as b1.
    pose proof (hK (y - f x0)) as b2. rewrite <- (ift_step_shift y (f x0) x0) in b2.
    rewrite (ift_step_of_fixed (f x0) x0 idpath) in b2.
    pose proof (normed_minus_split Rabs nE (ift_step y x) (ift_step y x0) x0) as tri.
    pose proof (Rmult_le_compat_l _ _ _ hK0 hy) as b3.
    assert (e : KB * ift_radius = KB * (1 / (2 * (KB + 1))) * r).
    { unfold ift_radius. cfield_paths. repeat split; positivity. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pr) half_bound) as b4.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 Rlt_0_2)) hx) as b5.
    rewrite e in b3. linarith.
  Qed.

  Definition ift_ball_step `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (y : F) (hy : nF (y - f x0) ≤ ift_radius)
    (p : cball nE x0 r) : cball nE x0 r
    := (ift_step y p.1; snd (cball_pred_iff nE x0 r _)
                          (ift_step_maps hr y hy p.1 (fst (cball_pred_iff nE x0 r _) p.2))).

  Global Instance iscontraction_ift_ball_step `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      (y : F) (hy : nF (y - f x0) ≤ ift_radius)
    : IsContraction (cball_dist nE x0 r) (1 / 2) (ift_ball_step hr y hy).
  Proof.
    constructor.
    - pose proof Rlt_0_2. pose proof (Rdiv_pos _ _ Rlt_0_1 Rlt_0_2). linarith.
    - assert (e : 1 / 2 = (1 : R) - 1 / 2).
      { cfield_paths. repeat split; positivity. }
      pose proof (Rdiv_pos _ _ Rlt_0_1 Rlt_0_2). linarith.
    - intros p q.
      exact (ift_step_half hr y p.1 q.1 (fst (cball_pred_iff nE x0 r _) p.2)
               (fst (cball_pred_iff nE x0 r _) q.2)).
  Qed.

  (** * 3. The local inverse *)

  Definition ift_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      `{H7 : Funext} `{IsBanach0 : !IsBanach E nE} (y : F) (hy : nF (y - f x0) ≤ ift_radius)
    : {p : cball nE x0 r & (ift_ball_step hr) y hy p = p}
    := banach_fixed_point (cball_dist nE x0 r) (1 / 2) (ift_ball_step hr y hy)
         (tr (cball_center nE x0 r (Rlt_le_incl _ _ pr))).

  Definition ift_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      `{H7 : Funext} `{IsBanach0 : !IsBanach E nE} (y : F) : E
    := match Rle_lt_dec (nF (y - f x0)) ift_radius with
       | inl hy => (ift_fixed hr y hy).1.1
       | inr _ => x0
       end.

  Theorem ift_inverse_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (hr : forall u w, nE (u - x0) ≤ r -> nE (w - x0) ≤ r
          -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w))
      `{H7 : Funext} `{IsBanach0 : !IsBanach E nE} (y : F) (hy : nF (y - f x0) ≤ ift_radius)
    : prod (prod (nE (ift_inverse hr y - x0) ≤ r) (f (ift_inverse hr y) = y))
        (forall x, nE (x - x0) ≤ r -> f x = y -> x = (ift_inverse hr) y).
  Proof.
    unfold ift_inverse. destruct (Rle_lt_dec (nF (y - f x0)) ift_radius) as [hy' | bad];
      [| apply Empty_rec; linarith].
    destruct (ift_fixed hr y hy') as [[x hx] fx].
    refine ((fst (cball_pred_iff nE x0 r x) hx, ift_step_fixed y x (ap pr1 fx)),
             fun x' hx' fx' => _).
    pose (p' := (x'; snd (cball_pred_iff nE x0 r x') hx') : cball nE x0 r).
    refine (ap pr1 (fixed_point_unique (cball_dist nE x0 r) (1 / 2) (ift_ball_step hr y hy')
                      p' (x; hx) _ fx)).
    exact (path_sigma_hprop (ift_ball_step hr y hy' p') p' (ift_step_of_fixed y x' fx')).
  Qed.

End InverseFunction.

(** With [r] halved, the closed ball sits inside the open ball of strict
    differentiability. *)
Theorem inverse_function `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} (nE : E -> R) (nF : F -> R) `{!IsBanach E nE}
  `{!IsNormed F nF} (f : E -> F) (A : E -> F) (B : F -> E) `{!IsBoundedLinear (K := R) nE nF A}
  `{!IsBoundedLinear (K := R) nF nE B} (hBA : forall v, B (A v) = v)
  (hAB : forall w, A (B w) = w) (KB : R) (hK0 : 0 ≤ KB) (hK : forall w, nE (B w) ≤ KB * nF w)
  (x0 : E) (hs : IsStrictAt nE nF f A x0)
  : merely {r : R & {s : R & {g : F -> E & prod (prod (0 < r) (0 < s))
      (forall y, nF (y - f x0) < s
        -> prod (prod (nE (g y - x0) ≤ r) (f (g y) = y))
             (forall x, nE (x - x0) ≤ r -> f x = y -> x = g y))}}}.
Proof.
  assert (p1 : 0 < KB + 1) by linarith.
  pose proof (Rdiv_pos _ _ Rlt_0_1 (Rmult_lt_0_compat _ _ Rlt_0_2 p1)) as pq.
  refine (Trunc_functor (-1) _ (hs _ pq)). intros [d [pd hd]].
  assert (pr : 0 < d / 2) by linarith.
  assert (hr : forall u w, nE (u - x0) ≤ d / 2 -> nE (w - x0) ≤ d / 2
               -> nF ((f u - A u) - (f w - A w)) ≤ (1 / (2 * (KB + 1))) * nE (u - w)).
  { intros u w hu hw. exact (hd u w ltac:(linarith) ltac:(linarith)). }
  refine (d / 2; (ift_radius KB (d / 2); (ift_inverse nE nF f A B hBA KB hK0 hK x0 (d / 2) pr hr;
    ((pr, ift_radius_pos KB hK0 (d / 2) pr), fun y hy => _)))).
  exact (ift_inverse_spec nE nF f A B hBA hAB KB hK0 hK x0 (d / 2) pr hr y (Rlt_le_incl _ _ hy)).
Qed.

(** * 4. Examples *)

Example ift_step_at (f : R -> R) (y x : R)
  : ift_step f (fun v => v) (fun w => w) y x = y - (f x - x)
  := idpath.

Example ift_radius_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (KB r : R) : ift_radius KB r = r / (2 * (KB + 1)) := idpath.
