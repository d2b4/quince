(** Sequential linear regression and forgetting. Tasks [X_m w = y_m],
    with labels [y_m = X_m wstar], are fitted in an order [τ]: from
    [w_0 = 0], [w_{t+1}] is the solution of task [τ(t)] nearest [w_t]
    ([IsSequentialFit], Evron et al. (1)). With [P_m] the orthogonal
    projection onto the null space of [X_m], the nearest solution to
    [w] is [wstar + P_m (w - wstar)] ([fit_step], (5)), so
    [w_t - wstar = P_{τ(t-1)} ⋯ P_{τ(0)} (-wstar)] ([fit_dynamics], (7)).
    The forgetting after [k] tasks, the mean loss on the tasks seen
    (Definition 3), is then
    [(1/k) Σ_{t<k} ‖X_{τ(t)} P_{τ(k-1)} ⋯ P_{τ(0)} wstar‖²]
    ([forgetting_eq]), at most the same with [X_{τ(t)}] replaced by
    [I - P_{τ(t)}] when every [‖X_m v‖ ≤ ‖v‖] ([forgetting_le], (8)).
    For two tasks seen once, there is no forgetting for any [wstar]
    exactly when [X_0 P_1 P_0 = 0] ([no_forgetting_two_tasks],
    Theorem 6, (1) ⇔ (2)).

    Rounds and tasks are counted from [0]. The labels are [X_m wstar]
    for an arbitrary [wstar], Assumption 2 without its bound on
    [‖wstar‖]; every labelling the paper allows is of this form, so
    (1) of Theorem 6 quantifies over all of them. The loss
    [‖X_{τ(t)} w_k - y_{τ(t)}‖²] of Definition 3 is written
    [‖X_{τ(t)} (w_k - wstar)‖²], equal by linearity. The nearest
    solution is given by [IsNearest], not by the pseudo-inverse formula
    (2), and each [P m] is any map with [IsNearest] onto the null space,
    so no choice is needed to build it. The paper's proof of
    (1) ⇒ (2) (p. 27) restricts [wstar] to [range(X_1ᵀ)], where
    [P_1 wstar = 0]; here [wstar] ranges over all of [Rᵈ], and the
    fit from [wstar := u] gives [X_0 P_1 P_0 u = 0] for every [u].
    At [k = 0] the forgetting is [0]: [/0 = 0] in Quince's reals.

    Original, following Evron, Moroshko, Ward, Srebro and Soudry, *How
    catastrophic can catastrophic forgetting be in linear regression?*,
    COLT 2022, arXiv 2205.09588v2: (1), Assumption 2 and Definition 3
    (pp. 3-4), (5), (7) and (8) (pp. 5-6), and Theorem 6, (1) ⇔ (2)
    (p. 7), with its proof in Appendix B.1.2 (pp. 26-27).

    Contents:
    1. Null spaces and solutions
    2. The dynamics
    3. Forgetting
    4. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group RangeSum CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import Subgroup Module Submodule Convex KernelImage ModuleHom
  FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import InnerProduct DotProduct EuclideanNorm.
From Quince.Topology Require Import NearestPoint OrthoProjection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section Forgetting.
  Context `{Funext} `{lem : ExcludedMiddle} `{ua : Univalence} {d : nat}.

  (** * 1. Null spaces and solutions *)

  (** The null space of [X], a subspace. *)
  Definition null_space {r : nat} (X : matrix (R := R) r d) : fvec d -> HProp
    := fun w => Build_HProp (kernel (eB := 0) (matrix_apply X) w).

  Global Instance issubmodule_null_space {r : nat} (X : matrix (R := R) r d)
    : IsSubmodule (R := R) (null_space X)
    := issubmodule_kernel (matrix_apply X).

  (** The solutions of [X w = y], as a subset; [LinearAlgebra/Solutions]'s
      [solutions] is the type of them. *)
  Definition solution_set {r : nat} (X : matrix (R := R) r d) (y : fvec r) : fvec d -> HProp
    := fun w => Build_HProp (matrix_apply X w = y).

  (** Evron et al. (5): the solution of [X w' = X wstar] nearest [w] is
      [wstar + P (w - wstar)]. *)
  Lemma fit_step {r : nat} (X : matrix (R := R) r d) (P : fvec d -> fvec d)
    (hP : forall u, IsNearest dot (null_space X) u (P u)) (wstar w : fvec d)
    : IsNearest dot (solution_set X (matrix_apply X wstar)) w (wstar + P (w - wstar)).
  Proof.
    destruct (fst (nearest_subspace_iff (V := fvec (R := R) d) dot (null_space X) _ _)
                (hP (w - wstar))) as [hm hperp].
    assert (hsol : matrix_apply X (wstar + P (w - wstar)) = matrix_apply X wstar).
    { rewrite (modulehom_plus (R := R) (matrix_apply X)).
      change (matrix_apply X (P (w - wstar)) = 0) in hm. rewrite hm. exact (monoid_unit_r _). }
    refine (nearest_of_inner dot _ w _ hsol (fun z hz => _)).
    assert (e : w - (wstar + P (w - wstar)) = (w - wstar) - P (w - wstar)).
    { apply path_forall; intro i.
      change (w i - (wstar i + P (w - wstar) i) = (w i - wstar i) - P (w - wstar) i).
      cring_paths. }
    rewrite e.
    assert (hn : null_space X (z - (wstar + P (w - wstar)))).
    { change (matrix_apply X (z - (wstar + P (w - wstar))) = 0).
      change (matrix_apply X z = matrix_apply X wstar) in hz.
      rewrite (modulehom_minus (R := R) (matrix_apply X)), hz, hsol.
      exact (group_inv_r (op := plus) _). }
    rewrite (hperp _ hn). exact (Rle_refl _).
  Qed.

  (** The solutions of [X w = y] form a convex set. *)
  Lemma solution_set_convex {r : nat} (X : matrix (R := R) r d) (y : fvec r)
    : IsConvex R (solution_set X y).
  Proof.
    intros x z t hx hz _ _.
    change (matrix_apply X x = y) in hx. change (matrix_apply X z = y) in hz.
    change (matrix_apply X (scalar t x + scalar (1 - t) z) = y).
    rewrite (modulehom_plus (R := R) (matrix_apply X)),
      !(modulehom_scalar (R := R) (matrix_apply X)), hx, hz.
    apply path_forall; intro i. change (t * y i + (1 - t) * y i = y i). cring_paths.
  Qed.

  (** * 2. The dynamics *)

  Context {r : nat -> nat} (X : forall m, matrix (R := R) (r m) d)
    (P : nat -> fvec d -> fvec d)
    (hP : forall m u, IsNearest dot (null_space (X m)) u (P m u)).

  (** [P_{τ(t-1)} ⋯ P_{τ(0)} u]. *)
  Fixpoint proj_chain (tau : nat -> nat) (t : nat) (u : fvec d) : fvec d
    := match t with
       | 0%nat => u
       | S t => P (tau t) (proj_chain tau t u)
       end.

  (** Evron et al. (1): from [w 0 = 0], [w (t+1)] is the solution of
      task [τ t] nearest [w t], the labels being [X m wstar]. *)
  Definition IsSequentialFit (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d) : Type
    := prod (w 0%nat = 0)
         (forall t, IsNearest dot (solution_set (X (tau t)) (matrix_apply (X (tau t)) wstar))
                      (w t) (w (S t))).

  (** Evron et al. (7). *)
  Theorem fit_dynamics (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d)
    (hw : IsSequentialFit tau wstar w) (t : nat)
    : w t - wstar = proj_chain tau t (- wstar).
  Proof.
    induction t as [|t IH].
    - rewrite (fst hw). apply path_forall; intro i. change (0 - wstar i = - wstar i).
      cring_paths.
    - assert (e : w (S t) = wstar + P (tau t) (w t - wstar)).
      { exact (nearest_unique dot _ (solution_set_convex _ _) _ _ _ (snd hw t)
                 (fit_step (X (tau t)) (P (tau t)) (hP (tau t)) wstar (w t))). }
      rewrite e, IH. apply path_forall; intro i.
      change ((wstar i + P (tau t) (proj_chain tau t (- wstar)) i) - wstar i
              = P (tau t) (proj_chain tau t (- wstar)) i).
      cring_paths.
  Qed.

  (** [X_m] vanishes on the range of [P_m]. *)
  Lemma apply_proj (m : nat) (u : fvec d) : matrix_apply (X m) (P m u) = 0.
  Proof. exact (fst (hP m u)). Qed.

  (** Each [P_m] commutes with negation, and so does the chain. *)
  Lemma proj_neg (m : nat) (u : fvec d) : P m (- u) = - P m u.
  Proof.
    destruct (fst (nearest_subspace_iff (V := fvec (R := R) d) dot (null_space (X m)) _ _)
                (hP m u)) as [hm hperp].
    refine (nearest_unique dot _ (submodule_convex R _) _ _ _ (hP m (- u))
              (snd (nearest_subspace_iff (V := fvec (R := R) d) dot (null_space (X m)) _ _)
                 (_, _))).
    - change (matrix_apply (X m) (- P m u) = 0).
      change (matrix_apply (X m) (P m u) = 0) in hm.
      rewrite (modulehom_neg (R := R) (matrix_apply (X m))), hm.
      apply path_forall; intro i. change (- (0 : R) = 0). cring_paths.
    - intros z hz.
      assert (e : - u - - P m u = - (u - P m u)).
      { apply path_forall; intro i. change (- u i - - P m u i = - (u i - P m u i)).
        cring_paths. }
      rewrite e, (inner_neg_l dot), (hperp z hz). cring_paths.
  Qed.

  Lemma proj_chain_neg (tau : nat -> nat) (t : nat) (u : fvec d)
    : proj_chain tau t (- u) = - proj_chain tau t u.
  Proof.
    induction t as [|t IH]; [reflexivity|].
    exact (ap (P (tau t)) IH @ proj_neg _ _).
  Qed.

  (** * 3. Forgetting *)

  (** Definition 3: the mean loss, after [k] tasks, on the tasks seen. *)
  Definition forgetting (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d) (k : nat) : R
    := / INR k * sum_range (fun t => dot (matrix_apply (X (tau t)) (w k - wstar))
                                         (matrix_apply (X (tau t)) (w k - wstar))) k.

  (** Evron et al. (8), the equality. *)
  Theorem forgetting_eq (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d)
    (hw : IsSequentialFit tau wstar w) (k : nat)
    : forgetting tau wstar w k
      = / INR k * sum_range (fun t => dot (matrix_apply (X (tau t)) (proj_chain tau k wstar))
                                          (matrix_apply (X (tau t)) (proj_chain tau k wstar))) k.
  Proof.
    unfold forgetting. rewrite (fit_dynamics tau wstar w hw k), proj_chain_neg.
    apply ap. apply sum_range_ext; intros t _.
    rewrite (modulehom_neg (R := R) (matrix_apply (X (tau t)))), (inner_neg_l dot),
      (inner_neg_r dot).
    cring_paths.
  Qed.

  (** Evron et al. (8), the bound, under Assumption 1. *)
  Theorem forgetting_le
    (hX : forall m v, dot (matrix_apply (X m) v) (matrix_apply (X m) v) ≤ dot v v)
    (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d) (hw : IsSequentialFit tau wstar w)
    (k : nat)
    : forgetting tau wstar w k
      ≤ / INR k * sum_range (fun t => dot (proj_chain tau k wstar
                                           - P (tau t) (proj_chain tau k wstar))
                                          (proj_chain tau k wstar
                                           - P (tau t) (proj_chain tau k wstar))) k.
  Proof.
    rewrite (forgetting_eq tau wstar w hw k).
    assert (hk : 0 ≤ / INR k).
    { destruct k as [|k]; [rewrite Rinv_0; exact (Rle_refl _)|].
      exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos k))). }
    apply (Rmult_le_compat_l _ _ _ hk). apply sum_range_le; intros t _.
    set (v := proj_chain tau k wstar).
    assert (e : matrix_apply (X (tau t)) v = matrix_apply (X (tau t)) (v - P (tau t) v)).
    { rewrite (modulehom_minus (R := R) (matrix_apply (X (tau t)))), (apply_proj (tau t) v).
      apply path_forall; intro i.
      change (matrix_apply (X (tau t)) v i = matrix_apply (X (tau t)) v i - 0). cring_paths. }
    rewrite e. exact (hX _ _).
  Qed.

  (** After tasks [0] then [1], only task [0] can have been forgotten. *)
  Lemma forgetting_two (wstar : fvec d) (w : nat -> fvec d) (hw : IsSequentialFit idmap wstar w)
    : forgetting idmap wstar w 2
      = / INR 2 * dot (matrix_apply (X 0%nat) (P 1%nat (P 0%nat wstar)))
                      (matrix_apply (X 0%nat) (P 1%nat (P 0%nat wstar))).
  Proof.
    rewrite (forgetting_eq idmap wstar w hw 2). apply ap.
    rewrite !sum_range_succ. change (proj_chain idmap 2 wstar) with (P 1%nat (P 0%nat wstar)).
    change (idmap 1%nat) with 1%nat. rewrite (apply_proj 1%nat), (inner_zero_l dot).
    set (a := dot (matrix_apply (X 0%nat) (P 1%nat (P 0%nat wstar)))
                  (matrix_apply (X 0%nat) (P 1%nat (P 0%nat wstar)))).
    change (0 + a + 0 = a). cring_paths.
  Qed.

  (** Evron et al., Theorem 6, (1) ⇔ (2), for tasks 0 then 1. *)
  Theorem no_forgetting_two_tasks
    : (forall wstar w, IsSequentialFit idmap wstar w -> forgetting idmap wstar w 2 = 0)
      <-> (forall u, matrix_apply (X 0%nat) (P 1%nat (P 0%nat u)) = 0).
  Proof.
    split.
    - (* Given [u], fit from [wstar := u]: [w t = u + P_{t-1} ⋯ P_0 (-u)]. *)
      intros h0 u.
      set (w := fun t => u + proj_chain idmap t (- u)).
      assert (hw : IsSequentialFit idmap u w).
      { refine (_, fun t => _).
        - apply path_forall; intro i. change (u i + - u i = 0). cring_paths.
        - assert (e : w t - u = proj_chain idmap t (- u)).
          { apply path_forall; intro i.
            change ((u i + proj_chain idmap t (- u) i) - u i = proj_chain idmap t (- u) i).
            cring_paths. }
          pose proof (fit_step (X t) (P t) (hP t) u (w t)) as f. rewrite e in f. exact f. }
      pose proof (h0 u w hw) as hf. rewrite (forgetting_two u w hw) in hf.
      apply (inner_self_zero dot).
      assert (h2 : (0 : R) < INR 2) by exact (INR_S_pos 1).
      set (a := dot (matrix_apply (X 0%nat) (P 1%nat (P 0%nat u)))
                    (matrix_apply (X 0%nat) (P 1%nat (P 0%nat u)))) in *.
      refine ((_ : a = INR 2 * (/ INR 2 * a)) @ _).
      + cfield_paths. exact (Rlt_neq _ h2).
      + rewrite hf. cring_paths.
    - intros h0 wstar w hw.
      rewrite (forgetting_two wstar w hw), h0, (inner_zero_l dot). cring_paths.
  Qed.

  (** * 4. Examples *)

  (** Two steps of the chain, and no forgetting before any task. *)
  Example proj_chain_two (tau : nat -> nat) (u : fvec d)
    : proj_chain tau 2 u = P (tau 1%nat) (P (tau 0%nat) u) := idpath.

  Example forgetting_zero (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d)
    : forgetting tau wstar w 0 = 0.
  Proof. unfold forgetting. change (/ INR 0 * 0 = 0). cring_paths. Qed.

  (** With [wstar = 0] the iterates stay at [0]. *)
  Example fit_at_zero (tau : nat -> nat) : IsSequentialFit tau 0 (fun _ => 0)
    := (idpath, fun t => nearest_self dot _ 0 idpath).

End Forgetting.

(** The null space and the solutions, unfolded. *)
Example null_space_at `{Funext} `{lem : ExcludedMiddle} `{ua : Univalence} {r d : nat}
  (X : matrix (R := R) r d) (w : fvec d)
  : null_space X w = Build_HProp (matrix_apply X w = 0) := idpath.

Example solution_set_at `{Funext} `{lem : ExcludedMiddle} `{ua : Univalence} {r d : nat}
  (X : matrix (R := R) r d) (y : fvec r) (w : fvec d)
  : solution_set X y w = Build_HProp (matrix_apply X w = y) := idpath.
