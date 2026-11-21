(** Schwarz's theorem: the second derivative is symmetric. For [f]
    differentiable everywhere with derivative [A y], and [A] differentiable
    at [x] with derivative [B] in the sense
    [‖A (x + k) h - A x h - B h k‖ ≤ ε ‖k‖ c ‖h‖] for [‖k‖ < δ], uniformly
    in [h], the bilinear [B] is symmetric ([schwarz_core]).

    The proof compares both orders with the second difference
    [Δ(u, v) = f (x + v + u) - f (x + u) - (f (x + v) - f x)], which is
    symmetric in [u] and [v] ([sdiff_comm]). The mean value inequality
    along [s ↦ f (x + v + s u) - f (x + s u) - s B u v] bounds
    [Δ(u, v) - B u v] by [2 ε c (‖u‖ + ‖v‖) ‖u‖] for small [u] and [v]
    ([sdiff_bound]); scaling [u] and [v] by a small [t] and dividing by
    [t²] leaves [‖B u v - B v u‖ ≤ 2 ε c (‖u‖ + ‖v‖)²] for every [ε].

    For a derivative tower ([Differential/DerivTower]), Schwarz exchanges
    the last two arguments of [D (k + 2) x] ([derivtower_swap_last]), and
    in particular [D 2 x] is symmetric ([schwarz]).

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 2.3.1, p. 7, for the statement:
    [f''(x)] is symmetric for [f] in [C²(U, F)]. Wang's proof goes
    through the limit of the second difference over [ts]; here the mean
    value inequality of Differential/MeanValueCurve bounds it, and [f]
    need only be differentiable, with [f'] differentiable at [x].

    Contents:
    1. A difference of derivatives
    2. The second difference
    3. The core theorem
    4. Towers
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid Group CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear BoundedMultilinear
  BoundedMultilinearSpace BoundedMultilinearCurry.
From Quince.Differential Require Import FDeriv FDerivChain MeanValueCurve MeanValueIneq
  DerivTower.

Local Open Scope hierarchy_scope.

(** * 1. A difference of derivatives *)

Lemma fderiv_minus `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Y : Type} `{Plus X, Zero X, Neg X, Scalar R X} `{Plus Y, Zero Y, Neg Y, Scalar R Y}
    (nX : X -> R) (nY : Y -> R) `{!IsNormed X nX} `{!IsNormed Y nY}
    (f g : X -> Y) (x : X) (L L' : X -> Y)
  (hf : HasFDerivAt nX nY f x L) (hg : HasFDerivAt nX nY g x L')
  : HasFDerivAt nX nY (fun y => f y - g y) x (fun v => L v - L' v).
Proof.
  pose proof (fderiv_plus nX nY f _ x L _ hf (fderiv_scal nX nY (- 1) g x L' hg)) as d.
  assert (e : forall w : Y, scalar (- 1) w = - w).
  { intro w. rewrite scalar_neg_l, scalar_one. reflexivity. }
  assert (e1 : (fun y => f y + scalar (- 1) (g y)) = (fun y => f y - g y)).
  { apply path_forall. intro y. exact (ap (plus (f y)) (e (g y))). }
  assert (e2 : (fun v => L v + scalar (- 1) (L' v)) = (fun v => L v - L' v)).
  { apply path_forall. intro v. exact (ap (plus (L v)) (e (L' v))). }
  rewrite e1, e2 in d. exact d.
Qed.

Section Core.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence}
    (nE : E -> R) (nF : F -> R) `{!IsNormed E nE} `{!IsNormed F nF}.

  (** In an abelian group, [(a - b) - (c - d) = (a - c) - (b - d)]. *)
  Lemma minus_minus_swap (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d).
  Proof.
    rewrite (abgroup_minus_interchange (op := plus)), (abgroup_inv_op (op := plus) b).
    reflexivity.
  Qed.

  (** [(p1 - q - (b1 + b2)) - (p2 - q - b2) = p1 - p2 - b1]. *)
  Lemma minus_remainders (p1 p2 q b1 b2 : F)
    : (p1 - q - (b1 + b2)) - (p2 - q - b2) = p1 - p2 - b1.
  Proof.
    rewrite (abgroup_minus_interchange (op := plus) (p1 - q)),
      (abgroup_minus_interchange (op := plus) p1).
    rewrite (group_inv_r (op := plus) (- q)), (monoid_unit_r (op := plus) (p1 - p2)).
    rewrite (abgroup_inv_op (op := plus) b1 b2), (group_inv_inv (op := plus) b2),
      (group_inv_op_cancel_r (op := plus)).
    reflexivity.
  Qed.

  Context (f : E -> F) (A B : E -> E -> F) (x : E).

  (** * 2. The second difference *)

  Definition sdiff (u v : E) : F := (f (x + (v + u)) - f (x + u)) - (f (x + v) - f x).

  Lemma sdiff_comm (u v : E) : sdiff u v = sdiff v u.
  Proof.
    unfold sdiff. rewrite (abgroup_comm (op := plus) v u). exact (minus_minus_swap _ _ _ _).
  Qed.

  (** The curve [s ↦ f (x + (v + s u)) - f (x + s u) - s B u v], whose
      increment over [[0, 1]] is [Δ(u, v) - B u v]. *)
  Definition sdiff_curve (u v : E) (s : R) : F
    := f (x + (v + scalar s u)) - f (x + scalar s u) - scalar s (B u v).

  Definition sdiff_curve_deriv (u v : E) (s r : R) : F
    := A (x + (v + scalar s u)) (scalar r u) - A (x + scalar s u) (scalar r u)
       - scalar r (B u v).

  Lemma sdiff_curve_ends (u v : E)
    : sdiff_curve u v 1 - sdiff_curve u v 0 = sdiff u v - B u v.
  Proof.
    unfold sdiff_curve, sdiff.
    rewrite !scalar_one, (scalar_zero_l (R := R) (M := E) u),
      (scalar_zero_l (R := R) (M := F) (B u v)).
    rewrite (monoid_unit_r (op := plus) (unit := 0) v), (monoid_unit_r (op := plus) (unit := 0) x).
    rewrite (group_inv_unit (A := F) (op := plus) (unit := 0) (inv := neg)),
      (monoid_unit_r (op := plus) (unit := 0) (f (x + v) - f x)).
    rewrite <- !(sg_assoc (op := plus)). apply ap. apply ap.
    exact (abgroup_comm (op := plus) _ _).
  Qed.

  Context (hf : forall y, HasFDerivAt nE nF f y (A y))
    (hB : forall h, IsModuleHom (R := R) (B h)).

  Lemma fderiv_sdiff_curve (u v : E) (s : R)
    : HasFDerivAt Rabs nF (sdiff_curve u v) s (sdiff_curve_deriv u v s).
  Proof.
    assert (l1 : HasFDerivAt Rabs nE (fun s => x + (v + scalar s u)) s (fun r => scalar r u)).
    { pose proof (fderiv_line nE (x + v) u s) as l.
      assert (e : (fun s => x + v + scalar s u) = (fun s => x + (v + scalar s u))).
      { apply path_forall. intro r. exact (sg_assoc (op := plus) _ _ _)^. }
      rewrite e in l. exact l. }
    pose proof (isboundedlinear_line nF (B u v)) as lB.
    exact (fderiv_minus Rabs nF _ _ s _ _
             (fderiv_minus Rabs nF _ _ s _ _
                (fderiv_compose Rabs nE nF _ f s _ _ l1 (hf _))
                (fderiv_compose Rabs nE nF _ f s _ _ (fderiv_line nE x u s) (hf _)))
             (fderiv_bounded_linear Rabs nF (fun r => scalar r (B u v)) s)).
  Qed.

  (** Near [x], [Δ(u, v) - B u v] is at most [2 ε c (‖u‖ + ‖v‖) ‖u‖]: the
      derivative of the curve at [s] is the difference of the remainders
      of [A] at [v + s u] and at [s u]. *)
  Lemma sdiff_bound (eps c d : R) (pe : 0 ≤ eps) (hc : 0 ≤ c)
      (hd : forall k, nE k < d
            -> forall h, nF (A (x + k) h - A x h - B h k) ≤ eps * nE k * (c * nE h))
      (u v : E) (huv : nE u + nE v < d)
    : nF (sdiff u v - B u v)
      ≤ eps * (nE u + nE v) * (c * nE u) + eps * (nE u + nE v) * (c * nE u).
  Proof.
    pose proof (hB u) as hBu. set (N := nE u + nE v).
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) u) as nu.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) v) as nv.
    assert (hM : forall s, 0 ≤ s -> s ≤ 1
                 -> nF (sdiff_curve_deriv u v s 1) ≤ eps * N * (c * nE u) + eps * N * (c * nE u)).
    { intros s s0 s1. unfold sdiff_curve_deriv. rewrite !scalar_one.
      assert (ns : nE (scalar s u) ≤ nE u).
      { rewrite (normed_scalar (abs := Rabs) (nrm := nE)), (Rabs_pos_eq _ s0).
        pose proof (Rmult_le_compat_r _ _ _ nu s1) as q. rewrite (Rmult_1_l (nE u)) in q.
        exact q. }
      pose proof (normed_triangle (abs := Rabs) (nrm := nE) v (scalar s u)) as nvs.
      assert (k1 : nE (v + scalar s u) < d) by linarith.
      assert (k2 : nE (scalar s u) < d) by linarith.
      pose proof (hd _ k1 u) as b1. pose proof (hd _ k2 u) as b2.
      rewrite (modulehom_plus (B u)) in b1.
      rewrite <- (minus_remainders (A (x + (v + scalar s u)) u) (A (x + scalar s u) u) (A x u)
                    (B u v) (B u (scalar s u))).
      refine (Rle_trans _ _ _ (normed_triangle (abs := Rabs) (nrm := nF) _ _) _).
      rewrite (normed_neg Rabs nF).
      pose proof (Rmult_le_pos _ _ hc nu) as pK.
      assert (a1 : nE (v + scalar s u) ≤ N) by (unfold N; linarith).
      assert (a2 : nE (scalar s u) ≤ N) by (unfold N; linarith).
      pose proof (Rmult_le_compat_r _ _ _ pK (Rmult_le_compat_l _ _ _ pe a1)) as c1.
      pose proof (Rmult_le_compat_r _ _ _ pK (Rmult_le_compat_l _ _ _ pe a2)) as c2.
      linarith. }
    pose proof (mvi_curve nF (sdiff_curve u v) (sdiff_curve_deriv u v) _ hM
                  (fun s _ _ => fderiv_sdiff_curve u v s) 1 (Rlt_le_incl _ _ Rlt_0_1)
                  (Rle_refl _)) as m.
    rewrite Rmult_1_r, sdiff_curve_ends in m. exact m.
  Qed.

  Context (hB1 : forall k, IsModuleHom (R := R) (fun h => B h k)) (c : R) (hc : 0 ≤ c)
    (hA : forall eps, 0 < eps -> merely {d : R & prod (0 < d)
            (forall k, nE k < d -> forall h,
               nF (A (x + k) h - A x h - B h k) ≤ eps * nE k * (c * nE h))}).

  (** * 3. The core theorem *)

  Lemma schwarz_bound (eps : R) (pe : 0 < eps) (u v : E)
    : nF (B u v - B v u) ≤ eps * ((c + c) * ((nE u + nE v) * (nE u + nE v))).
  Proof.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) u) as nu.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) v) as nv.
    set (N := nE u + nE v).
    assert (pm : 0 < N + 1) by (unfold N; linarith).
    refine (Trunc_rec _ (hA eps pe)). intros [d [pd hd]].
    pose proof (Rdiv_pos _ _ pd pm) as pt.
    set (t := d / (N + 1)) in *.
    assert (small : t * N < d).
    { assert (e1 : t * (N + 1) = d).
      { unfold t. cfield_paths. repeat split; positivity. }
      assert (e2 : t * (N + 1) = t * N + t) by cring_paths.
      rewrite e2 in e1. linarith. }
    assert (nsc : forall w, nE (scalar t w) = t * nE w).
    { intro w. rewrite (normed_scalar (abs := Rabs) (nrm := nE)).
      exact (ap (fun a => a * nE w) (Rabs_pos_eq _ (Rlt_le_incl _ _ pt))). }
    assert (h1 : nE (scalar t u) + nE (scalar t v) < d).
    { rewrite !nsc. assert (e : t * nE u + t * nE v = t * N) by (unfold N; cring_paths).
      linarith. }
    assert (h2 : nE (scalar t v) + nE (scalar t u) < d) by linarith.
    (** Both orders against the same second difference. *)
    pose proof (sdiff_bound _ _ _ (Rlt_le_incl _ _ pe) hc hd _ _ h1) as b1.
    pose proof (sdiff_bound _ _ _ (Rlt_le_incl _ _ pe) hc hd _ _ h2) as b2.
    rewrite sdiff_comm in b2. rewrite !nsc in b1, b2.
    pose proof (normed_minus_split Rabs nF (B (scalar t u) (scalar t v))
                  (sdiff (scalar t u) (scalar t v)) (B (scalar t v) (scalar t u))) as tri.
    rewrite (normed_minus_sym Rabs nF (B (scalar t u) (scalar t v))
               (sdiff (scalar t u) (scalar t v))) in tri.
    (** [B (t u) (t v) - B (t v) (t u) = t² (B u v - B v u)]. *)
    assert (e3 : B (scalar t u) (scalar t v) - B (scalar t v) (scalar t u)
                 = scalar t (scalar t (B u v - B v u))).
    { pose proof (hB u) as hu. pose proof (hB v) as hv.
      rewrite (modulehom_scalar (fun h => B h (scalar t v)) t u),
        (modulehom_scalar (fun h => B h (scalar t u)) t v).
      rewrite (modulehom_scalar (B u)), (modulehom_scalar (B v)), !scalar_plus_r, !scalar_neg_r.
      reflexivity. }
    rewrite e3, !(normed_scalar (abs := Rabs) (nrm := nF)),
      (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)) in tri.
    apply (Rmult_le_reg_l _ _ _ (Rmult_lt_0_compat _ _ pt pt)).
    assert (e4 : t * t * (eps * ((c + c) * (N * N)))
                 = (eps * (t * nE u + t * nE v) * (c * (t * nE u))
                    + eps * (t * nE u + t * nE v) * (c * (t * nE u)))
                   + (eps * (t * nE v + t * nE u) * (c * (t * nE v))
                      + eps * (t * nE v + t * nE u) * (c * (t * nE v))))
      by (unfold N; cring_paths).
    assert (e5 : t * t * nF (B u v - B v u) = t * (t * nF (B u v - B v u))) by cring_paths.
    rewrite e4, e5. linarith.
  Qed.

  (** [B] is symmetric: [‖B u v - B v u‖] is below every [ε > 0]. *)
  Theorem schwarz_core (u v : E) : B u v = B v u.
  Proof.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) u) as nu.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) v) as nv.
    set (K := (c + c) * ((nE u + nE v) * (nE u + nE v))).
    assert (pK : 0 ≤ K) by (unfold K; positivity).
    assert (pm : 0 < K + 1) by linarith.
    assert (key : forall e : R, 0 < e -> nF (B u v - B v u) < e).
    { intros e pe.
      pose proof (Rdiv_pos _ _ pe pm) as pq.
      pose proof (schwarz_bound (e / (K + 1)) pq u v) as b. fold K in b.
      assert (e1 : e / (K + 1) * (K + 1) = e) by (cfield_paths; repeat split; positivity).
      assert (e2 : e / (K + 1) * (K + 1) = e / (K + 1) * K + e / (K + 1)) by cring_paths.
      rewrite e2 in e1. linarith. }
    pose proof (Rle_0_epsilon _ key) as z.
    pose proof (Rle_antisym _ _ z (normed_nonneg (abs := Rabs) (nrm := nF) _)) as e0.
    pose proof (normed_zero (abs := Rabs) (nrm := nF) _ e0) as e1.
    refine ((group_inv_op_cancel_r (op := plus) (B u v) (B v u))^ @ _).
    rewrite e1. exact (monoid_unit_l (op := plus) _).
  Qed.

End Core.

(** * 4. Towers *)

Section Towers.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence}
    (nE : E -> R) (nF : F -> R) `{!IsNormed E nE} `{!IsNormed F nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** A [(k + 1)]-linear map is linear in its last argument. *)
  Lemma ismodulehom_bml_last {k : nat} (Q : L (S k)) (ws : Fin k -> E)
    : IsModuleHom (R := R) (fun h => Q (fin_snoc ws h)).
  Proof.
    pose proof (isboundedlinear_bml_curry Rabs nE nF Q) as b.
    constructor.
    - intros a a'. exact (ap (fun P : L k => P ws) (modulehom_plus (bml_curry Rabs nE nF Q) a a')).
    - intros r a. exact (ap (fun P : L k => P ws) (modulehom_scalar (bml_curry Rabs nE nF Q) r a)).
  Qed.

  (** Schwarz exchanges the last two arguments of [D (k + 2) x], applied
      to [y ↦ D k y vs] with its first two derivatives. *)
  Theorem derivtower_swap_last (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D) (k : nat) (hk : (S (S k) <= n)%nat) (x : E)
      (vs : Fin k -> E) (u v : E)
    : D (S (S k)) x (fin_snoc (fin_snoc vs u) v) = D (S (S k)) x (fin_snoc (fin_snoc vs v) u).
  Proof.
    pose proof (leq_trans (leq_succ_r (leq_refl _)) hk) as hk1.
    refine (schwarz_core nE nF (fun y => D k y vs) (fun y h => D (S k) y (fin_snoc vs h))
              (fun h h' => D (S (S k)) x (fin_snoc (fin_snoc vs h) h')) x
              (fun y => fderiv_bml_apply nE nF (D k) y _ (snd hD k y hk1) vs)
              (fun h => ismodulehom_bml_last _ _)
              (fun h' => ismodulehom_bml_last (bml_curry Rabs nE nF (D (S (S k)) x) h') vs)
              (ml_prod nE vs) (ml_prod_nonneg nE (normed_nonneg (abs := Rabs)) vs) _ u v).
    intros eps pe.
    refine (Trunc_functor _ _ (snd (snd hD (S k) x hk) eps pe)). intros [d [pd hd]].
    refine (d; (pd, fun h' sh h => _)).
    refine (Rle_trans _ _ _ (bml_le Rabs nE nF (S k)
              (fremainder (D (S k)) x (bml_curry Rabs nE nF (D (S (S k)) x)) h')
              (fin_snoc vs h)) _).
    change (ml_prod nE (fin_snoc vs h)) with (ml_prod nE vs * nE h).
    exact (Rmult_le_compat_r _ _ _
             (Rmult_le_pos _ _ (ml_prod_nonneg nE (normed_nonneg (abs := Rabs)) vs)
                (normed_nonneg (abs := Rabs) h)) (hd h' sh)).
  Qed.

  (** The second derivative is symmetric. *)
  Corollary schwarz (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF (S (S n)) f D) (x u v : E)
    : D 2%nat x (fin_snoc (fin_snoc fin_zero_vec u) v)
      = D 2%nat x (fin_snoc (fin_snoc fin_zero_vec v) u).
  Proof.
    exact (derivtower_swap_last _ f D hD 0 (leq_succ (leq_succ (leq_zero_l n))) x _ u v).
  Qed.

End Towers.

(** * 5. Examples *)

(** The second difference of [f] at [x]. *)
Example sdiff_at {E F : Type} `{Plus E, Plus F, Neg F} (f : E -> F) (x u v : E)
  : sdiff f x u v = (f (x + (v + u)) - f (x + u)) - (f (x + v) - f x) := idpath.

(** The curve starts from [f (x + (v + 0 u)) - f (x + 0 u) - 0 B u v]. *)
Example sdiff_curve_at {E F : Type} `{Plus E, Scalar R E, Plus F, Neg F, Scalar R F}
    (f : E -> F) (B : E -> E -> F) (x u v : E) (s : R)
  : sdiff_curve f B x u v s
    = f (x + (v + scalar s u)) - f (x + scalar s u) - scalar s (B u v) := idpath.

Example sdiff_curve_deriv_at {E F : Type} `{Plus E, Scalar R E, Plus F, Neg F, Scalar R F}
    (A B : E -> E -> F) (x u v : E) (s r : R)
  : sdiff_curve_deriv A B x u v s r
    = A (x + (v + scalar s u)) (scalar r u) - A (x + scalar s u) (scalar r u)
      - scalar r (B u v) := idpath.
