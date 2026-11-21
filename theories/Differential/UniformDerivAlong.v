(** Teschl's uniform continuity of [∂f/∂x], from its continuity and the compactness of
    [[a, b]]. Let [D t z] be jointly continuous in [(t, z)] in operator norm
    ([IsContinuousDeriv]: for every [ε > 0] some [r > 0] gives
    [‖D t z v - D s w v‖ ≤ ε ‖v‖] whenever [|t - s| < r] and [‖z - w‖ < r]), and let the
    curve [X] be continuous on [[a, b]]. A finite subcover of [[a, b]]
    ([CompactInterval.compact_interval]) gives a radius [ρ] that serves along the whole
    curve ([deriv_cover]), and from it:
    - [D] is uniformly close to [D t (X t)] near the curve ([uniform_deriv_along_of_continuous],
      the hypothesis [uniform_deriv_along] of Differential/LinearizeAlong);
    - [D t (X t)] is bounded on [[a, b]] by one [K] ([deriv_along_bounded]);
    - for [X] continuous everywhere, [t ↦ D t (X t)] is a continuous field
      ([continuous_field_along]), as [IsContinuousField] asks on all of [R].

    With these, [differentiable_dependence_continuous] is LinearizeAlong's
    [differentiable_dependence_deriv] with the hypotheses [uniform_deriv_along], [K] and the
    continuity of [A] discharged. It still takes the solutions [φ y] and [Ψ v] as hypotheses,
    and [φ x₀] continuous on all of [R], since [IsContinuousField] asks continuity at every
    [t] while a solution is constrained only on [[a, b]]; so it is the differentiability step
    of the proof of Teschl's Theorem 2.10 for [k = 1], not the theorem, which also has the
    flow's joint continuity and its derivative in the time and the initial time.

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, p. 47: "By
    uniform continuity of the partial derivatives [∂f/∂x] in a neighborhood of [x₁ = 0]",
    here along a curve over [[a, b]] and proved by a finite subcover.

    Contents:
    1. Finitely many radii and bounds
    2. Norms of differences
    3. One radius along the curve
    4. The three hypotheses of LinearizeAlong
    5. Differentiable dependence
    6. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe Types.Prod.
From Quince.Hierarchy Require Import Operations Notations Monoid CRingTactic CFieldTactic List ListLength.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule ModuleHom GroupHom.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative Continuity Sequences.
From Quince.Topology Require Import InnerNorm Hilbert Compact CompactInterval Metric.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv PicardMap PicardBounds PicardUnique LinearizeAlong.

Local Open Scope hierarchy_scope.

(** * 1. Finitely many radii and bounds *)

(** Finitely many positive radii, listed, have a positive common lower bound. *)
Lemma list_common_radius `{lem : ExcludedMiddle} `{ua : Univalence} {I : Type}
    (r : I -> R) (hr : forall i, 0 < r i) (l : list I)
  : {q : R & (0 < q) * (forall i, InList i l -> q ≤ r i)}%type.
Proof.
  induction l as [|j l IH].
  - exact (1; (Rlt_0_1, fun i h => Empty_rec _ h)).
  - destruct IH as [q [q0 hq]].
    refine (Rmin (r j) q; (Rmin_pos _ _ (hr j) q0, _)).
    intros i [p | h].
    + destruct p. exact (Rmin_l _ _).
    + exact (Rle_trans _ _ _ (Rmin_r _ _) (hq i h)).
Qed.

(** A property monotone in [M], held by each element at some [M], is held by all the elements
    of a list at one [M]. *)
Lemma list_common_bound `{lem : ExcludedMiddle} `{ua : Univalence} {I : Type}
    (P : I -> R -> Type) (hP : forall i x y, x ≤ y -> P i x -> P i y)
    (hb : forall i, merely {M : R & P i M}) (l : list I)
  : merely {M : R & forall i, InList i l -> P i M}.
Proof.
  induction l as [|j l IH].
  - exact (tr (0; fun i h => Empty_rec _ h)).
  - pose proof (hb j) as h. strip_truncations. destruct h as [Mj hj], IH as [M hM].
    refine (tr (Rmax Mj M; _)). intros i [p | h].
    + destruct p. exact (hP _ _ _ (Rmax_l _ _) hj).
    + exact (hP _ _ _ (Rmax_r _ _) (hM i h)).
Qed.

Section UniformDerivAlong.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  #[local] Instance isnormed_V : IsNormedModule V Rabs nV := isnormed_inner dot.

  (** * 2. Norms of differences *)

  Lemma vec_norm_sub_tri (x y z : V) : nV (x - z) ≤ nV (x - y) + nV (y - z).
  Proof.
    assert (p : x - z = (x - y) + (y - z)).
    { apply path_forall. intro i. change (x i + - z i = x i + - y i + (y i + - z i)). cring_paths. }
    rewrite p. exact (inner_norm_triangle dot _ _).
  Qed.

  Lemma vec_norm_sub_sym (x y : V) : nV (x - y) = nV (y - x).
  Proof.
    assert (p : x - y = - (y - x)).
    { apply path_forall. intro i. change (x i + - y i = - (y i + - x i)). cring_paths. }
    rewrite p. exact (inner_norm_neg dot _).
  Qed.

  Lemma vec_norm_sub_self (x : V) : nV (x - x) = 0.
  Proof. rewrite (group_inv_r (op := plus) x). exact (inner_norm_zero dot). Qed.

  Lemma vec_norm_le_sub (x y : V) : nV y ≤ nV x + nV (x - y).
  Proof.
    assert (p : y = x + - (x - y)).
    { apply path_forall. intro i. change (y i = x i + - (x i + - y i)). cring_paths. }
    assert (q : nV y = nV (x + - (x - y))) by exact (ap nV p).
    rewrite q. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
    rewrite (inner_norm_neg dot). exact (Rle_refl _).
  Qed.

  (** * 3. One radius along the curve *)

  (** [D] jointly continuous in [(t, z)], in operator norm. *)
  Definition IsContinuousDeriv (D : R -> V -> V -> V) : Type
    := forall t z e, 0 < e
       -> merely {r : R & (0 < r) * (forall s w v, Rdist t s < r -> nV (z - w) < r
            -> nV (D t z v - D s w v) ≤ e * nV v)}%type.

  Context (D : R -> V -> V -> V) (hDc : IsContinuousDeriv D) (X : R -> V).

  (** A finite subcover of [[a, b]] by intervals on which [D] stays within [e] of its value
      at the centre's point of the curve gives one radius [ρ] around the whole curve. *)
  Lemma deriv_cover (a b : R)
      (hX : forall t, a ≤ t -> t ≤ b -> forall i, continuity_pt (fun s => X s i) t)
      (e : R) (he : 0 < e)
    : merely {l : list R & {rho : R & (0 < rho) * (forall t, a ≤ t -> t ≤ b
        -> merely {c : R & InList c l * (forall z v, nV (X t - z) < rho
             -> nV (D c (X c) v - D t z v) ≤ e * nV v)})}}%type.
  Proof.
    pose (Q := fun c r eta => ((0 < r) * (0 < eta) * (eta ≤ r)
       * (forall s w v, Rdist c s < r -> nV (X c - w) < r -> nV (D c (X c) v - D s w v) ≤ e * nV v)
       * (forall s, Rdist c s < eta -> nV (X c - X s) < r / 2))%type).
    pose (I := {c : R & {r : R & {eta : R & Q c r eta}}}).
    pose (U := fun i : I => ball Rdist i.1 i.2.2.1).
    assert (cov : covers U (closed_interval a b)).
    { intros t [t1 t2]. pose proof (hDc t (X t) e he) as h1. strip_truncations.
      destruct h1 as [r [r0 hr]].
      pose proof (coords_continuous t t (Rle_refl t) X t (hX t t1 t2) (r / 2) (Rhalf_pos r r0))
        as h2.
      strip_truncations. destruct h2 as [eta' [eta0 heta]].
      refine (tr ((t; (r; (Rmin eta' r; (r0, Rmin_pos _ _ eta0 r0, Rmin_r _ _, hr,
                     fun s hs => heta s (Rlt_le_trans _ _ _ hs (Rmin_l _ _)))))); _)).
      cbn. rewrite Rdist_eq. exact (Rmin_pos _ _ eta0 r0). }
    pose proof (compact_interval a b I U (fun i => open_ball Rdist _ _) cov) as h.
    strip_truncations. destruct h as [l hl].
    destruct (list_common_radius (fun i : I => i.2.1 / 2)
                (fun i => Rhalf_pos _ (fst (fst (fst (fst i.2.2.2))))) l) as [rho [rho0 hrho]].
    refine (tr (list_map pr1 l; (rho; (rho0, fun t t1 t2 => _)))).
    pose proof (hl t (t1, t2)) as k. strip_truncations.
    destruct k as [i [il ht]].
    refine (tr (i.1; (inlist_map pr1 l _ il, fun z v hz => _))).
    pose proof (hrho _ il) as q.
    destruct i as [c [r [eta [[[[r0 eta0] er] hr] heta]]]]. cbn in ht, q |- *.
    apply hr.
    - exact (Rlt_le_trans _ _ _ ht er).
    - pose proof (vec_norm_sub_tri (X c) (X t) z). pose proof (heta t ht).
      assert (r / 2 + r / 2 = r) by (cfield_paths; repeat split; positivity). linarith.
  Qed.

  (** * 4. The three hypotheses of LinearizeAlong *)

  Theorem uniform_deriv_along_of_continuous (a b : R)
      (hX : forall t, a ≤ t -> t ≤ b -> forall i, continuity_pt (fun s => X s i) t)
    : uniform_deriv_along D X a b.
  Proof.
    intros k pk.
    pose proof (deriv_cover a b hX (k / 2) (Rhalf_pos k pk)) as h. strip_truncations.
    destruct h as [l [rho [rho0 hrho]]].
    refine (tr (rho; (rho0, fun t z v t1 t2 hz => _))).
    pose proof (hrho t t1 t2) as h. strip_truncations. destruct h as [c [_ hc]].
    pose proof (hc z v ltac:(rewrite vec_norm_sub_sym; exact hz)) as k1.
    pose proof (hc (X t) v ltac:(rewrite vec_norm_sub_self; exact rho0)) as k2.
    pose proof (vec_norm_sub_tri (D t z v) (D c (X c) v) (D t (X t) v)) as k3.
    rewrite (vec_norm_sub_sym (D t z v) (D c (X c) v)) in k3.
    assert (k / 2 * nV v + k / 2 * nV v = k * nV v) by (cfield_paths; repeat split; positivity).
    linarith.
  Qed.

  Context (hB : forall t z, IsBoundedLinear nV nV (D t z)).

  Lemma deriv_along_bounded (a b : R)
      (hX : forall t, a ≤ t -> t ≤ b -> forall i, continuity_pt (fun s => X s i) t)
    : merely {K : R & (0 ≤ K) * (forall t v, a ≤ t -> t ≤ b -> nV (D t (X t) v) ≤ K * nV v)}%type.
  Proof.
    pose proof (deriv_cover a b hX 1 Rlt_0_1) as h. strip_truncations.
    destruct h as [l [rho [rho0 hrho]]].
    pose (P := fun c M => forall v, nV (D c (X c) v) ≤ M * nV v).
    assert (hP : forall c x y, x ≤ y -> P c x -> P c y).
    { intros c x y hxy hx v. refine (Rle_trans _ _ _ (hx v) _).
      exact (Rmult_le_compat_r _ _ _ (inner_norm_nonneg dot v) hxy). }
    assert (hb : forall c, merely {M : R & P c M}).
    { intro c. exact (Trunc_functor (-1) (fun m => (m.1; snd m.2)) (@bounded_const _ _ _ _ _ _ _ nV nV (D c (X c)) (hB c (X c)))). }
    pose proof (list_common_bound P hP hb l) as h. strip_truncations. destruct h as [M hM].
    refine (tr (Rmax M 0 + 1; (_, fun t v t1 t2 => _))).
    { pose proof (Rmax_r M 0). linarith. }
    pose proof (hrho t t1 t2) as h. strip_truncations. destruct h as [c [il hc]].
    pose proof (hc (X t) v ltac:(rewrite vec_norm_sub_self; exact rho0)) as k1.
    pose proof (vec_norm_le_sub (D c (X c) v) (D t (X t) v)) as k2.
    pose proof (hP c _ _ (Rmax_l M 0) (hM c il) v) as k3.
    assert ((Rmax M 0 + 1) * nV v = Rmax M 0 * nV v + 1 * nV v) by cring_paths.
    linarith.
  Qed.

  Theorem continuous_field_along (hX : forall t i, continuity_pt (fun s => X s i) t)
    : IsContinuousField (fun t => D t (X t)).
  Proof.
    intros t y e pe.
    pose proof (@bounded_const _ _ _ _ _ _ _ nV nV (D t (X t)) (hB t (X t))) as hM. strip_truncations. destruct hM as [M [M0 hM]].
    pose proof (inner_norm_nonneg dot y) as y0.
    assert (c0 : 0 < 2 * (nV y + M + 2)) by linarith.
    assert (d0 : 0 < 2 * (M + 1)) by linarith.
    pose (eps := e / (2 * (nV y + M + 2))).
    assert (eps0 : 0 < eps) by exact (Rdiv_pos _ _ pe c0).
    pose proof (hDc t (X t) eps eps0) as h1. strip_truncations. destruct h1 as [r1 [r10 hr1]].
    pose proof (coords_continuous t t (Rle_refl t) X t (hX t) r1 r10) as h2.
    strip_truncations. destruct h2 as [r2 [r20 hr2]].
    pose (r3 := e / (2 * (M + 1))).
    assert (r30 : 0 < r3) by exact (Rdiv_pos _ _ pe d0).
    refine (tr (Rmin (Rmin r1 r2) (Rmin r3 1); (Rmin_pos _ _ (Rmin_pos _ _ r10 r20)
                  (Rmin_pos _ _ r30 Rlt_0_1), fun s z hs hz => _))).
    pose proof (Rmin_l (Rmin r1 r2) (Rmin r3 1)). pose proof (Rmin_r (Rmin r1 r2) (Rmin r3 1)).
    pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2).
    pose proof (Rmin_l r3 1). pose proof (Rmin_r r3 1).
    assert (hs1 : Rdist t s < r1) by linarith. assert (hs2 : Rdist t s < r2) by linarith.
    assert (hz3 : nV (y - z) < r3) by linarith. assert (hz1 : nV (y - z) < 1) by linarith.
    pose proof (hr2 s hs2) as hXs.
    pose proof (hr1 s (X s) y hs1 hXs) as k1.
    pose proof (hr1 s (X s) (y - z) hs1 hXs) as k1'.
    assert (lin : D s (X s) y - D s (X s) z = D s (X s) (y - z)).
    { pose proof (hB s (X s)). pose proof (bounded_hom (A := D s (X s))).
      rewrite (modulehom_plus (D s (X s)) y (- z)). apply ap. symmetry.
      exact (grouphom_inv (D s (X s)) z). }
    pose proof (vec_norm_le_sub (D t (X t) (y - z)) (D s (X s) (y - z))) as k2.
    pose proof (hM (y - z)) as k3.
    pose proof (vec_norm_sub_tri (D t (X t) y) (D s (X s) y) (D s (X s) z)) as k4.
    rewrite lin in k4.
    pose proof (inner_norm_nonneg dot (y - z)) as yz0.
    assert (f3 : eps * nV (y - z) ≤ eps * 1)
      by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ eps0) (Rlt_le_incl _ _ hz1)).
    assert (f4 : M * nV (y - z) ≤ M * r3)
      by exact (Rmult_le_compat_l _ _ _ M0 (Rlt_le_incl _ _ hz3)).
    assert (f5 : (M + 1) * r3 = e / 2) by (unfold r3; cfield_paths; repeat split; positivity).
    assert (f6 : eps * (nV y + M + 2) = e / 2) by (unfold eps; cfield_paths; repeat split; positivity).
    assert (f7 : eps * (nV y + 1) < eps * (nV y + M + 2))
      by (apply Rmult_lt_compat_l; [exact eps0 | linarith]).
    assert (f8 : eps * (nV y + 1) = eps * nV y + eps * 1) by cring_paths.
    assert (f9 : (M + 1) * r3 = M * r3 + r3) by cring_paths.
    assert (f10 : e / 2 + e / 2 = e) by (cfield_paths; repeat split; positivity).
    linarith.
  Qed.

End UniformDerivAlong.

Section Dependence.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  #[local] Instance isnormed_V_dep : IsNormedModule V Rabs nV := isnormed_inner dot.

  (** * 5. Differentiable dependence *)

  (** The differentiability step of the proof of Teschl's Theorem 2.10 for [k = 1], with
      [∂f/∂x] continuous: [y ↦ φ y t] differentiable at [x₀], assuming the solutions [φ y]
      and [Ψ v], and [φ x₀] continuous. *)
  Theorem differentiable_dependence_continuous (a b : R) (hab : a ≤ b)
      (f : R -> V -> V) (D : R -> V -> V -> V) (L : R) (L0 : 0 ≤ L)
      (phi : V -> R -> V) (x0 : V) (Psi : V -> R -> V)
      (hD : forall t z, HasFDerivAt nV nV (f t) z (D t z)) (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (hphi : forall y, solves_ivp f a b y (phi y)) (hDc : IsContinuousDeriv D)
      (hX : forall s i, continuity_pt (fun u => phi x0 u i) s)
      (hPsi : forall v, solves_ivp (fun s => D s (phi x0 s)) a b v (Psi v))
      (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : HasDerivativeAt (fun y => phi y t) x0 (fun h => Psi h t).
  Proof.
    pose proof (deriv_along_bounded D hDc (phi x0) (fun s z => fst (hD s z)) a b
                  (fun s _ _ => hX s)) as h.
    assert (IsHProp (HasDerivativeAt (fun y => phi y t) x0 (fun h => Psi h t))).
    { unfold HasDerivativeAt. exact _. }
    strip_truncations. destruct h as [K [K0 hK]].
    exact (differentiable_dependence_deriv a b f D hab L L0 phi x0 K K0 Psi hD cf hL hphi
             (uniform_deriv_along_of_continuous D hDc (phi x0) a b (fun s _ _ => hX s))
             (continuous_field_along D hDc (phi x0) (fun s z => fst (hD s z)) hX) hK hPsi
             t t1 t2).
  Qed.

End Dependence.

(** * 6. Examples *)

Example iscontinuousderiv_at `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (D : R -> fvec (R := R) n -> fvec (R := R) n -> fvec (R := R) n)
  : IsContinuousDeriv D
    = forall t z e, 0 < e
      -> merely {r : R & (0 < r) * (forall s w v, Rdist t s < r -> inner_norm dot (z - w) < r
           -> inner_norm dot (D t z v - D s w v) ≤ e * inner_norm dot v)}%type
  := idpath.

(** The derivative of the field [f (t, u) = u] is constant, so continuous. *)
Example iscontinuousderiv_const `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  : IsContinuousDeriv (n := n) (fun _ _ v => v).
Proof.
  intros t z e pe. refine (tr (1; (Rlt_0_1, fun s w v _ _ => _))).
  rewrite (vec_norm_sub_self v).
  exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (inner_norm_nonneg dot v)).
Qed.

(** So it is uniformly close to itself along every continuous curve. *)
Example uniform_deriv_along_const_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (X : R -> fvec (R := R) n) (a b : R)
    (hX : forall t, a ≤ t -> t ≤ b -> forall i, continuity_pt (fun s => X s i) t)
  : uniform_deriv_along (fun _ _ v => v) X a b
  := uniform_deriv_along_of_continuous _ iscontinuousderiv_const X a b hX.
