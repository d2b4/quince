(** The flow of an autonomous field [f : Rⁿ → Rⁿ] that is Lipschitz on all of [Rⁿ]: a map
    [Φ : R → Rⁿ → Rⁿ] with [Φ (·, x)] the integral curve at [x], defined for all time
    ([flow_deriv], [flow_zero]), the only one ([flow_unique]), and the group law
    [Φ (t + s, x) = Φ (t, Φ (s, x))] ([flow_group]), so [Φ (-t, ·)] inverts [Φ (t, ·)]
    ([flow_inverse]).

    For each [T ≥ 0], Differential/PicardGlobal gives a solution through [(0, x)] on
    [[-T, T]] ([flow_on]); by Differential/IvpTwoSided two of them agree where both are defined
    ([flow_on_agree]), so [Φ (t, x)] is read off the one on [[-(|t| + 1), |t| + 1]], which
    contains a neighbourhood of [t]. The group law is uniqueness again: [u ↦ Φ (s + u, x)] is an
    integral curve at [Φ (s, x)].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    section 6.2, p. 189: the flow (6.8)–(6.9), the translation (6.10), and Theorem 6.1's flow
    law (6.11), with [M = Rⁿ]; [flow_inverse] is the case [s = -t] of (6.11), p. 190.
    Teschl assumes [f ∈ Cᵏ (M, Rⁿ)], [k ≥ 1], on an open [M] (p. 188), so the maximal
    interval [I_x] may be bounded; here [f] is Lipschitz on all of [Rⁿ] and need not be
    differentiable, so [I_x = R] and [W = R × Rⁿ]. The smoothness of [Φ] is not proved.

    Contents:
    1. The autonomous field as a time-dependent one
    2. Solutions on [[-T, T]]
    3. The flow
    4. The flow law
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations OrderedRing CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives ChainRule.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Differential Require Import PicardMap PicardGlobal IvpTwoSided.

Local Open Scope hierarchy_scope.

Section Flow.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** The intervals [[-T, T]] around [0]. *)

  Lemma zero_in_box (T : R) (hT : 0 ≤ T) : CompactInterval.closed_interval (- T) T 0.
  Proof. split; linarith. Qed.

  Lemma box_le (T : R) (hT : 0 ≤ T) : - T ≤ T.
  Proof. linarith. Qed.

  Lemma box_nonneg (t : R) : 0 ≤ Rabs t + 1.
  Proof. pose proof (Rabs_pos t). linarith. Qed.

  Context (f : V -> V) (L : R) (L0 : 0 ≤ L) (hL : forall y z, nV (f y - f z) ≤ L * nV (y - z)).

  (** * 1. The autonomous field as a time-dependent one *)

  (** [‖y - z‖ < e / (L + 1)] gives [‖f y - f z‖ < e], at any two times. *)
  Lemma iscontinuousfield_autonomous : IsContinuousField (fun _ : R => f).
  Proof.
    intros t y e pe. assert (pL : 0 < L + 1) by linarith.
    set (r := e / (L + 1)). assert (pr : 0 < r) by (unfold r; positivity).
    assert (q : L * r = e - r) by (unfold r; cfield_paths; repeat split; positivity).
    refine (tr (r; (pr, fun s z _ hz => _))). cbn.
    pose proof (hL y z) as k.
    pose proof (Rmult_le_compat_l L _ _ L0 (Rlt_le_incl _ _ hz)) as m. linarith.
  Qed.

  Lemma autonomous_lipschitz (a b : R)
    : forall (t : R) (y z : V), a ≤ t -> t ≤ b -> nV (f y - f z) ≤ L * nV (y - z).
  Proof. intros t y z _ _. exact (hL y z). Qed.

  (** * 2. Solutions on [[-T, T]] *)

  (** The solution through [(0, x)] on [[-T, T]]. *)
  Definition flow_on (T : R) (hT : 0 ≤ T) (x : V) : R -> V
    := (picard_global (- T) T (box_le T hT) (fun _ => f) iscontinuousfield_autonomous
          (exist (CompactInterval.closed_interval (- T) T) 0 (zero_in_box T hT)) x L L0 (autonomous_lipschitz (- T) T)).1.

  Lemma flow_on_solves (T : R) (hT : 0 ≤ T) (x : V)
    : solves_ivp_on (fun _ => f) (- T) T 0 x (flow_on T hT x).
  Proof.
    exact (picard_global (- T) T (box_le T hT) (fun _ => f) iscontinuousfield_autonomous
             (exist (CompactInterval.closed_interval (- T) T) 0 (zero_in_box T hT)) x L L0 (autonomous_lipschitz (- T) T)).2.
  Qed.

  Lemma solves_ivp_on_sub (g : R -> V -> V) (a b a' b' t0 : R) (x0 : V) (X : R -> V)
      (ha : a ≤ a') (hb : b' ≤ b) (hX : solves_ivp_on g a b t0 x0 X)
    : solves_ivp_on g a' b' t0 x0 X.
  Proof. refine (fst hX, fun t i t1 t2 => snd hX t i _ _); linarith. Qed.

  (** Two such solutions agree where both are defined. *)
  Lemma flow_on_agree (T T' : R) (hT : 0 ≤ T) (hT' : 0 ≤ T') (x : V) (u : R)
      (hu : Rabs u ≤ T) (hu' : Rabs u ≤ T')
    : flow_on T hT x u = flow_on T' hT' x u.
  Proof.
    pose proof (Rabs_pos u) as p. destruct (Rabs_le_bounds u (Rabs u) (Rle_refl _)) as [u1 u2].
    refine (ivp_unique_on (- Rabs u) (Rabs u) (fun _ => f) iscontinuousfield_autonomous L L0
              (autonomous_lipschitz _ _) 0 _ p x _ _
              (solves_ivp_on_sub _ _ _ _ _ _ _ _ _ _ (flow_on_solves T hT x))
              (solves_ivp_on_sub _ _ _ _ _ _ _ _ _ _ (flow_on_solves T' hT' x)) u u1 u2);
      linarith.
  Qed.

  (** * 3. The flow *)

  (** Teschl's [Φ (t, x)], (6.9). *)
  Definition flow (t : R) (x : V) : V := flow_on (Rabs t + 1) (box_nonneg t) x t.

  Lemma flow_eq_on (T : R) (hT : 0 ≤ T) (x : V) (u : R) (hu : Rabs u ≤ T)
    : flow u x = flow_on T hT x u.
  Proof. refine (flow_on_agree _ _ _ _ x u _ hu). linarith. Qed.

  Theorem flow_zero (x : V) : flow 0 x = x.
  Proof. exact (fst (flow_on_solves _ (box_nonneg 0) x)). Qed.

  (** [Φ (·, x)] is an integral curve at every time. *)
  Theorem flow_deriv (x : V) (t : R) (i : Fin n)
    : derivable_pt_lim (fun s => flow s x i) t (f (flow t x) i).
  Proof.
    pose proof (Rabs_pos t) as p. destruct (Rabs_le_bounds t (Rabs t) (Rle_refl _)) as [t1 t2].
    refine (derivable_pt_lim_local (fun s => flow_on (Rabs t + 1) (box_nonneg t) x s i) _ t _ 1
              Rlt_0_1 _ (snd (flow_on_solves _ (box_nonneg t) x) t i _ _)); [|linarith|linarith].
    intros y hy. refine (ap (fun v => v i) (flow_eq_on _ _ x y _))^.
    unfold Rdist in hy. pose proof (Rabs_triang (y - t) t) as k.
    assert (e : y - t + t = y) by cring_paths. rewrite e in k. linarith.
  Qed.

  (** The integral curve at [x] is unique. *)
  Theorem flow_unique (x : V) (Y : R -> V) (hY0 : Y 0 = x)
      (hY : forall t i, derivable_pt_lim (fun s => Y s i) t (f (Y t) i)) (t : R)
    : Y t = flow t x.
  Proof.
    pose proof (Rabs_pos t) as p. destruct (Rabs_le_bounds t (Rabs t) (Rle_refl _)) as [t1 t2].
    refine (ivp_unique_on (- Rabs t) (Rabs t) (fun _ => f) iscontinuousfield_autonomous L L0
              (autonomous_lipschitz _ _) 0 _ p x Y (fun s => flow s x)
              (hY0, fun s i _ _ => hY s i) (flow_zero x, fun s i _ _ => flow_deriv x s i) t t1 t2).
    linarith.
  Qed.

  (** * 4. The flow law *)

  (** Teschl's (6.10)–(6.11). *)
  Theorem flow_group (x : V) (s t : R) : flow (t + s) x = flow t (flow s x).
  Proof.
    pose proof (flow_unique (flow s x) (fun u => flow (s + u) x)) as k.
    assert (e : t + s = s + t) by cring_paths. rewrite e. apply k.
    - assert (e0 : s + 0 = s) by cring_paths. cbn. rewrite e0. reflexivity.
    - intros u i. exact (derivable_pt_lim_shift (fun v => flow v x i) s u _ (flow_deriv x (s + u) i)).
  Qed.

  Corollary flow_inverse (x : V) (t : R) : flow (- t) (flow t x) = x.
  Proof.
    rewrite <- flow_group. assert (e : - t + t = 0) by cring_paths. rewrite e. exact (flow_zero x).
  Qed.

End Flow.

(** * 5. Examples *)

(** Each solution on [[-T, T]] starts at [x]. *)
Example flow_on_zero `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : fvec (R := R) n -> fvec (R := R) n) (L : R) (L0 : 0 ≤ L)
  (hL : forall y z, inner_norm dot (f y - f z) ≤ L * inner_norm dot (y - z)) (T : R)
  (hT : 0 ≤ T) (x : fvec (R := R) n)
  : flow_on f L L0 hL T hT x 0 = x
  := fst (flow_on_solves f L L0 hL T hT x).

(** The flow at [t] is read off the solution on [[-(|t| + 1), |t| + 1]]. *)
Example flow_unfold `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : fvec (R := R) n -> fvec (R := R) n) (L : R) (L0 : 0 ≤ L)
  (hL : forall y z, inner_norm dot (f y - f z) ≤ L * inner_norm dot (y - z)) (t : R)
  (x : fvec (R := R) n)
  : flow f L L0 hL t x = flow_on f L L0 hL (Rabs t + 1) (box_nonneg t) x t
  := idpath.

(** A constant field [c] is [0]-Lipschitz. *)
Lemma constant_field_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (c : fvec (R := R) n) (y z : fvec (R := R) n)
  : inner_norm dot (c - c) ≤ 0 * inner_norm dot (y - z).
Proof.
  assert (e : c - c = 0)
    by (apply path_forall; intro i; change (c i + - c i = 0); cring_paths).
  rewrite e, (inner_norm_zero dot).
  assert (e' : 0 * inner_norm dot (y - z) = 0) by cring_paths.
  rewrite e'. exact (Rle_refl 0).
Qed.

(** The flow of a constant field [c] is the line [x + t c]. *)
Example flow_constant_field `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (c x : fvec (R := R) n) (t : R)
  : flow (fun _ => c) 0 (Rle_refl 0) (constant_field_lipschitz c) t x = fun i => x i + t * c i.
Proof.
  symmetry. refine (flow_unique _ _ _ _ x (fun s i => x i + s * c i) _ _ t).
  - apply path_forall. intro i. cbn. cring_paths.
  - intros s i. pose proof (derivable_pt_lim_affine_id (x i) (c i) s) as k.
    assert (e : 1 * c i = c i) by cring_paths. rewrite e in k. exact k.
Qed.
