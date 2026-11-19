(** The Picard map of an initial value problem [x' = f (t, x)], [x a = x₀], on
    [C([a, b], Rⁿ)], Functional/ContinuousMaps' space over the closed interval as a subspace of
    [R], with the Euclidean norm on [Rⁿ].

    A point [x] of the space extends to all of [R] by [ext x s = x (clamp a b s)]
    (Reals/MinMax's [clamp]), constant outside [[a, b]] and continuous since [clamp] is
    [1]-Lipschitz. For a jointly continuous field [f] ([IsContinuousField]) the integrand
    [s ↦ f s (ext x s)] is continuous, in norm and in each coordinate, so section 5's
    [primitive] integrates it coordinatewise from [a]. Its norm is bounded on [[a, b]] by the
    extreme value theorem, and the bound [B] makes the integral [n B]-Lipschitz in [t]
    ([picard_int_norm_le]): a coordinate moves by at most [B |t - u|], and the Euclidean norm is
    at most the sum of the coordinates' absolute values. So the Picard map
    [picard x t = x₀ + ∫ₐᵗ f (s, x s) ds] is a map of [C([a, b], Rⁿ)] ([picard]).

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.2, (2.11) and
    (2.13), p. 36, for the map.

    Contents:
    1. The extension to [R]
    2. The integrand
    3. The Picard map
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group
  OrderedRing OrderedField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Continuity ExtremeValue ParamContinuity Primitive.
From Quince.Topology Require Import Space Metric CompactInterval CompactSubspace
  ContinuousMap InnerNorm Hilbert.
From Quince.Functional Require Import Normed NormedInstances ContinuousNormed ContinuousMaps.

Local Open Scope hierarchy_scope.

(** [f] is jointly continuous: near [(t, y)] its values are near [f t y]. *)
Definition IsContinuousField `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (f : R -> fvec (R := R) n -> fvec (R := R) n) : Type
  := forall (t : R) (y : fvec (R := R) n) (e : R), 0 < e
     -> merely {r : R & (0 < r) * (forall (s : R) (z : fvec (R := R) n), Rdist t s < r
                                     -> inner_norm dot (y - z) < r
                                     -> inner_norm dot (f t y - f s z) < e)}%type.

Section PicardMap.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).
  Local Notation I := {s : R & closed_interval a b s}.
  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI nV).

  #[local] Instance isnormed_V `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormed V nV := isnormed_inner dot.

  (** * 1. The extension to [R] *)

  Definition clamp_pt `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : R) : I := (clamp a b s; (clamp_lo a b s, clamp_hi a b s hab)).

  Definition ext `{lem : ExcludedMiddle} `{ua : Univalence} (x : C) (s : R) : V := x (clamp_pt s).

  Lemma ext_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : C) (t : I) : ext x t.1 = x t.
  Proof.
    unfold ext. apply ap. apply path_sigma_hprop. destruct t as [t [h1 h2]].
    exact (clamp_id a b t h1 h2).
  Qed.

  Lemma ext_continuous `{lem : ExcludedMiddle} `{ua : Univalence} (x : C) (s e : R) (he : 0 < e)
    : merely {r : R & (0 < r) * (forall s', Rdist s s' < r -> nV (ext x s - ext x s') < e)}%type.
  Proof.
    pose proof (fst (continuous_normed_iff Rabs dI nV x) (cmap_continuous x) (clamp_pt s) e he) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun s' hs => h _ _))).
    exact (Rle_lt_trans _ _ _ (clamp_dist a b s s') hs).
  Qed.

  (** * 2. The integrand *)

  Context (f : R -> V -> V).

  Definition integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : C) (s : R) : V := f s (ext x s).

  Lemma integrand_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (s e : R) (he : 0 < e)
    : merely {r : R & (0 < r)
               * (forall s', Rdist s s' < r -> nV (integrand x s - integrand x s') < e)}%type.
  Proof.
    pose proof (cf s (ext x s) e he) as h. strip_truncations. destruct h as [r [hr h]].
    pose proof (ext_continuous x s r hr) as k. strip_truncations. destruct k as [q [hq k]].
    refine (tr (Rmin r q; (Rmin_pos _ _ hr hq, fun s' hs => h s' _ _ _))).
    - exact (Rlt_le_trans _ _ _ hs (Rmin_l r q)).
    - exact (k s' (Rlt_le_trans _ _ _ hs (Rmin_r r q))).
  Qed.

  Lemma integrand_coord_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (i : Fin n) (s : R)
    : continuity_pt (fun s => integrand x s i) s.
  Proof.
    apply continuity_pt_of_full. intros e he.
    pose proof (integrand_continuous cf x s e he) as h. strip_truncations. destruct h as [r [hr h]].
    refine (tr (r; (hr, fun s' hs => _))). rewrite Rdist_sym in hs.
    refine (Rle_lt_trans _ _ _ _ (h s' hs)).
    unfold Rdist. rewrite Rabs_minus_sym.
    exact (coord_le_norm (integrand x s - integrand x s') i).
  Qed.

  Lemma integrand_norm_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (s : R) : continuity_pt (fun s => nV (integrand x s)) s.
  Proof.
    apply continuity_pt_of_full. intros e he.
    pose proof (integrand_continuous cf x s e he) as h. strip_truncations. destruct h as [r [hr h]].
    refine (tr (r; (hr, fun s' hs => _))). rewrite Rdist_sym in hs.
    refine (Rle_lt_trans _ _ _ _ (h s' hs)).
    unfold Rdist. rewrite Rabs_minus_sym.
    exact (normed_triangle_inv Rabs nV _ _).
  Qed.

  Lemma integrand_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C)
    : merely {B : R & forall s, a ≤ s -> s ≤ b -> nV (integrand x s) ≤ B}.
  Proof. exact (continuity_ab_bound _ a b hab (fun s _ _ => (integrand_norm_continuous cf) x s)). Qed.

  (** * 3. The Picard map *)

  Definition picard_int `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (t : R) : V
    := fun i => primitive (fun s => integrand x s i) (integrand_coord_continuous cf x i) a t.

  Lemma picard_int_a `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) : picard_int cf x a = 0.
  Proof. apply path_forall. intro i. exact (primitive_a _ _ a). Qed.

  (** A coordinate moves by at most [B (v - u)] between [u ≤ v]. *)
  Lemma picard_int_coord_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (B : R)
    (hB : forall s, a ≤ s -> s ≤ b -> nV (integrand x s) ≤ B)
    (i : Fin n) (u v : R) (hu : a ≤ u) (uv : u ≤ v) (hv : v ≤ b)
    : Rabs (picard_int cf x v i - (picard_int cf) x u i) ≤ B * (v - u).
  Proof.
    unfold picard_int.
    rewrite (primitive_increment _ _ a u v uv
               (cont_integrable _ (integrand_coord_continuous cf x i) u v uv)).
    apply RiemannInt_abs_bound. intros y h1 h2.
    exact (Rle_trans _ _ _ (coord_le_norm _ i)
             (hB y (Rle_trans _ _ _ hu h1) (Rle_trans _ _ _ h2 hv))).
  Qed.

  Lemma picard_int_coord_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (B : R)
    (hB : forall s, a ≤ s -> s ≤ b -> nV (integrand x s) ≤ B)
    (i : Fin n) (u v : R) (hu1 : a ≤ u) (hu2 : u ≤ b) (hv1 : a ≤ v) (hv2 : v ≤ b)
    : Rabs (picard_int cf x v i - (picard_int cf) x u i) ≤ B * Rabs (v - u).
  Proof.
    destruct (Rle_lt_dec u v) as [uv | vu].
    - rewrite (Rabs_pos_eq (v - u)) by linarith.
      exact (picard_int_coord_le cf x B hB i u v hu1 uv hv2).
    - rewrite Rabs_minus_sym, (Rabs_minus_sym v u), (Rabs_pos_eq (u - v)) by linarith.
      exact (picard_int_coord_le cf x B hB i v u hv1 (Rlt_le_incl _ _ vu) hu2).
  Qed.

  (** The integral is [n B]-Lipschitz on [[a, b]]. *)
  Lemma picard_int_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (B : R)
    (hB : forall s, a ≤ s -> s ≤ b -> nV (integrand x s) ≤ B)
    (u v : R) (hu1 : a ≤ u) (hu2 : u ≤ b) (hv1 : a ≤ v) (hv2 : v ≤ b)
    : nV (picard_int cf x v - (picard_int cf) x u) ≤ of_nat n * (B * Rabs (v - u)).
  Proof.
    refine (Rle_trans _ _ _ (norm_le_sum_coord _) _).
    rewrite <- (sum_fin_const (B * Rabs (v - u)) n).
    apply sum_fin_le. intro i.
    exact (picard_int_coord_abs cf x B hB i u v hu1 hu2 hv1 hv2).
  Qed.

  Context (x0 : V).

  Definition picard_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (t : I) : V := x0 + (picard_int cf) x t.1.

  Lemma picard_fun_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (t u : I)
    : picard_fun cf x t - (picard_fun cf) x u = (picard_int cf) x t.1 - (picard_int cf) x u.1.
  Proof.
    unfold picard_fun. rewrite (abgroup_minus_interchange (op := plus)), (group_inv_r (op := plus)).
    exact (monoid_unit_l (op := plus) _).
  Qed.

  Lemma continuous_picard_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) : @IsContinuous I V (open_metric dI)
                                          (open_metric (norm_dist nV)) (picard_fun cf x).
  Proof.
    apply (snd (continuous_normed_iff Rabs dI nV _)). intros t e he.
    pose proof (integrand_bounded cf x) as hb. strip_truncations. destruct hb as [B hB].
    pose proof (Rle_trans _ _ _ (normed_nonneg (abs := Rabs) (integrand x a)) (hB a (Rle_refl a) hab))
      as B0.
    pose proof (of_nat_nonneg (A := R) n) as n0.
    pose (K := of_nat (A := R) n * B).
    assert (K0 : 0 ≤ K) by exact (Rmult_le_pos _ _ n0 B0).
    assert (hr : 0 < e / (K + 1)) by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < K + 1)).
    refine (tr (e / (K + 1); (hr, fun u hu => _))).
    destruct t as [t [t1 t2]], u as [u [u1 u2]]. cbn in hu.
    rewrite (picard_fun_minus cf). cbn.
    refine (Rle_lt_trans _ _ _ (picard_int_norm_le cf x B hB u t u1 u2 t1 t2) _).
    assert (k1 : of_nat n * (B * Rabs (t - u)) ≤ K * (e / (K + 1))).
    { refine (Rle_rewrite_l (_ : K * Rabs (t - u) = _) _); [unfold K; cring_paths | ].
      exact (Rmult_le_compat_l _ _ _ K0 (Rlt_le_incl _ _ hu)). }
    assert (k2 : (K + 1) * (e / (K + 1)) = e).
    { cfield_paths. repeat split; positivity. }
    assert (k3 : K * (e / (K + 1)) < (K + 1) * (e / (K + 1))).
    { refine (Rmult_lt_compat_r _ _ _ hr _). linarith. }
    linarith.
  Qed.

  (** Teschl's [K]. *)
  Definition picard `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) : C
    := Build_ContinuousMap I V _ _ (picard_fun cf x) (continuous_picard_fun cf x).

  Lemma picard_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f) (x : C) (t : I) : picard cf x t = x0 + (picard_int cf) x t.1.
  Proof. reflexivity. Qed.

End PicardMap.

(** * 4. Examples *)

Example clamp_pt_at `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (s : R)
  : (clamp_pt 0 1 (Rlt_le_incl _ _ Rlt_0_1) s).1 = clamp 0 1 s
  := idpath.

(** The zero field is continuous. *)
Example iscontinuousfield_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat}
  : IsContinuousField (n := n) (fun _ _ => 0).
Proof.
  intros t y e he. refine (tr (1; (Rlt_0_1, fun s z _ _ => _))).
  rewrite (group_inv_r (op := plus)), (normed_norm_zero Rabs (inner_norm dot)). exact he.
Qed.
