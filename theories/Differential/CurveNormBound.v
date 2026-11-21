(** Increments of a curve in [Rⁿ] bounded by the norm of its derivative. If [X : R → Rⁿ] has
    coordinate derivatives [D s] on [[u, w]] and [‖D s‖ ≤ φ'(s)] there, then
    [‖X w - X u‖ ≤ φ w - φ u] ([curve_increment_norm_le]). With [v = X w - X u], the real
    function [s ↦ ⟨v, X s⟩] has derivative [⟨v, D s⟩ ≤ ‖v‖ φ'(s)] (Cauchy–Schwarz), so its
    increment [⟨v, v⟩ = ‖v‖²] is at most [‖v‖ (φ w - φ u)]; no integral is used. Two
    corollaries: a curve with [‖X'‖ ≤ M] on [[a, b]] moves at most [M |t - t₀|]
    ([curve_norm_lipschitz]), and the sharp bound [‖∫ₐᵗ g‖ ≤ |∫ₐᵗ ‖g‖|] for the coordinatewise
    integral ([integral_vec_norm_le]), without the factor [n] that bounding the norm by the
    sum of the coordinates would give.

    Original, for G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the
    author's preliminary version of the AMS book (preface dated April 2012), Theorem 2.2,
    p. 38, whose solution stays in [B̄_δ(x₀)] for [t ∈ [t₀, t₀ + T₀]] with [T₀ ≤ δ/M]; that
    needs the bound without [n].

    Contents:
    1. The increment of a curve
    2. Corollaries
    3. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives Continuity Primitive LineDerivative PowerIncrement.
From Quince.Topology Require Import InnerNorm.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. The increment of a curve *)

(** [s ↦ ⟨v, X s⟩] has derivative [⟨v, D⟩] where [X] has coordinate derivatives [D]. *)
Lemma dot_curve_deriv `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (v : fvec (R := R) n)
    (X : R -> fvec (R := R) n) (D : fvec (R := R) n) (t : R)
    (hX : forall i, derivable_pt_lim (fun s => X s i) t (D i))
  : derivable_pt_lim (fun s => dot v (X s)) t (dot v D).
Proof.
  exact (derivable_pt_lim_sum_fin n (fun j s => v j * X s j) (fun j => v j * D j) t
           (fun j => derivable_pt_lim_scal (v j) _ t _ (hX j))).
Qed.

(** [a² ≤ a b] with [b ≥ 0] gives [a ≤ b]. *)
Lemma le_of_square_le_mult `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (b0 : 0 ≤ b)
    (h : a * a ≤ a * b) : a ≤ b.
Proof.
  destruct (Rle_lt_dec a b) as [ok | bad]; [exact ok |].
  assert (q : 0 < a * (a - b)) by (apply Rmult_lt_0_compat; linarith).
  assert (e : a * (a - b) = a * a - a * b) by cring_paths.
  rewrite e in q. linarith.
Qed.

Theorem curve_increment_norm_le `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (X D : R -> fvec (R := R) n) (phi dphi : R -> R) (u w : R) (uw : u ≤ w)
    (hX : forall s i, u ≤ s -> s ≤ w -> derivable_pt_lim (fun r => X r i) s (D s i))
    (hphi : forall s, u ≤ s -> s ≤ w -> derivable_pt_lim phi s (dphi s))
    (hb : forall s, u ≤ s -> s ≤ w -> inner_norm dot (D s) ≤ dphi s)
  : inner_norm dot (X w - X u) ≤ phi w - phi u.
Proof.
  set (v := X w - X u).
  assert (p0 : 0 - 0 ≤ phi w - phi u).
  { refine (increment_le_deriv (fun _ => 0) phi (fun _ => 0) dphi u w uw
              (fun s _ _ => derivable_pt_lim_const 0 s) hphi (fun s s0 s1 => _)).
    exact (Rle_trans _ _ _ (inner_norm_nonneg dot (D s)) (hb s s0 s1)). }
  apply le_of_square_le_mult; [linarith |].
  assert (hfg : forall s, u ≤ s -> s ≤ w -> dot v (D s) ≤ inner_norm dot v * dphi s).
  { intros s s0 s1.
    refine (Rle_trans _ _ _ (Rle_abs _) (Rle_trans _ _ _ (inner_abs_le_norm dot v (D s)) _)).
    exact (Rmult_le_compat_l _ _ _ (inner_norm_nonneg dot v) (hb s s0 s1)). }
  pose proof (increment_le_deriv (fun s => dot v (X s)) (fun s => inner_norm dot v * phi s)
                (fun s => dot v (D s)) (fun s => inner_norm dot v * dphi s) u w uw
                (fun s s0 s1 => dot_curve_deriv v X (D s) s (fun i => hX s i s0 s1))
                (fun s s0 s1 => derivable_pt_lim_scal _ _ s _ (hphi s s0 s1)) hfg) as k.
  cbn beta in k. rewrite (inner_norm_square dot v).
  assert (e : dot v (X w) - dot v (X u) = dot v v)
    by (rewrite <- dot_neg_r, <- dot_plus_r; reflexivity).
  assert (e2 : inner_norm dot v * phi w - inner_norm dot v * phi u
               = inner_norm dot v * (phi w - phi u)) by cring_paths.
  rewrite e, e2 in k. exact k.
Qed.

(** * 2. Corollaries *)

Lemma norm_minus_sym `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (u v : fvec (R := R) n)
  : inner_norm dot (u - v) = inner_norm dot (v - u).
Proof. rewrite <- (minus_sym dot u v). exact (inner_norm_neg dot _). Qed.

(** [‖X'‖ ≤ M] on [[a, b]] gives [‖X t - X t₀‖ ≤ M |t - t₀|] there, on either side of [t₀]. *)
Theorem curve_norm_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (X D : R -> fvec (R := R) n) (M a b : R)
    (hX : forall s i, a ≤ s -> s ≤ b -> derivable_pt_lim (fun r => X r i) s (D s i))
    (hb : forall s, a ≤ s -> s ≤ b -> inner_norm dot (D s) ≤ M)
    (t0 t : R) (a0 : a ≤ t0) (b0 : t0 ≤ b) (a1 : a ≤ t) (b1 : t ≤ b)
  : inner_norm dot (X t - X t0) ≤ M * Rabs (t - t0).
Proof.
  assert (hphi : forall s, derivable_pt_lim (fun r => M * r) s M).
  { intro s. pose proof (derivable_pt_lim_scal M idmap s 1 (derivable_pt_lim_id s)) as h.
    assert (e : M * 1 = M) by cring_paths. rewrite e in h. exact h. }
  destruct (Rle_lt_dec t0 t) as [h | h].
  - assert (p : 0 ≤ t - t0) by linarith. rewrite (Rabs_pos_eq _ p).
    pose proof (curve_increment_norm_le X D (fun r => M * r) (fun _ => M) t0 t h
                  (fun s i s0 s1 => hX s i ltac:(linarith) ltac:(linarith))
                  (fun s _ _ => hphi s) (fun s s0 s1 => hb s ltac:(linarith) ltac:(linarith))) as k.
    cbn beta in k. assert (e : M * t - M * t0 = M * (t - t0)) by cring_paths.
    rewrite e in k. exact k.
  - assert (p : t - t0 < 0) by linarith. assert (ht : t ≤ t0) by linarith.
    rewrite (Rabs_left _ p), norm_minus_sym.
    pose proof (curve_increment_norm_le X D (fun r => M * r) (fun _ => M) t t0 ht
                  (fun s i s0 s1 => hX s i ltac:(linarith) ltac:(linarith))
                  (fun s _ _ => hphi s) (fun s s0 s1 => hb s ltac:(linarith) ltac:(linarith))) as k.
    cbn beta in k. assert (e : M * t0 - M * t = M * - (t - t0)) by cring_paths.
    rewrite e in k. exact k.
Qed.

(** [‖∫ₐᵗ g‖ ≤ |∫ₐᵗ ‖g‖|], the integral of [g] taken coordinatewise. *)
Theorem integral_vec_norm_le `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (g : R -> fvec (R := R) n) (cg : forall i x, continuity_pt (fun s => g s i) x)
    (cn : forall x, continuity_pt (fun s => inner_norm dot (g s)) x) (a t : R)
  : inner_norm dot (fun i => primitive (fun s => g s i) (cg i) a t)
    ≤ Rabs (primitive (fun s => inner_norm dot (g s)) cn a t).
Proof.
  set (X := fun s (i : Fin n) => primitive (fun r => g r i) (cg i) a s).
  set (phi := primitive (fun s => inner_norm dot (g s)) cn a).
  assert (X0 : X a = 0) by (apply path_forall; intro i; exact (primitive_a _ _ a)).
  assert (phi0 : phi a = 0) by exact (primitive_a _ _ a).
  assert (hX : forall s i, derivable_pt_lim (fun r => X r i) s (g s i))
    by (intros s i; exact (derivable_pt_lim_primitive _ (cg i) a s)).
  assert (e : X t - 0 = X t)
    by (apply path_forall; intro i; change (X t i + - 0 = X t i); cring_paths).
  change (inner_norm dot (X t) ≤ Rabs (phi t)).
  destruct (Rle_lt_dec a t) as [h | h].
  - pose proof (curve_increment_norm_le X g phi (fun s => inner_norm dot (g s)) a t h
                  (fun s i _ _ => hX s i) (fun s _ _ => derivable_pt_lim_primitive _ cn a s)
                  (fun s _ _ => Rle_refl _)) as k.
    assert (e2 : phi t - 0 = phi t) by cring_paths.
    rewrite X0, phi0, e, e2 in k. exact (Rle_trans _ _ _ k (Rle_abs _)).
  - assert (ht : t ≤ a) by linarith.
    pose proof (curve_increment_norm_le X g phi (fun s => inner_norm dot (g s)) t a ht
                  (fun s i _ _ => hX s i) (fun s _ _ => derivable_pt_lim_primitive _ cn a s)
                  (fun s _ _ => Rle_refl _)) as k.
    assert (e2 : 0 - phi t = - phi t) by cring_paths.
    rewrite X0, phi0, norm_minus_sym, e, e2 in k. refine (Rle_trans _ _ _ k _).
    rewrite <- Rabs_Ropp. exact (Rle_abs _).
Qed.

(** * 3. Example *)

(** The line [t ↦ t v] moves at most [‖v‖ (t - t₀)]: its derivative is [v] everywhere. *)
Example curve_norm_lipschitz_line `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (v : fvec (R := R) n) (t0 t : R) (h : t0 ≤ t)
  : inner_norm dot ((fun s (i : Fin n) => v i * s) t - (fun s (i : Fin n) => v i * s) t0)
    ≤ inner_norm dot v * Rabs (t - t0).
Proof.
  refine (curve_norm_lipschitz _ (fun _ => v) _ t0 t (fun s i _ _ => _)
            (fun s _ _ => Rle_refl _) t0 t (Rle_refl _) h h (Rle_refl _)).
  pose proof (derivable_pt_lim_scal (v i) idmap s 1 (derivable_pt_lim_id s)) as d.
  assert (e : v i * 1 = v i) by cring_paths. rewrite e in d. exact d.
Qed.
