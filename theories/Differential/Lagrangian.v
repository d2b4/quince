(** Lagrangians of the calculus of variations, and their calculus along curves. A function
    [F u z] of two variables has the derivative [(p, q)] at [(u, z)] when the error of the
    linear approximation is small against [|h| + |k|] ([HasDeriv2]); a function of three
    variables is jointly continuous at a point when its values are within [ε] on a cube around
    it ([cont3_at]). The action of a curve [u] with derivative [u'] under a Lagrangian
    [L x u z] is [∫ₐᵇ L (x, u, u')] ([action]).

    Along a line, [s ↦ F (u + s α) (z + s β)] has the derivative [p α + q β]
    ([deriv2_line]): the error at [(s α, s β)] is at most [ε |s| (|α| + |β|)], so the
    difference quotient is within [ε] of [p α + q β] once [ε] is divided by [|α| + |β| + 1]. A
    jointly continuous function of three variables composed with three jointly continuous
    functions of [(t, x)] is jointly continuous ([cont2_comp3]), so the integrand
    [L (w, u w + s η w, u' w + s η' w)] is jointly continuous in [(s, w)] ([cont2_along]), and
    continuous in [w] for fixed [s] ([cont2_slice], [continuity_along]).

    Original, after the proofs of Analysis/JointContinuity and Analysis/Derivatives'
    [derivable_pt_lim_quadratic].

    Contents:
    1. Lagrangians and actions
    2. Derivatives along lines, and joint continuity

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle
  Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives Integral ParamContinuity
  JointContinuity.
Local Open Scope hierarchy_scope.

(** * 1. Lagrangians and actions *)

(** [F] has the derivative [(p, q)] at [(u, z)]. *)
Definition HasDeriv2 `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : R -> R -> R) (u z p q : R) : Type
  := forall eps, 0 < eps -> merely {d : R & prod (0 < d) (forall h k, Rabs h < d -> Rabs k < d
       -> Rabs (F (u + h) (z + k) - F u z - (p * h + q * k)) ≤ eps * (Rabs h + Rabs k))}.

Example hasderiv2_linear `{lem : ExcludedMiddle} `{ua : Univalence}
  (c e u z : R) : HasDeriv2 (fun u z => c * u + e * z) u z c e.
Proof.
  intros eps he. apply tr. exists 1. refine (Rlt_0_1, fun h k _ _ => _).
  assert (E : c * (u + h) + e * (z + k) - (c * u + e * z) - (c * h + e * k) = 0) by cring_paths.
  rewrite E, Rabs_R0. pose proof (Rabs_pos h). pose proof (Rabs_pos k).
  refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ he) _). linarith.
Qed.

(** [F] is jointly continuous at [(x, u, z)]. *)
Definition cont3_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : R -> R -> R -> R) (x u z : R) : Type
  := forall eps, 0 < eps -> merely {d : R & prod (0 < d) (forall x' u' z', Rdist x' x < d
       -> Rdist u' u < d -> Rdist z' z < d -> Rdist (F x' u' z') (F x u z) < eps)}.

Example cont3_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (k x u z : R) : cont3_at (fun _ _ _ => k) x u z.
Proof.
  intros eps he. apply tr. exists 1. refine (Rlt_0_1, fun _ _ _ _ _ _ => _).
  exact (Rlt_rewrite_l (Rdist_eq k)^ he).
Qed.

(** The action of the curve [u] with derivative [du]. *)
Definition action `{lem : ExcludedMiddle} `{ua : Univalence}
  (Lag : R -> R -> R -> R) (a b : R) (u du : R -> R)
  (pr : Riemann_integrable (fun x => Lag x (u x) (du x)) a b) : R
  := RiemannInt (fun x => Lag x (u x) (du x)) a b pr.

Example action_const `{lem : ExcludedMiddle} `{ua : Univalence} (c a b : R) (u du : R -> R)
  (pr : Riemann_integrable (fun x => (fun _ _ _ => c) x (u x) (du x)) a b)
  : action (fun _ _ _ => c) a b u du pr = c * (b - a)
  := RiemannInt_const c a b pr.

(** * 2. Derivatives along lines, and joint continuity *)

Lemma deriv2_line `{lem : ExcludedMiddle} `{ua : Univalence} (F : R -> R -> R) (u z al be t p q : R)
  (hF : HasDeriv2 F (u + t * al) (z + t * be) p q)
  : derivable_pt_lim (fun s => F (u + s * al) (z + s * be)) t (p * al + q * be).
Proof.
  intros eps he.
  pose proof (Rabs_pos al) as A. pose proof (Rabs_pos be) as B.
  assert (pK : 0 < Rabs al + Rabs be + 1) by linarith.
  set (K := Rabs al + Rabs be + 1) in *.
  assert (eK : eps / K * K = eps) by (cfield_paths; repeat split; positivity).
  refine (Trunc_functor (-1) _ (hF (eps / K) (Rdiv_pos _ _ he pK))). intros [d [pd hd]].
  assert (dK : d / K * K = d) by (cfield_paths; repeat split; positivity).
  exists (d / K). refine (Rdiv_pos _ _ pd pK, fun k nk hk => _).
  pose proof (Rlt_rewrite_l (Rdist_0_r k) hk) as hk'.
  pose proof (Rabs_pos k) as k0.
  (* both increments [k al] and [k be] are within [d] *)
  assert (kK : Rabs k * K < d) by exact (Rlt_rewrite_r dK (Rmult_lt_compat_r _ _ _ pK hk')).
  assert (ka : Rabs (k * al) < d).
  { rewrite Rabs_mult. refine (Rle_lt_trans _ _ _ (Rmult_le_compat_l _ _ _ k0 _) kK).
    unfold K. linarith. }
  assert (kb : Rabs (k * be) < d).
  { rewrite Rabs_mult. refine (Rle_lt_trans _ _ _ (Rmult_le_compat_l _ _ _ k0 _) kK).
    unfold K. linarith. }
  pose proof (hd _ _ ka kb) as E.
  pose proof (quotient_error (fun s => F (u + s * al) (z + s * be)) t (p * al + q * be) k nk) as Q.
  cbn beta in Q.
  assert (e1 : u + (t + k) * al = u + t * al + k * al) by cring_paths.
  assert (e2 : z + (t + k) * be = z + t * be + k * be) by cring_paths.
  assert (e3 : (p * al + q * be) * k = p * (k * al) + q * (k * be)) by cring_paths.
  rewrite e1, e2 in Q |- *. rewrite e3 in Q.
  rewrite !Rabs_mult in E.
  set (M := eps / K) in *.
  (* the error of the quotient, times [|k|], is at most [M (|al| + |be|) |k|] *)
  assert (R1 : Rabs ((F (u + t * al + k * al) (z + t * be + k * be) - F (u + t * al) (z + t * be))
                     / k - (p * al + q * be)) * Rabs k
               ≤ (M * (Rabs al + Rabs be)) * Rabs k).
  { rewrite Q. refine (Rle_trans _ _ _ E _). refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths. }
  pose proof (Rmult_le_reg_r _ _ _ (Rabs_pos_lt k nk) R1) as R2.
  assert (MK : M * K = M * (Rabs al + Rabs be) + M) by (unfold K; cring_paths).
  assert (M0 : 0 < M) by exact (Rdiv_pos _ _ he pK).
  unfold Rdist. linarith.
Qed.

Lemma cont2_comp3 `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : R -> R -> R -> R) (f0 f1 f2 : R -> R -> R) (t0 x0 : R)
  (h0 : cont2_at f0 t0 x0) (h1 : cont2_at f1 t0 x0) (h2 : cont2_at f2 t0 x0)
  (hF : cont3_at F (f0 t0 x0) (f1 t0 x0) (f2 t0 x0))
  : cont2_at (fun t x => F (f0 t x) (f1 t x) (f2 t x)) t0 x0.
Proof.
  intros eps he.
  refine (Trunc_rec _ (hF eps he)). intros [d [pd hd]].
  refine (near2_mono _ _ _ _ (fun t x H => hd _ _ _ (fst (fst H)) (snd (fst H)) (snd H))
            (near2_and _ _ _ _ (near2_and _ _ _ _ (h0 d pd) (h1 d pd)) (h2 d pd))).
Qed.

Lemma cont2_slice `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R -> R) (t0 x0 : R) (hf : cont2_at f t0 x0)
  : continuity_pt (f t0) x0.
Proof.
  apply continuity_pt_of_full. intros eps he.
  refine (Trunc_functor (-1) _ (hf eps he)). intros [r [pr hr]].
  exists r. refine (pr, fun x hx => hr t0 x _ hx).
  exact (Rlt_rewrite_l (Rdist_eq t0)^ pr).
Qed.

(** The integrand along [u + s η], jointly in [(s, x)]. *)
Lemma cont2_along `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : R -> R -> R -> R) (hF : forall x u z, cont3_at F x u z)
  (u du eta deta : R -> R) (t x : R) (hu : continuity_pt u x) (hdu : continuity_pt du x)
  (he : continuity_pt eta x) (hde : continuity_pt deta x)
  : cont2_at (fun s w => F w (u w + s * eta w) (du w + s * deta w)) t x.
Proof.
  refine (cont2_comp3 F (fun _ w => w) (fun s w => u w + s * eta w)
            (fun s w => du w + s * deta w) t x (cont2_snd t x) _ _ (hF _ _ _)).
  - exact (cont2_plus _ _ t x (cont2_comp u _ t x (cont2_snd t x) hu)
             (cont2_mult _ _ t x (cont2_fst t x) (cont2_comp eta _ t x (cont2_snd t x) he))).
  - exact (cont2_plus _ _ t x (cont2_comp du _ t x (cont2_snd t x) hdu)
             (cont2_mult _ _ t x (cont2_fst t x) (cont2_comp deta _ t x (cont2_snd t x) hde))).
Qed.

(** The integrand along [u]. *)
Lemma continuity_along `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : R -> R -> R -> R) (hF : forall x u z, cont3_at F x u z)
  (u du : R -> R) (x : R) (hu : continuity_pt u x) (hdu : continuity_pt du x)
  : continuity_pt (fun w => F w (u w) (du w)) x.
Proof.
  exact (cont2_slice _ 0 x (cont2_comp3 F (fun _ w => w) (fun _ w => u w) (fun _ w => du w) 0 x
           (cont2_snd 0 x) (cont2_comp u _ 0 x (cont2_snd 0 x) hu)
           (cont2_comp du _ 0 x (cont2_snd 0 x) hdu) (hF _ _ _))).
Qed.
