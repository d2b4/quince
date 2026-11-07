(** The fundamental lemma of the calculus of variations, and du Bois-Reymond's lemma. A
    variation on [[a, b]] is a differentiable [η] with derivative [η'] continuous on [[a, b]]
    and [η a = η b = 0] ([IsVariation]). For [ξ] continuous on [[a, b]], with [a < b]:

    - if [∫ₐᵇ ξ η' = 0] for every variation, [ξ] is constant on [[a, b]] ([du_bois_reymond]);
    - if [∫ₐᵇ ξ η = 0] for every variation, [ξ] is zero on [[a, b]] ([fundamental_lemma]).

    For du Bois-Reymond, with [C] the mean of [ξ], the primitive [η x = ∫ₐˣ (ξ - C)] is a
    variation, and [∫ ξ η' = 0] becomes [∫ (ξ - C)² = 0]; a continuous nonnegative function with
    integral zero vanishes (Analysis/IntegralPositive). [ξ] is continuous only on [[a, b]], so the
    primitive is taken of [ξ] read through the clamp onto [[a, b]], which is continuous
    everywhere. The fundamental lemma follows: with [F] the primitive of [ξ], integration by
    parts turns [∫ ξ η = 0] into [∫ F η' = 0], so [F] is constant on [[a, b]], and its
    derivative [ξ] is zero there, at the endpoints too ([deriv_flat]).

    Liberzon proves the fundamental lemma with a bump [(x - c)² (x - d)²] on an interval where
    [ξ > 0]; the route through du Bois-Reymond here needs no bump. Excluded middle enters
    through section 5's integral, as a section hypothesis.

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, Lemma 2.1, p. 30, and Lemma 2.2, p. 33, read in the
    author's PDF (dated August 9, 2011) on 2026-11-07; his [η] is [C¹] on [[a, b]], and the
    variations here, differentiable on [R], are fewer, so the hypothesis is weaker.

    Contents:
    1. Variations
    2. Flat maps and clamped extensions
    3. du Bois-Reymond's lemma
    4. The fundamental lemma

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Field.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives ExtremeValue
  Integral IntegralLinear IntegralContinuous IntegralPositive ImproperShift IntegrationRules
  Primitive.
Local Open Scope hierarchy_scope.

(** * 1. Variations *)

(** [η] is a variation on [[a, b]] with derivative [η']. *)
Definition IsVariation (a b : R) (eta deta : R -> R) : Type
  := prod (prod (forall x, derivable_pt_lim eta x (deta x)) (continuous_on deta a b))
          (prod (eta a = 0) (eta b = 0)).

Example isvariation_zero (a b : R) : IsVariation a b (fun _ => 0) (fun _ => 0)
  := ((fun x => derivable_pt_lim_const 0 x, continuous_on_const 0 a b), (idpath, idpath)).

(** * 2. Flat maps and clamped extensions *)

Lemma sq_eq_zero (x : R) (h : x * x = 0) : x = 0.
Proof.
  apply Rabs_eq_0. destruct (Rle_lt_dec (Rabs x) 0) as [n | p].
  { exact (Rle_antisym _ _ n (Rabs_pos x)). }
  assert (nx : x <> 0) by (intro e; rewrite e, Rabs_R0 in p; exact (Rlt_irrefl 0 p)).
  pose proof (Rsqr_pos x nx) as q. rewrite h in q. exact (Empty_rec (Rlt_irrefl 0 q)).
Qed.

(** A map constant on [[u, v]], with [u < v], has derivative zero at each point of it. *)
Lemma deriv_flat (F : R -> R) (u v x l : R) (uv : u < v) (ux : u ≤ x) (xv : x ≤ v)
  (hz : forall y, u ≤ y -> y ≤ v -> F y = F x) (hF : derivable_pt_lim F x l)
  : l = 0.
Proof.
  apply Rabs_eq_0. destruct (Rle_lt_dec (Rabs l) 0) as [n | p].
  { exact (Rle_antisym _ _ n (Rabs_pos l)). }
  refine (Empty_rec (Trunc_rec _ (hF (Rabs l) p))). intros [d [pd Hd]].
  (* an increment inside [[u, v]] and within [d] of [0] *)
  assert (K : {k : R & prod (prod (k <> 0) (Rabs k < d)) (prod (u ≤ x + k) (x + k ≤ v))}).
  { destruct (Rle_lt_dec v x) as [vx | xv'].
    - assert (xu : 0 < x - u) by linarith.
      pose proof (Rmin_l d (x - u)) as M1. pose proof (Rmin_r d (x - u)) as M2.
      set (m := Rmin d (x - u)) in *.
      pose proof (Rhalf_pos m (Rmin_pos _ _ pd xu)) as m2. pose proof (Rhalf_sum m) as ms.
      exists (- (m / 2)). refine ((_, _), (_, _)).
      + intro e. linarith.
      + assert (q : - (m / 2) < 0) by linarith. rewrite (Rabs_left _ q). linarith.
      + linarith.
      + linarith.
    - assert (vx : 0 < v - x) by linarith.
      pose proof (Rmin_l d (v - x)) as M1. pose proof (Rmin_r d (v - x)) as M2.
      set (m := Rmin d (v - x)) in *.
      pose proof (Rhalf_pos m (Rmin_pos _ _ pd vx)) as m2. pose proof (Rhalf_sum m) as ms.
      exists (m / 2). refine ((_, _), (_, _)).
      + intro e. linarith.
      + rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ m2)). linarith.
      + linarith.
      + linarith. }
  destruct K as [k [[nk dk] [k1 k2]]].
  pose proof (Hd k nk (Rlt_rewrite_l (Rdist_0_r k)^ dk)) as H.
  rewrite (hz _ k1 k2) in H.
  assert (e : (F x - F x) / k = 0) by ring_paths. rewrite e in H.
  rewrite Rdist_sym, Rdist_0_r in H. exact (Rlt_irrefl _ H).
Qed.

(** A map continuous on [[a, b]], read through the clamp onto [[a, b]], is continuous
    everywhere, and agrees with the map on [[a, b]]. *)
Lemma continuity_pt_clamped (xi : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on xi a b)
  (x : R) : continuity_pt (fun t => xi (clamp a b t)) x.
Proof.
  exact (continuity_pt_comp (clamp a b) xi x (continuity_pt_clamp a b x)
           (hc _ (clamp_lo a b x) (clamp_hi a b x hab))).
Qed.

Example clamp_inside_ab (xi : R -> R) (a b x : R) (ax : a ≤ x) (xb : x ≤ b)
  : xi (clamp a b x) = xi x
  := ap xi (clamp_id a b x ax xb).

Section Variations.

  Context `{ExcludedMiddle} (a b : R) (hab : a < b).

  Local Definition hab0 : a ≤ b := Rlt_le_incl _ _ hab.

  Local Definition cint (f : R -> R) (hf : continuous_on f a b) : Riemann_integrable f a b
    := continuity_implies_RiemannInt f a b hab0 hf.

  (** * 3. du Bois-Reymond's lemma *)

  Theorem du_bois_reymond (xi : R -> R) (hxi : continuous_on xi a b)
    (h0 : forall eta deta, IsVariation a b eta deta
          -> forall pr, RiemannInt (fun x => xi x * deta x) a b pr = 0)
    : forall x, a ≤ x -> x ≤ b -> xi x = xi a.
  Proof.
    pose proof hab0 as ab.
    pose proof (continuity_pt_clamped xi a b ab hxi) as hxt.
    set (C := RiemannInt xi a b (cint xi hxi) / (b - a)).
    pose (g := fun t => xi (clamp a b t) - C).
    assert (hg : forall t, continuity_pt g t)
      by (intro t; exact (continuity_pt_minus _ _ t (hxt t) (continuity_pt_const C t))).
    assert (hm : continuous_on (fun t => xi t - C) a b)
      by (intros t t1 t2; exact (continuity_pt_minus _ _ t (hxi t t1 t2) (continuity_pt_const C t))).
    (* [ξ - C] has integral zero *)
    assert (I0 : RiemannInt (fun t => xi t - C) a b (cint _ hm) = 0).
    { rewrite (RiemannInt_minus xi (fun _ => C) a b (cint xi hxi) (Riemann_integrable_const C a b ab)).
      rewrite RiemannInt_const. unfold C.
      assert (ba : 0 < b - a) by linarith. field_paths. exact (Rlt_Req_neq' _ ba). }
    assert (pg : forall u v, u ≤ v -> Riemann_integrable g u v)
      by (intros u v uv; exact (continuity_implies_RiemannInt g u v uv (fun t _ _ => hg t))).
    assert (gab : forall t, a ≤ t -> t ≤ b -> g t = xi t - C)
      by (intros t t1 t2; unfold g; rewrite (clamp_id a b t t1 t2); reflexivity).
    (* so its primitive is a variation *)
    assert (hv : IsVariation a b (primitive g hg a) g).
    { refine ((fun x => derivable_pt_lim_primitive g hg a x, fun t _ _ => hg t), (primitive_a g hg a, _)).
      rewrite (primitive_le g hg a b ab (pg a b ab)).
      rewrite (RiemannInt_ext_on g (fun t => xi t - C) a b _ (cint _ hm) gab). exact I0. }
    assert (hxg : continuous_on (fun t => xi t * g t) a b)
      by (intros t t1 t2; exact (continuity_pt_mult _ _ t (hxi t t1 t2) (hg t))).
    assert (hcm : continuous_on (fun t => C * (xi t - C)) a b)
      by (intros t t1 t2; exact (continuity_pt_scal C _ t (hm t t1 t2))).
    assert (hd : continuous_on (fun t => xi t * g t - C * (xi t - C)) a b)
      by (intros t t1 t2; exact (continuity_pt_minus _ _ t (hxg t t1 t2) (hcm t t1 t2))).
    assert (hsq : continuous_on (fun t => (xi t - C) * (xi t - C)) a b)
      by (intros t t1 t2; exact (continuity_pt_mult _ _ t (hm t t1 t2) (hm t t1 t2))).
    (* [∫ (ξ - C)² = ∫ ξ η' - C ∫ (ξ - C) = 0] *)
    assert (I1 : RiemannInt (fun t => (xi t - C) * (xi t - C)) a b (cint _ hsq) = 0).
    { assert (E : forall t, a ≤ t -> t ≤ b
                  -> (xi t - C) * (xi t - C) = xi t * g t - C * (xi t - C)).
      { intros t t1 t2. rewrite (gab t t1 t2). ring_paths. }
      rewrite (RiemannInt_ext_on _ _ a b _ (cint _ hd) E).
      rewrite (RiemannInt_minus _ _ a b (cint _ hxg) (cint _ hcm)).
      rewrite (RiemannInt_scal C _ a b (cint _ hm)), I0.
      rewrite (h0 _ _ hv). ring_paths. }
    intros x x1 x2.
    pose proof (sq_eq_zero _ (RiemannInt_nonneg_zero _ a b hab hsq (fun t _ _ => Rle_0_sqr _)
                                _ I1 x x1 x2)) as ex.
    pose proof (sq_eq_zero _ (RiemannInt_nonneg_zero _ a b hab hsq (fun t _ _ => Rle_0_sqr _)
                                _ I1 a (Rle_refl a) ab)) as ea.
    linarith.
  Qed.

  (** * 4. The fundamental lemma *)

  Theorem fundamental_lemma (xi : R -> R) (hxi : continuous_on xi a b)
    (h0 : forall eta deta, IsVariation a b eta deta
          -> forall pr, RiemannInt (fun x => xi x * eta x) a b pr = 0)
    : forall x, a ≤ x -> x ≤ b -> xi x = 0.
  Proof.
    pose proof hab0 as ab.
    pose proof (continuity_pt_clamped xi a b ab hxi) as hxt.
    pose (F := primitive _ hxt a).
    pose proof (derivable_pt_lim_primitive _ hxt a) as hF.
    (* [∫ F η' = - ∫ ξ η = 0], so [F] is constant on [[a, b]] *)
    assert (hD : forall x, a ≤ x -> x ≤ b -> F x = F a).
    { refine (du_bois_reymond F (fun t _ _ => derivable_continuous_pt F t _ (hF t)) _).
      intros eta deta hv pr.
      assert (ce : forall t, continuity_pt eta t)
        by (intro t; exact (derivable_continuous_pt eta t _ (fst (fst hv) t))).
      assert (c1 : continuous_on (fun t => xi (clamp a b t) * eta t) a b)
        by (intros t _ _; exact (continuity_pt_mult _ _ t (hxt t) (ce t))).
      assert (c2 : continuous_on (fun t => xi t * eta t) a b)
        by (intros t t1 t2; exact (continuity_pt_mult _ _ t (hxi t t1 t2) (ce t))).
      rewrite (RiemannInt_by_parts F _ eta deta a b (fun x _ _ => hF x)
                 (fun x _ _ => fst (fst hv) x) pr (cint _ c1)).
      rewrite (RiemannInt_ext_on _ (fun t => xi t * eta t) a b _ (cint _ c2)
                 (fun t t1 t2 => ap (fun w => xi w * eta t) (clamp_id a b t t1 t2))).
      rewrite (h0 eta deta hv), (fst (snd hv)), (snd (snd hv)). ring_paths. }
    intros x x1 x2.
    rewrite <- (ap xi (clamp_id a b x x1 x2)).
    exact (deriv_flat F a b x _ hab x1 x2 (fun y y1 y2 => hD y y1 y2 @ (hD x x1 x2)^) (hF x)).
  Qed.

End Variations.
