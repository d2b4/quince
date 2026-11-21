(** The chain rule along a curve in [Rⁿ]. If [g] is smooth on an open [W ⊆ Rⁿ], the curve
    [y : R → Rⁿ] has the derivative [v] at [t] coordinate by coordinate, and [y t ∈ W], then

      [(g ∘ y)'(t) = Σⱼ ∂ⱼ g(y t) vⱼ]  ([curve_chain]).

    Hadamard's lemma (Differential/Hadamard) on a ball about [c = y t] inside [W] writes
    [g z = g c + Σⱼ (zⱼ - cⱼ) Gⱼ z] with [Gⱼ] smooth, so continuous, and [Gⱼ c = ∂ⱼ g(c)]. Along
    the curve each term is a product whose first factor vanishes at [t] and whose second is
    continuous there, and such a product has the derivative [u'(t) v(t)]
    ([derivable_pt_lim_mult_vanish]); the curve stays in the ball near [t], being continuous.

    Written here, for Michor, *Topics in Differential Geometry* (2008), author's PDF, the proof
    of Lemma 3.6, p. 23 (rendered 2026-11-20), whose integral curves are read in a chart: a
    solution of the system in the chart, carried to the manifold, is tested on [f ∘ ψ] by this
    rule.

    Contents:
    1. A product that vanishes at the point
    2. The chain rule along a curve
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives PartialIncrement OpenVec
  JointContinuityVec LineDerivative.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn Atlas ClosedBall Hadamard BumpCover.

Local Open Scope hierarchy_scope.

(** * 1. A product that vanishes at the point *)

(** [u t = 0] and [v] continuous at [t] give [(u v)'(t) = u'(t) v(t)]. *)
Lemma derivable_pt_lim_mult_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v : R -> R) (t a : R) (u0 : u t = 0) (hu : derivable_pt_lim u t a)
  (hv : continuity_pt v t)
  : derivable_pt_lim (fun s => u s * v s) t (a * v t).
Proof.
  assert (hv' : limit_pt (fun h => v (t + h)) 0 (v t)).
  { intros eps pe. exact (near_shift t _ (hv eps pe)). }
  refine (limit_ext _ _ 0 _ (fun h => _) (limit_mult _ _ 0 a (v t) hu hv')).
  cbn beta. rewrite u0. cring_paths.
Qed.

(** * 2. The chain rule along a curve *)

Section CurveChain.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Lemma sub_self_vec (c : fvec (R := R) n) : c - c = 0.
  Proof. apply path_forall; intro j. change (c j - c j = 0). cring_paths. Qed.

  (** The centre of a ball of positive radius lies in it. *)
  Lemma open_ball_center (c : fvec (R := R) n) (r : R) (pr : 0 < r) : vec_open_ball c r c.
  Proof.
    change (dot (c - c) (c - c) < r * r). rewrite sub_self_vec, (dot_zero_l 0).
    exact (Rmult_lt_0_compat _ _ pr pr).
  Qed.

  (** A curve with coordinate derivatives at [t] stays near [y t]. *)
  Lemma curve_near (y : R -> fvec (R := R) n) (t : R) (v : fvec (R := R) n)
      (hy : forall j, derivable_pt_lim (fun s => y s j) t (v j)) (r : R) (pr : 0 < r)
    : near t (fun s => dot (y s - y t) (y s - y t) < r).
  Proof.
    assert (hc : continuity_pt (fun s => dot (y s - y t) (y s - y t)) t).
    { refine (derivable_continuous_pt _ t _
                (derivable_pt_lim_sum_fin n (fun j s => (y s j - y t j) * (y s j - y t j))
                   (fun j => (v j + 0) * (y t j - y t j) + (y t j - y t j) * (v j + 0)) t (fun j => _))).
      pose proof (derivable_pt_lim_plus _ _ t _ _ (hy j) (derivable_pt_lim_const (- y t j) t)) as d.
      exact (derivable_pt_lim_mult _ _ t _ _ d d). }
    refine (near_mono _ _ _ (fun s h => _) (hc r pr)).
    assert (e0 : dot (y t - y t) (y t - y t) = 0)
      by (rewrite sub_self_vec; exact (dot_zero_l 0)).
    unfold Rdist in h. rewrite e0 in h.
    refine (Rle_lt_trans _ _ _ (Rle_abs _) _).
    assert (e : dot (y s - y t) (y s - y t) - 0 = dot (y s - y t) (y s - y t)) by cring_paths.
    rewrite <- e. exact h.
  Qed.

  (** [(g ∘ y)'(t) = Σⱼ ∂ⱼ g(y t) vⱼ] for [g] smooth on an open set containing [y t]. *)
  Theorem curve_chain (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (g : fvec (R := R) n -> R)
      (hg : IsSmoothOn W g) (y : R -> fvec (R := R) n) (t : R) (v : fvec (R := R) n)
    (hy : forall j, derivable_pt_lim (fun s => y s j) t (v j)) (w : W (y t))
    (l : fvec (R := R) n) (hl : forall j, rpartial g (y t) j (l j))
    : derivable_pt_lim (fun s => g (y s)) t (sum_fin n (fun j => l j * v j)).
  Proof.
    set (c := y t) in *.
    refine (Trunc_rec _ (oW c w)). intros [r0 [pr0 hr0]].
    destruct (small_radius r0 pr0) as [r [pr rr]].
    assert (sB : forall z, vec_open_ball c r z -> W z).
    { intros z hz. assert (e : c + (z - c) = z).
      { apply path_forall; intro k. change (c k + (z k + - c k) = z k). cring_paths. }
      rewrite <- e. apply hr0. exact (Rlt_trans _ _ _ hz rr). }
    pose proof (isopenvec_open_ball c r) as oB.
    refine (Trunc_rec _ (hadamard _ oB c (isstarshaped_open_ball c r pr) g
                           (issmoothon_subset _ _ sB g hg))).
    intros [G [sG [dec cG]]].
    assert (eG : forall j, G j c = l j)
      by (intro j; exact (uniqueness_limite _ _ _ _ (cG j) (hl j))).
    assert (cGy : forall j, continuity_pt (fun s => G j (y s)) t).
    { intro j. refine (continuity_pt_compose_vec (G j) y t
                         (fun k => derivable_continuous_pt _ _ _ (hy k)) _).
      exact (isckon_continuous _ oB 0 (G j) (issmoothon_isckon _ _ (sG j) 1%nat) c
               (open_ball_center c r pr)). }
    assert (d : derivable_pt_lim (fun s => g c + sum_fin n (fun j => (y s j - c j) * G j (y s))) t
                  (0 + sum_fin n (fun j => v j * G j (y t)))).
    { refine (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (g c) t)
                (derivable_pt_lim_sum_fin n _ _ t (fun j => _))).
      refine (derivable_pt_lim_mult_vanish (fun s => y s j - c j) (fun s => G j (y s)) t (v j)
                (Rplus_opp_r _) _ (cGy j)).
      refine (transport (derivable_pt_lim _ t) _
                (derivable_pt_lim_plus _ _ t _ _ (hy j) (derivable_pt_lim_const (- c j) t))).
      cring_paths. }
    pose proof (curve_near y t v hy (r * r) (Rmult_lt_0_compat _ _ pr pr)) as hn.
    refine (transport (derivable_pt_lim _ t) _
              (derivable_pt_lim_near _ _ t _ _ (near_mono _ _ _ (fun s hs => (dec (y s) hs)^) hn) d)).
    - change (0 + sum_fin n (fun j => v j * G j c) = sum_fin n (fun j => l j * v j)).
      rewrite (sum_fin_ext n _ (fun j => l j * v j)); [cring_paths|].
      intro j. rewrite (eG j). cring_paths.
    - exact (dec c (open_ball_center c r pr))^.
  Qed.

End CurveChain.

(** * 3. Examples *)

(** Along a constant curve the derivative is [0]. *)
Example curve_chain_const `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (g : fvec (R := R) n -> R)
  (hg : IsSmoothOn W g) (c : fvec (R := R) n) (w : W c) (l : fvec (R := R) n)
  (hl : forall j, rpartial g c j (l j)) (t : R)
  : derivable_pt_lim (fun s => g ((fun _ => c) s)) t (sum_fin n (fun j => l j * 0)).
Proof.
  exact (curve_chain W oW g hg (fun _ => c) t 0 (fun j => derivable_pt_lim_const (c j) t) w l hl).
Qed.
