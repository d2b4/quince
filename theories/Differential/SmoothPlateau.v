(** A smooth plateau on [Rⁿ]. For squared radii [a < b] and the step [h] of
    Analysis/SmoothStep, with [u = |x - c|²],
    [ball_plateau c a b x = h(b - u) / (h(b - u) + h(u - a))] is smooth
    ([ball_plateau_smooth]), since the denominator is positive
    ([plateau_den_pos]); it is [1] where [u ≤ a] ([ball_plateau_one]) and [0]
    where [b ≤ u] ([ball_plateau_zero]), between them in value ([ball_plateau_nonneg],
    [ball_plateau_le_one]), and it is locally constant on the open
    sets [u < a] ([near_open]) and [b < u] ([far_open]).

    Original. Differential/SmoothBump's bump is positive on a ball; this one is
    constant there, which is what cutting a form off without changing it asks.

    Contents:
    1. The plateau and its values
    2. Smoothness
    3. The sets where it is locally constant

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets FrechetDerivative SmoothStep.
From Quince.Topology Require Import RealContinuous EuclideanCompact.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn SmoothOne SmoothLocal
  SmoothBump SmoothInv.

Local Open Scope hierarchy_scope.

(** * 1. The plateau and its values *)

(** [1] where [|x - c|² ≤ a], [0] where [b ≤ |x - c|²]. *)
Definition ball_plateau `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (a b : R) (x : fvec (R := R) n) : R
  := smooth_step (b - dot (x - c) (x - c))
     * / (smooth_step (b - dot (x - c) (x - c)) + smooth_step (dot (x - c) (x - c) - a)).

Example ball_plateau_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c x : fvec (R := R) n) (a b : R)
  : ball_plateau c a b x
    = smooth_step (b - dot (x - c) (x - c))
      * / (smooth_step (b - dot (x - c) (x - c)) + smooth_step (dot (x - c) (x - c) - a))
  := idpath.

Lemma plateau_den_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (a b : R) (hab : a < b) (x : fvec (R := R) n)
  : 0 < smooth_step (b - dot (x - c) (x - c)) + smooth_step (dot (x - c) (x - c) - a).
Proof.
  pose proof (smooth_step_nonneg (b - dot (x - c) (x - c))) as h1.
  pose proof (smooth_step_nonneg (dot (x - c) (x - c) - a)) as h2.
  destruct (Rle_lt_dec b (dot (x - c) (x - c))) as [h | h].
  - assert (p : 0 < dot (x - c) (x - c) - a) by linarith.
    pose proof (smooth_step_pos _ p). linarith.
  - assert (p : 0 < b - dot (x - c) (x - c)) by linarith.
    pose proof (smooth_step_pos _ p). linarith.
Qed.

Lemma ball_plateau_one `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (a b : R) (hab : a < b)
  (x : fvec (R := R) n) (hx : dot (x - c) (x - c) ≤ a) : ball_plateau c a b x = 1.
Proof.
  pose proof (plateau_den_pos c a b hab x) as d.
  assert (e : dot (x - c) (x - c) - a ≤ 0) by linarith.
  unfold ball_plateau in *. rewrite (smooth_step_nonpos _ e) in *.
  rewrite Rplus_0_r in *. apply Rinv_l. intro z. rewrite z in d. destruct (Rlt_irrefl _ d).
Qed.

Lemma ball_plateau_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (a b : R)
  (x : fvec (R := R) n) (hx : b ≤ dot (x - c) (x - c)) : ball_plateau c a b x = 0.
Proof.
  assert (e : b - dot (x - c) (x - c) ≤ 0) by linarith.
  unfold ball_plateau. rewrite (smooth_step_nonpos _ e). cring_paths.
Qed.

Lemma ball_plateau_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (a b : R) (hab : a < b)
  (x : fvec (R := R) n) : 0 ≤ ball_plateau c a b x.
Proof.
  pose proof (plateau_den_pos c a b hab x) as d.
  exact (Rmult_le_pos _ _ (smooth_step_nonneg _) (Rlt_le_incl _ _ (Rinv_pos _ d))).
Qed.

Lemma ball_plateau_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c : fvec (R := R) n) (a b : R) (hab : a < b)
  (x : fvec (R := R) n) : ball_plateau c a b x ≤ 1.
Proof.
  pose proof (plateau_den_pos c a b hab x) as d.
  pose proof (smooth_step_nonneg (dot (x - c) (x - c) - a)) as h2.
  unfold ball_plateau.
  set (h := smooth_step (b - dot (x - c) (x - c))) in *.
  set (g := smooth_step (dot (x - c) (x - c) - a)) in *.
  assert (l : h ≤ h + g) by linarith.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ d)) l) as q.
  assert (e : (h + g) * / (h + g) = 1).
  { apply Rinv_l. intro z. rewrite z in d. destruct (Rlt_irrefl _ d). }
  rewrite e in q. exact q.
Qed.

(** * 2. Smoothness *)

Section Smooth.

  Context `{Funext}.

  Local Notation full := (fun _ : fvec (R := R) _ => Build_HProp Unit).

  Lemma issmoothon_step_of `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothOn full f)
    : IsSmoothOn full (fun x => smooth_step (f x)).
  Proof.
    refine (issmoothon_compose _ isopenvec_full _ isopenvec_full
              (fun x _ => f x) (fun y => smooth_step (y fin_last))
              (fun _ _ => tt) _ (smooth_step_smooth _)).
    intro i. exact hf.
  Qed.

  Theorem ball_plateau_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : fvec (R := R) n) (a b : R) (hab : a < b)
    : IsSmoothOn full (ball_plateau c a b).
  Proof.
    pose proof (issmoothon_dot_sub c) as hd.
    assert (h1 : IsSmoothOn full (fun x : fvec (R := R) n => smooth_step (b - dot (x - c) (x - c)))).
    { apply issmoothon_step_of. apply (issmoothon_plus _ isopenvec_full);
        [exact (issmoothon_const _ isopenvec_full _)|].
      refine (issmoothon_ext _ _ _ (fun y _ => _)
                (issmoothon_mult _ isopenvec_full _ _
                   (issmoothon_const _ isopenvec_full (- 1)) hd)).
      cbn beta. cring_paths. }
    assert (h2 : IsSmoothOn full (fun x : fvec (R := R) n => smooth_step (dot (x - c) (x - c) - a))).
    { apply issmoothon_step_of. apply (issmoothon_plus _ isopenvec_full);
        [exact hd | exact (issmoothon_const _ isopenvec_full _)]. }
    apply (issmoothon_mult _ isopenvec_full _ _ h1).
    refine (issmoothon_compose _ isopenvec_full _ isopenvec_pos_line
              (fun x _ => smooth_step (b - dot (x - c) (x - c)) + smooth_step (dot (x - c) (x - c) - a))
              (fun y => / y fin_last) (fun x _ => plateau_den_pos c a b hab x) _ rinv_smooth).
    intro i. exact (issmoothon_plus _ isopenvec_full _ _ h1 h2).
  Qed.

  (** * 3. The sets where it is locally constant *)

  Lemma dot_sub_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c x : fvec (R := R) n)
    : continuous_at_vec (fun z (_ : Fin 1) => dot (z - c) (z - c)) x.
  Proof.
    exact (isckon_continuous full isopenvec_full 0 _
             (issmoothon_isckon _ _ (issmoothon_dot_sub c) 1) x tt).
  Qed.

  (** Where the plateau is locally [0]. *)
  Definition far_set {n : nat} (c : fvec (R := R) n) (b : R) : fvec (R := R) n -> HProp
    := fun x => Build_HProp (b < dot (x - c) (x - c)).

  Example far_set_at {n : nat} (c x : fvec (R := R) n) (b : R)
    : far_set c b x = Build_HProp (b < dot (x - c) (x - c))
    := idpath.

  Lemma far_open `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : fvec (R := R) n) (b : R) : IsOpenVec (far_set c b).
  Proof.
    intros y hy.
    pose proof (isopenvec_preimage full (fun t : fvec (R := R) 1 => Build_HProp (b < t fin_last))
                  (fun z _ => dot (z - c) (z - c)) isopenvec_full
                  (isopenvec_cylinder fin_last _ (open_R_gt b))
                  (fun x _ => dot_sub_continuous c x) y (tt, hy)) as h.
    strip_truncations. destruct h as [s [ps hs]].
    exact (tr (s; (ps, fun k' hk' => snd (hs k' hk')))).
  Qed.

  (** Where the plateau is locally [1]. *)
  Definition near_set {n : nat} (c : fvec (R := R) n) (a : R) : fvec (R := R) n -> HProp
    := fun x => Build_HProp (dot (x - c) (x - c) < a).

  Example near_set_at {n : nat} (c x : fvec (R := R) n) (a : R)
    : near_set c a x = Build_HProp (dot (x - c) (x - c) < a)
    := idpath.

  Lemma near_open `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : fvec (R := R) n) (a : R) : IsOpenVec (near_set c a).
  Proof.
    intros y hy.
    pose proof (isopenvec_preimage full (fun t : fvec (R := R) 1 => Build_HProp (t fin_last < a))
                  (fun z _ => dot (z - c) (z - c)) isopenvec_full
                  (isopenvec_cylinder fin_last _ (open_R_lt a))
                  (fun x _ => dot_sub_continuous c x) y (tt, hy)) as h.
    strip_truncations. destruct h as [s [ps hs]].
    exact (tr (s; (ps, fun k' hk' => snd (hs k' hk')))).
  Qed.

End Smooth.
