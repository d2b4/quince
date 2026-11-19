(** Improper integrals over the line by substitution and by primitives.
    A function vanishes at infinity when [|P x|] falls below any
    positive bound once [|x|] is large; this is kept by pointwise
    equality, by scalars and by an affine change of variables
    [x ↦ (x - m) / s] with [s > 0]. Under [ExcludedMiddle]: if a
    continuous [f] has improper integral [l], so has
    [f ((x - m) / s) / s], by the substitution rule on each [[A, B]];
    and the continuous derivative of a function vanishing at infinity
    has improper integral [0], by the fundamental theorem.

    Original.

    Contents:
    1. Vanishing at infinity
    2. The affine change of variables
    3. Derivatives of vanishing functions

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import Sequences LimitAlgebra UniformContinuity Continuity Derivatives
  Integral IntegralContinuous FTC IntegrationRules ImproperLine.
Local Open Scope hierarchy_scope.

(** * 1. Vanishing at infinity *)

Definition vanishes `{lem : ExcludedMiddle} `{ua : Univalence} (P : R -> R) : Type
  := forall eps, 0 < eps -> merely {K : R & forall x, K ≤ Rabs x -> Rabs (P x) < eps}.

Example vanishes_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (P : R -> R)
  : vanishes P = forall eps, 0 < eps -> merely {K : R & forall x, K ≤ Rabs x -> Rabs (P x) < eps}
  := idpath.

Lemma vanishes_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (P Q : R -> R) (e : forall x, P x = Q x) : vanishes P -> vanishes Q.
Proof.
  intros h eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [K hK].
  exists K. intros x hx. rewrite <- (e x). exact (hK x hx).
Qed.

Lemma vanishes_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) (P : R -> R) : vanishes P -> vanishes (fun x => c * P x).
Proof.
  intros h eps he. pose proof (Rabs_plus_1_pos c) as hc.
  refine (Trunc_functor (-1) _ (h _ (Rdiv_pos _ _ he hc))). intros [K hK].
  exists K. intros x hx. rewrite Rabs_mult.
  exact (Rmult_bound_lt _ _ _ _ hc (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)) (Rabs_pos _)
           (hK x hx)).
Qed.

Lemma Rabs_affine_ge `{lem : ExcludedMiddle} `{ua : Univalence}
  (m s K x : R) (hs : 0 < s) (hx : s * K + Rabs m ≤ Rabs x)
  : K ≤ Rabs ((x - m) / s).
Proof.
  pose proof (Rinv_pos _ hs) as is.
  rewrite Rabs_mult, (Rabs_pos_eq (/ s) (Rlt_le_incl _ _ is)).
  pose proof (Rle_trans _ _ _ (Rplus_le_compat_r _ _ (- Rabs m) hx) (Rabs_triang_inv x m)) as h.
  assert (e : s * K + Rabs m + - Rabs m = s * K) by cring_paths.
  rewrite e in h.
  refine (Rle_rewrite_l (x := s * K * / s) _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ is) h)).
  cfield_paths. exact (Rlt_neq _ hs).
Qed.

Lemma vanishes_affine `{lem : ExcludedMiddle} `{ua : Univalence} (P : R -> R) (m s : R) (hs : 0 < s)
  : vanishes P -> vanishes (fun x => P ((x - m) / s)).
Proof.
  intros h eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [K hK].
  exists (s * K + Rabs m). intros x hx. exact (hK _ (Rabs_affine_ge m s K x hs hx)).
Qed.

Section Substitution.

  (** * 2. The affine change of variables *)

  Lemma derivable_affine `{lem : ExcludedMiddle} `{ua : Univalence} (m s x : R) (hs : 0 < s)
    : derivable_pt_lim (fun t => (t - m) / s) x (/ s).
  Proof.
    refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_mult _ _ x _ _
              (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_const m x))
              (derivable_pt_lim_const (/ s) x))).
    cring_paths.
  Qed.

  Lemma affine_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (m s x y : R) (hs : 0 < s) : x ≤ y * s + m -> (x - m) / s ≤ y.
  Proof.
    intro h. pose proof (Rlt_le_incl _ _ (Rinv_pos _ hs)) as is.
    refine (Rle_rewrite_r (y := (y * s + m - m) / s) _
              (Rmult_le_compat_r _ _ _ is (Rplus_le_compat_r _ _ _ h))).
    cfield_paths. exact (Rlt_neq _ hs).
  Qed.

  Lemma affine_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (m s x y : R) (hs : 0 < s) : y * s + m ≤ x -> y ≤ (x - m) / s.
  Proof.
    intro h. pose proof (Rlt_le_incl _ _ (Rinv_pos _ hs)) as is.
    refine (Rle_rewrite_l (x := (y * s + m - m) / s) _
              (Rmult_le_compat_r _ _ _ is (Rplus_le_compat_r _ _ _ h))).
    cfield_paths. exact (Rlt_neq _ hs).
  Qed.

  Theorem improper_affine `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hc : forall x, continuity_pt f x) (m s l : R) (hs : 0 < s)
    : is_improper f l -> is_improper (fun t => f ((t - m) / s) * / s) l.
  Proof.
    intros [pf hl].
    set (phi := fun t => (t - m) / s).
    assert (cg : forall t, continuity_pt (fun t => f (phi t) * / s) t).
    { intro t. refine (continuity_pt_mult _ _ t _ (continuity_pt_const _ t)).
      exact (continuity_pt_comp phi f t (derivable_continuous_pt _ t _ (derivable_affine m s t hs))
               (hc (phi t))). }
    refine (fun A B AB => continuity_implies_RiemannInt _ A B AB (fun t _ _ => cg t), fun eps he => _).
    refine (Trunc_functor (-1) _ (hl eps he)). intros [K hK].
    exists (Rmax (s * K + m) (s * K - m)). intros A B pr hA hB.
    pose proof (integrable_le _ A B pr) as AB.
    assert (le : phi A ≤ phi B).
    { refine (affine_le m s A (phi B) hs (Rle_rewrite_r _ AB)).
      unfold phi. cfield_paths. exact (Rlt_neq _ hs). }
    rewrite (RiemannInt_substitution_le f hc phi (fun _ => / s) A B
               (fun t _ _ => derivable_affine m s t hs) pr le (pf _ _ le)).
    refine (hK _ _ _ (affine_le m s A (- K) hs _) (affine_ge m s B K hs _)).
    - refine (Rle_trans _ _ _ hA (Rle_rewrite_r (y := - (s * K - m)) _
                (Ropp_le_contravar _ _ (Rmax_r _ _)))).
      cring_paths.
    - refine (Rle_trans _ _ _ (Rle_rewrite_l (x := s * K + m) _ (Rmax_l _ _)) hB). cring_paths.
  Qed.

  (** * 3. Derivatives of vanishing functions *)

  Theorem improper_derivative_vanishing `{lem : ExcludedMiddle} `{ua : Univalence}
    (g P : R -> R) (hc : forall x, continuity_pt g x)
    (hP : forall x, derivable_pt_lim P x (g x)) (hv : vanishes P)
    : is_improper g 0.
  Proof.
    refine (fun A B AB => continuity_implies_RiemannInt _ A B AB (fun t _ _ => hc t), fun eps he => _).
    refine (Trunc_functor (-1) _ (hv _ (Rhalf_pos eps he))). intros [K hK].
    exists K. intros A B pr hA hB.
    rewrite (FTC_Riemann P g A B pr (fun x _ _ => hP x)), Rdist_0_r.
    refine (Rle_lt_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_Ropp.
    refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
    - exact (hK B (Rle_trans _ _ _ hB (Rle_abs B))).
    - exact (hK A (Rle_trans _ _ _ (Rle_rewrite_l (Ropp_involutive K) (Ropp_le_contravar _ _ hA))
                     (Rle_rewrite_r (Rabs_Ropp A) (Rle_abs (- A))))).
  Qed.

End Substitution.
