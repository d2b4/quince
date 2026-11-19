(** Improper integrals of functions defined piece by piece. A function
    vanishing on an open interval is integrable over its closure with
    integral [0] (IntegralPiecewise), so a function vanishing below [a]
    has improper integral [0] over [(-∞, a]], and one vanishing above
    [c] has over [[a, ∞)] its integral over [[a, c]]. An improper
    integral over [(-∞, x]] extends to [(-∞, y]] by the integral over
    [[x, y]]; one over [[a, ∞)] passes to any function agreeing with
    the integrand on [(a, ∞)]. Under [ExcludedMiddle], if [P] is a
    primitive of [g] on [[a, ∞)] and [P b] tends to [L], the improper
    integral of [g] over [[a, ∞)] is [L - P a]. A function vanishing
    outside [[a, b]] has over the line its integral over [[a, b]].

    Original.

    Contents:
    1. Vanishing pieces
    2. The left half-line
    3. The right half-line
    4. Functions vanishing outside an interval

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax.
From Quince.Analysis Require Import Sequences UniformContinuity Continuity Derivatives Integral IntegralAdditive IntegralLinear
  IntegralPiecewise IntegralContinuous FTC Improper ImproperLine.
Local Open Scope hierarchy_scope.

(** * 1. Vanishing pieces *)

Lemma zero_integrable `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (u v : R) (uv : u ≤ v)
  (h : forall x, u < x -> x < v -> f x = 0) : Riemann_integrable f u v.
Proof. exact (squeeze_integrable f u v 0 (squeezed_zero_open_le f u v uv h)). Qed.

Lemma RiemannInt_zero_open `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (u v : R) (uv : u ≤ v)
  (h : forall x, u < x -> x < v -> f x = 0) (pr : Riemann_integrable f u v)
  : RiemannInt f u v pr = 0.
Proof. exact (RiemannInt_squeeze f u v 0 pr (squeezed_zero_open_le f u v uv h)). Qed.

(** * 2. The left half-line *)

Lemma improper_to_unique `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (b l m : R)
  : is_improper_to f b l -> is_improper_to f b m -> l = m.
Proof.
  intros [pf hl] [_ hm]. apply cond_eq. intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [K1 h1].
  refine (Trunc_rec _ (hm _ (Rhalf_pos eps he))). intros [K2 h2].
  set (K := Rmin b (Rmin K1 K2)).
  pose proof (Rmin_l b (Rmin K1 K2) : K ≤ b) as Kb.
  pose proof (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l K1 K2) : K ≤ K1) as k1.
  pose proof (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r K1 K2) : K ≤ K2) as k2.
  pose proof (pf K Kb) as pr.
  refine (Rdist_halves l (RiemannInt f K b pr) m eps _ _).
  - exact (Rlt_rewrite_l (Rdist_sym _ _) (h1 _ pr k1)).
  - exact (h2 _ pr k2).
Qed.

Lemma improper_to_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a : R) (h : forall x, x < a -> f x = 0)
  : is_improper_to f a 0.
Proof.
  refine (fun A Aa => zero_integrable f A a Aa (fun x _ h2 => h x h2), fun eps he => _).
  apply tr. exists a. intros A pr Aa.
  rewrite (RiemannInt_zero_open f A a (integrable_le f A a pr) (fun x _ h2 => h x h2) pr).
  exact (Rlt_rewrite_l (Rdist_eq 0)^ he).
Qed.

Theorem improper_to_shift `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x y l : R) (h : is_improper_to f x l)
  (pr : Riemann_integrable f x y)
  : is_improper_to f y (l + RiemannInt f x y pr).
Proof.
  pose proof (integrable_le f x y pr) as xy. destruct h as [pl hl].
  refine (fun A Ay => _, fun eps he => _).
  - destruct (Rle_lt_dec A x) as [Ax | xA].
    + exact (Riemann_integrable_concat f A x y (pl A Ax) pr).
    + exact (Riemann_integrable_sub_r f x y A (Rlt_le_incl _ _ xA) Ay pr).
  - refine (Trunc_functor (-1) _ (hl eps he)). intros [K hK].
    exists (Rmin K x). intros A pr' hA.
    pose proof (Rle_trans _ _ _ hA (Rmin_r K x)) as Ax.
    rewrite <- (RiemannInt_Chasles f A x y (pl A Ax) pr pr'), Rdist_plus_same.
    exact (hK A _ (Rle_trans _ _ _ hA (Rmin_l K x))).
Qed.

(** * 3. The right half-line *)

Theorem improper_from_agree `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a l : R) (h : forall x, a < x -> f x = g x)
  : is_improper_from g a l -> is_improper_from f a l.
Proof.
  intros [pg hg].
  refine (fun b ab => Riemann_integrable_agree_open f g a b ab (fun x h1 _ => h x h1) (pg b ab),
          fun eps he => _).
  refine (Trunc_functor (-1) _ (hg eps he)). intros [B hB].
  exists B. intros b pr hb. pose proof (integrable_le f a b pr) as ab.
  rewrite (RiemannInt_agree_open f g a b ab (fun x h1 _ => h x h1) pr (pg b ab)).
  exact (hB b _ hb).
Qed.

Theorem improper_from_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a c : R) (h : forall x, c < x -> f x = 0)
  (pr : Riemann_integrable f a c)
  : is_improper_from f a (RiemannInt f a c pr).
Proof.
  refine (fun b ab => _, fun eps he => _).
  - destruct (Rle_lt_dec b c) as [bc | cb].
    + exact (Riemann_integrable_sub_l f a c b ab bc pr).
    + exact (Riemann_integrable_concat f a c b pr
               (zero_integrable f c b (Rlt_le_incl _ _ cb) (fun x h1 _ => h x h1))).
  - apply tr. exists c. intros b pr' cb.
    pose proof (zero_integrable f c b cb (fun x h1 _ => h x h1)) as p2.
    rewrite <- (RiemannInt_Chasles f a c b pr p2 pr').
    rewrite (RiemannInt_zero_open f c b cb (fun x h1 _ => h x h1) p2).
    exact (Rlt_rewrite_l ((Rdist_eq _)^ @ ap (fun z => Rdist z _) (Rplus_0_r _)^) he).
Qed.

Section Primitive.

  Theorem improper_from_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    (g P : R -> R) (a L : R)
    (pg : forall b, a ≤ b -> Riemann_integrable g a b)
    (hP : forall x, a ≤ x -> derivable_pt_lim P x (g x))
    (lim : forall eps, 0 < eps -> merely {B : R & forall b, B ≤ b -> Rdist (P b) L < eps})
    : is_improper_from g a (L - P a).
  Proof.
    refine (pg, fun eps he => _).
    refine (Trunc_functor (-1) _ (lim eps he)). intros [B hB].
    exists B. intros b pr hb.
    rewrite (FTC_Riemann P g a b pr (fun x h1 _ => hP x h1)).
    exact (Rlt_rewrite_l (Rdist_plus_same _ _ _)^ (hB b hb)).
  Qed.

End Primitive.

(** * 4. Functions vanishing outside an interval *)

Corollary improper_compact `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (hlo : forall x, x < a -> f x = 0)
  (hhi : forall x, b < x -> f x = 0) (pr : Riemann_integrable f a b)
  : is_improper f (RiemannInt f a b pr).
Proof.
  exact (transport (is_improper f) (Rplus_0_l _)
           (improper_of_halves f a 0 _ (improper_to_zero f a hlo) (improper_from_vanish f a b hhi pr))).
Qed.

Section CompactPrimitive.

  Corollary improper_compact_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    (f h P : R -> R) (a b : R) (ab : a ≤ b)
    (hlo : forall x, x < a -> f x = 0) (hhi : forall x, b < x -> f x = 0)
    (e : forall x, a < x -> x < b -> f x = h x) (hc : forall x, continuity_pt h x)
    (hP : forall x, derivable_pt_lim P x (h x))
    : is_improper f (P b - P a).
  Proof.
    pose proof (continuity_implies_RiemannInt h a b ab (fun x _ _ => hc x)) as ph.
    pose proof (Riemann_integrable_agree_open f h a b ab e ph) as pf.
    rewrite <- (FTC_Riemann P h a b ph (fun x _ _ => hP x)), <- (RiemannInt_agree_open f h a b ab e pf ph).
    exact (improper_compact f a b hlo hhi pf).
  Qed.

End CompactPrimitive.

Example zero_integrable_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v : R) (uv : u ≤ v) : Riemann_integrable (fun _ => 0) u v
  := zero_integrable (fun _ => 0) u v uv (fun _ _ _ => idpath).
