(** Improper integrals beside proper ones. Integrals of functions that
    agree on [[a, b]] are equal ([RiemannInt_ext_on]), so improper
    integrals of functions that agree on [[a, ∞)] or on [(a, b]] are
    too. Moving the lower end of an improper integral over [[a, ∞)] to
    [a' ≥ a] subtracts [∫_a^a' f] ([improper_from_shift]), by Chasles'
    relation. A function integrable and bounded by [M] on [[a, b]] has
    its integral as its improper integral over [(a, b]]
    ([improper_left_of_integrable]): the integral over [[a, c]] is at
    most [M (c - a)].

    Original; textbook statements, mirroring Analysis/Improper and
    ImproperLeft.

    Contents:
    1. Agreement on an interval
    2. Moving the lower end
    3. Proper integrals as improper ones

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax.
From Quince.Analysis Require Import Integral IntegralLinear IntegralAdditive Improper ImproperLeft.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Agreement on an interval *)

Lemma RiemannInt_ext_on `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pg : Riemann_integrable g a b) (e : forall y, a ≤ y -> y ≤ b -> f y = g y)
  : RiemannInt f a b pf = RiemannInt g a b pg.
Proof.
  apply Rle_antisym.
  - exact (RiemannInt_le f g a b pf pg (fun y h1 h2 => Rle_rewrite_r (e y h1 h2) (Rle_refl _))).
  - exact (RiemannInt_le g f a b pg pf (fun y h1 h2 => Rle_rewrite_r (e y h1 h2)^ (Rle_refl _))).
Qed.

Example RiemannInt_ext_on_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c a b : R) (p q : Riemann_integrable (fun _ => c) a b)
  : RiemannInt (fun _ => c) a b p = RiemannInt (fun _ => c) a b q
  := RiemannInt_ext_on _ _ a b p q (fun _ _ _ => idpath).

Lemma improper_from_ext_on `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a l : R)
  (pg : forall b, a ≤ b -> Riemann_integrable g a b) (e : forall y, a ≤ y -> f y = g y)
  (h : is_improper_from f a l)
  : is_improper_from g a l.
Proof.
  refine (pg, fun eps he => Trunc_functor (-1) _ (snd h eps he)). intros [B hB].
  exists B. intros b pr hb. pose proof (integrable_le g a b pr) as ab.
  rewrite <- (RiemannInt_ext_on f g a b (fst h b ab) pr (fun y h1 _ => e y h1)).
  exact (hB b _ hb).
Qed.

Lemma improper_left_ext_on `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a b l : R)
  (pg : forall c, a < c -> c ≤ b -> Riemann_integrable g c b)
  (e : forall y, a < y -> y ≤ b -> f y = g y) (h : is_improper_left f a b l)
  : is_improper_left g a b l.
Proof.
  refine (pg, fun eps he => Trunc_functor (-1) _ (snd h eps he)). intros [d [hd hc]].
  refine (d; (hd, fun c pr ac cd => _)). pose proof (integrable_le g c b pr) as cb.
  rewrite <- (RiemannInt_ext_on f g c b (fst h c ac cb) pr
                (fun y h1 h2 => e y (Rlt_le_trans _ _ _ ac h1) h2)).
  exact (hc c _ ac cd).
Qed.

(** * 2. Moving the lower end *)

Lemma improper_from_shift `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a a' l : R) (aa : a ≤ a')
  (pa : Riemann_integrable f a a') (h : is_improper_from f a l)
  : is_improper_from f a' (l - RiemannInt f a a' pa).
Proof.
  refine (fun b ab => Riemann_integrable_sub_r f a b a' aa ab (fst h b (Rle_trans _ _ _ aa ab)),
          fun eps he => _).
  refine (Trunc_functor (-1) _ (snd h eps he)). intros [B hB].
  exists (Rmax a' B). intros b pr hb.
  pose proof (fst h b (Rle_trans _ _ _ aa (integrable_le f a' b pr))) as pab.
  destruct (Rdist_lt_bounds _ _ _ (hB b pab (Rle_trans _ _ _ (Rmax_r _ _) hb))) as [l1 l2].
  rewrite <- (RiemannInt_Chasles f a a' b pa pr pab) in l1, l2.
  apply Rdist_lt_of_bounds; linarith.
Qed.

(** * 3. Proper integrals as improper ones *)

Lemma improper_left_of_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b M : R) (pr : Riemann_integrable f a b)
  (hM0 : 0 ≤ M) (hM : forall y, a ≤ y -> y ≤ b -> prod (- M ≤ f y) (f y ≤ M))
  : is_improper_left f a b (RiemannInt f a b pr).
Proof.
  refine (fun c ac cb => Riemann_integrable_sub_r f a b c (Rlt_le_incl _ _ ac) cb pr,
          fun eps he => tr (eps / (M + 1); (Rdiv_pos _ _ he _, fun c pc ac cd => _))).
  { linarith. }
  pose proof (integrable_le f c b pc) as cb.
  pose proof (Riemann_integrable_sub_l f a b c (Rlt_le_incl _ _ ac) cb pr) as p1.
  rewrite <- (RiemannInt_Chasles f a c b p1 pc pr).
  destruct (RiemannInt_bounds f a c (- M) M p1 (fun y h1 h2 => fst (hM y h1 (Rle_trans _ _ _ h2 cb)))
              (fun y h1 h2 => snd (hM y h1 (Rle_trans _ _ _ h2 cb)))) as [lo hi].
  assert (p : 0 < M + 1) by linarith.
  assert (ca : c - a < eps / (M + 1)) by linarith.
  pose proof (Rmult_lt_compat_l (M + 1) (c - a) _ p ca) as k.
  assert (e : (M + 1) * (eps / (M + 1)) = eps) by (cfield_paths; exact (Rlt_neq _ p)).
  assert (e2 : (M + 1) * (c - a) = M * (c - a) + (c - a)) by cring_paths.
  rewrite e, e2 in k. clear e e2.
  assert (e : - M * (c - a) = - (M * (c - a))) by cring_paths.
  rewrite e in lo. clear e. generalize dependent (M * (c - a)). intros y lo hi k.
  apply Rdist_lt_of_bounds; linarith.
Qed.
