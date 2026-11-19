(** The Darboux integral on [a, b]. A function is integrable when, for
    every positive [eps], some lower and some upper Darboux sum are
    within [eps] of each other ([Riemann_integrable], the Darboux
    criterion). Its integral [RiemannInt] is then the least upper
    bound of the lower sums, given by the completeness axiom; it lies
    between every lower and every upper sum ([is_integral]), is the
    only number that does, so does not depend on the proof of
    integrability, and is also the greatest lower bound of the upper
    sums. Constants integrate to [c (b - a)].

    Original. The names follow Rocq Stdlib's RiemannInt.v
    ([Riemann_integrable], [RiemannInt]; [RiemannInt_P_indep] states
    Stdlib's [RiemannInt_P5]), but
    Stdlib integrates by step functions and allows [b < a]; here the
    sums are those of Analysis/DarbouxSums and [a ≤ b]; nothing is
    copied.

    Contents:
    1. Integrability and the lower sums
    2. The integral
    3. Uniqueness and the greatest lower bound
    4. Constants

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Completeness.
From Quince.Analysis Require Import Sequences DarbouxSums.
Local Open Scope hierarchy_scope.

(** * 1. Integrability and the lower sums *)

Definition Riemann_integrable (f : R -> R) (a b : R) : Type
  := forall eps, 0 < eps
     -> merely {s : R & {S : R & prod (prod (lower_sum f a b s) (upper_sum f a b S)) (S - s < eps)}}.

Definition lower_set (f : R -> R) (a b : R) (s : R) : HProp
  := Build_HProp (merely (lower_sum f a b s)).

Definition is_integral (f : R -> R) (a b I : R) : Type
  := prod (forall s, lower_sum f a b s -> s ≤ I) (forall S, upper_sum f a b S -> I ≤ S).

Lemma upper_bounds_lower_set `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b S : R)
  : upper_sum f a b S -> is_upper_bound (lower_set f a b) S.
Proof.
  intros hS s hs. refine (Trunc_rec _ hs). intro h. exact (lower_le_upper f a b s S h hS).
Qed.

Lemma integrable_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) : Riemann_integrable f a b -> bound (lower_set f a b).
Proof.
  intro pr. refine (Trunc_functor (-1) _ (pr 1 Rlt_0_1)). intros [s [S [[hs hS] _]]].
  exact (S; upper_bounds_lower_set f a b S hS).
Qed.

Lemma integrable_inhab `{ua : Univalence} (f : R -> R) (a b : R)
  : Riemann_integrable f a b -> merely {s : R & lower_set f a b s}.
Proof.
  intro pr. refine (Trunc_functor (-1) _ (pr 1 Rlt_0_1)). intros [s [S [[hs hS] _]]].
  exact (s; tr hs).
Qed.

Lemma integrable_le `{ua : Univalence} (f : R -> R) (a b : R) : Riemann_integrable f a b -> a ≤ b.
Proof.
  intro pr. refine (Trunc_rec _ (pr 1 Rlt_0_1)). intros [s [S [[hs hS] _]]].
  exact (lower_sum_le f a b s hs).
Qed.

(** * 2. The integral *)

Definition RiemannInt `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (pr : Riemann_integrable f a b) : R
  := (completeness (lower_set f a b) (integrable_bound f a b pr) (integrable_inhab f a b pr)).1.

Lemma RiemannInt_lub `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (pr : Riemann_integrable f a b)
  : is_lub (lower_set f a b) (RiemannInt f a b pr).
Proof.
  exact (completeness (lower_set f a b) (integrable_bound f a b pr) (integrable_inhab f a b pr)).2.
Qed.

Lemma RiemannInt_is_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (pr : Riemann_integrable f a b)
  : is_integral f a b (RiemannInt f a b pr).
Proof.
  destruct (RiemannInt_lub f a b pr) as [ub least]. split.
  - intros s hs. exact (ub s (tr hs)).
  - intros S hS. exact (least S (upper_bounds_lower_set f a b S hS)).
Qed.

(** * 3. Uniqueness and the greatest lower bound *)

Lemma Rdist_within `{lem : ExcludedMiddle} `{ua : Univalence}
  (s S I J eps : R) : s ≤ I -> I ≤ S -> s ≤ J -> J ≤ S -> S - s < eps
  -> Rdist I J < eps.
Proof.
  intros h1 h2 h3 h4 he. unfold Rdist. apply Rabs_def1.
  - exact (Rle_lt_trans _ _ _ (Rplus_le_compat _ _ _ _ h2 (Ropp_le_contravar _ _ h3)) he).
  - refine (Rlt_rewrite_r (x := - eps) (y := - (J - I)) _ _); [cring_paths |].
    apply Ropp_lt_contravar.
    exact (Rle_lt_trans _ _ _ (Rplus_le_compat _ _ _ _ h4 (Ropp_le_contravar _ _ h1)) he).
Qed.

Lemma is_integral_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b I J : R) : Riemann_integrable f a b
  -> is_integral f a b I -> is_integral f a b J -> I = J.
Proof.
  intros pr [hI1 hI2] [hJ1 hJ2]. apply cond_eq. intros eps he.
  refine (Trunc_rec _ (pr eps he)). intros [s [S [[hs hS] d]]].
  exact (Rdist_within s S I J eps (hI1 s hs) (hI2 S hS) (hJ1 s hs) (hJ2 S hS) d).
Qed.

Lemma RiemannInt_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b I : R) (pr : Riemann_integrable f a b)
  : is_integral f a b I -> RiemannInt f a b pr = I.
Proof. exact (is_integral_unique f a b _ I pr (RiemannInt_is_integral f a b pr)). Qed.

Lemma RiemannInt_P_indep `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (pr1 pr2 : Riemann_integrable f a b)
  : RiemannInt f a b pr1 = RiemannInt f a b pr2.
Proof. exact (RiemannInt_unique f a b _ pr1 (RiemannInt_is_integral f a b pr2)). Qed.

(** Every lower bound of the upper sums is below the integral. *)
Lemma RiemannInt_glb `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b J : R) (pr : Riemann_integrable f a b)
  : (forall S, upper_sum f a b S -> J ≤ S) -> J ≤ RiemannInt f a b pr.
Proof.
  intro hJ. destruct (RiemannInt_is_integral f a b pr) as [h1 _].
  set (I := RiemannInt f a b pr) in *.
  destruct (Rle_lt_dec J I) as [p | p]; [exact p |].
  refine (Empty_rec (Trunc_rec _ (pr _ (Rlt_minus_pos _ _ p)))). intros [s [S [[hs hS] d]]].
  refine (Rlt_not_le _ _ _ (hJ S hS)).
  refine (Rlt_rewrite_l (x := S - s + s) _ (Rlt_rewrite_r (y := J - I + I) _ _));
    [cring_paths | cring_paths |].
  exact (Rlt_le_trans _ _ _ (Rplus_lt_compat_r _ _ s d) (Rplus_le_compat_l _ _ _ (h1 s hs))).
Qed.

(** * 4. Constants *)

Lemma Riemann_integrable_const `{ua : Univalence}
  (c a b : R) : a ≤ b -> Riemann_integrable (fun _ => c) a b.
Proof.
  intros hab eps he. apply tr. exists (c * (b - a)), (c * (b - a)).
  refine (lower_sum_const c a b hab, upper_sum_one _ a b c hab (fun _ _ _ => Rle_refl c), _).
  exact (Rlt_rewrite_l (x := 0) (Rplus_opp_r _)^ he).
Qed.

Lemma RiemannInt_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c a b : R) (pr : Riemann_integrable (fun _ => c) a b)
  : RiemannInt (fun _ => c) a b pr = c * (b - a).
Proof.
  pose proof (integrable_le _ a b pr) as hab.
  refine (RiemannInt_unique _ a b _ pr (_, _)).
  - intros s hs. exact (lower_le_upper _ a b s _ hs (upper_sum_one _ a b c hab (fun _ _ _ => Rle_refl c))).
  - intros S hS. exact (lower_le_upper _ a b _ S (lower_sum_const c a b hab) hS).
Qed.

Example RiemannInt_one_01 `{lem : ExcludedMiddle} `{ua : Univalence}
  (pr : Riemann_integrable (fun _ => 1) 0 1)
  : RiemannInt (fun _ => 1) 0 1 pr = 1.
Proof. refine (RiemannInt_const _ _ _ pr @ _). cring_paths. Qed.
