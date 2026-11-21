(** Compact operators between normed spaces: a map is compact when it
    takes every bounded sequence to one with a convergent subsequence
    ([IsCompactOperator]). Sums, scalar multiples and compositions with
    bounded linear maps on either side are compact ([iscompact_plus],
    [iscompact_scalar], [iscompact_compose_l], [iscompact_compose_r]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.66 (the definition) and 10.69(b) with its
    proof, pp. 312–313. Axler's operators act on one Hilbert
    space; here they go between two normed modules over a ring with an
    absolute value, and 10.69(b)'s [S ∈ B(V)] is a bounded linear map.
    The subsequence is an [increasing_index].

    Contents:
    1. The definition
    2. Limits along subsequences, of sums and of images
    3. The compact maps under sums, scalars and compositions
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import Filter.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import LinearFunctional.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import MonotoneSubsequence.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import BoundedLinear.

Local Open Scope hierarchy_scope.

(** * 1. The definition *)

Section CompactDefinition.

  Context {E F : Type} `{Plus F, Neg F} (nE : E -> R) (nF : F -> R).

  #[local] Instance open_cpt_codomain : Open F := open_metric (norm_dist nF).

  (** Axler's 10.66: every bounded sequence has a subsequence whose
      images converge. *)
  Definition IsCompactOperator (T : E -> F) : Type
    := forall u : nat -> E, merely {M : R & forall k, nE (u k) ≤ M}
       -> merely {phi : nat -> nat & prod (increasing_index phi)
            {l : F & is_lim (fun k => T (u (phi k))) eventually l}}.

End CompactDefinition.

(** * 2. Limits along subsequences, of sums and of images *)

Section MetricSubsequence.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_cpt_metric : Open X := open_metric d.

  Lemma is_lim_increasing_index `{ua : Univalence} (w : nat -> X) (x : X)
      (phi : nat -> nat) (hphi : increasing_index phi) (l : is_lim w eventually x)
    : is_lim (fun k => w (phi k)) eventually x.
  Proof.
    apply (snd (is_lim_sequence_metric_iff d _ _)). intros e he.
    refine (Trunc_functor (-1) _ (fst (is_lim_sequence_metric_iff d w x) l e he)).
    intros [N h]. exact (N; fun n hn => h _ (leq_trans hn (increasing_index_ge phi hphi n))).
  Qed.

End MetricSubsequence.

Section NormedLimits.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {F G : Type} `{Plus F, Zero F, Neg F, Scalar K F} `{Plus G, Zero G, Neg G, Scalar K G}
    (nF : F -> R) (nG : G -> R) `{!IsNormedModule F abs nF} `{!IsNormedModule G abs nG}.

  #[local] Instance open_cpt_F : Open F := open_metric (norm_dist nF).
  #[local] Instance open_cpt_G : Open G := open_metric (norm_dist nG).

  Lemma is_lim_norm_plus `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat -> F) (x y : F)
      (la : is_lim a eventually x) (lb : is_lim b eventually y)
    : is_lim (fun n => a n + b n) eventually (x + y).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nF) a x) la _ (Rhalf_pos e he)) as ha.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nF) b y) lb _ (Rhalf_pos e he)) as hb.
    strip_truncations. destruct ha as [N ha], hb as [M hb].
    refine (tr (nat_max N M; fun n hn => _)).
    pose proof (ha n (leq_trans (leq_nat_max_l N M) hn)).
    pose proof (hb n (leq_trans (leq_nat_max_r N M) hn)).
    unfold norm_dist in *. rewrite (abgroup_minus_interchange (op := plus)).
    pose proof (normed_triangle (abs := abs) (nrm := nF) (x - a n) (y - b n)).
    pose proof (Rhalf_sum e). linarith.
  Qed.

  (** A bounded linear map takes limits to limits. *)
  Lemma is_lim_bounded_image `{lem : ExcludedMiddle} `{ua : Univalence}
      (B : F -> G) `{!IsBoundedLinear (K := K) nF nG B} (w : nat -> F) (x : F)
      (l : is_lim w eventually x)
    : is_lim (fun n => B (w n)) eventually (B x).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nG) _ _)). intros e he.
    pose proof (bounded_const nF nG B) as b. strip_truncations. destruct b as [c [hc hb]].
    assert (hc1 : 0 < c + 1) by linarith.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nF) w x) l _ (Rdiv_pos _ _ he hc1)) as h.
    strip_truncations. destruct h as [N h]. refine (tr (N; fun n hn => _)).
    assert (d : norm_dist nG (B x) (B (w n)) ≤ c * norm_dist nF x (w n)).
    { unfold norm_dist. rewrite <- (modulehom_minus (R := K) B). exact (hb _). }
    exact (Rle_lt_trans _ _ _ d (mult_lt_of_lt_div c e _ hc he (h n hn))).
  Qed.

  (** Scalar multiplication by [c] takes limits to limits. *)
  Lemma is_lim_norm_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (c : K) (w : nat -> F)
      (x : F) (l : is_lim w eventually x)
    : is_lim (fun n => scalar c (w n)) eventually (scalar c x).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (absval_nonneg (abs := abs) c) as hc.
    assert (hc1 : 0 < abs c + 1) by linarith.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nF) w x) l _ (Rdiv_pos _ _ he hc1)) as h.
    strip_truncations. destruct h as [N h]. refine (tr (N; fun n hn => _)).
    assert (d : norm_dist nF (scalar c x) (scalar c (w n)) = abs c * norm_dist nF x (w n)).
    { unfold norm_dist. rewrite <- (scalar_neg_r c), <- (scalar_plus_r c).
      exact (normed_scalar (abs := abs) _ _). }
    rewrite d. exact (mult_lt_of_lt_div (abs c) e _ hc he (h n hn)).
  Qed.

End NormedLimits.

(** * 3. The compact maps under sums, scalars and compositions *)

Section Ideal.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    `{Plus G, Zero G, Neg G, Scalar K G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
    `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsNormedModule G abs nG}.

  #[local] Instance open_ideal_F : Open F := open_metric (norm_dist nF).
  #[local] Instance open_ideal_G : Open G := open_metric (norm_dist nG).

  (** Axler's proof of 10.69(a), addition: a subsequence for [S], then
      one of it for [T]. *)
  Theorem iscompact_plus `{lem : ExcludedMiddle} `{ua : Univalence} (S T : E -> F)
      (cS : IsCompactOperator nE nF S) (cT : IsCompactOperator nE nF T)
    : IsCompactOperator nE nF (fun v => S v + T v).
  Proof.
    intros u hu. pose proof (cS u hu) as a. strip_truncations.
    destruct a as [phi [hphi [x lx]]], hu as [M hM].
    refine (Trunc_functor (-1) _ (cT (fun k => u (phi k)) (tr (M; fun k => hM (phi k))))).
    intros [psi [hpsi [y ly]]].
    refine ((fun k => phi (psi k)); (increasing_index_compose phi psi hphi hpsi, (x + y; _))).
    apply (is_lim_norm_plus abs nF); [| exact ly].
    exact (is_lim_increasing_index (norm_dist nF) _ x psi hpsi lx).
  Qed.

  Theorem iscompact_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (c : K) (T : E -> F)
      (cT : IsCompactOperator nE nF T)
    : IsCompactOperator nE nF (fun v => scalar c (T v)).
  Proof.
    intros u hu. refine (Trunc_functor (-1) _ (cT u hu)). intros [phi [hphi [x lx]]].
    exact (phi; (hphi, (scalar c x; is_lim_norm_scalar abs nF c _ x lx))).
  Qed.

  (** Axler's 10.69(b), [S T]: [S] takes the convergent subsequence to
      a convergent one. *)
  Theorem iscompact_compose_l `{lem : ExcludedMiddle} `{ua : Univalence} (T : E -> F)
      (B : F -> G) `{!IsBoundedLinear (K := K) nF nG B} (cT : IsCompactOperator nE nF T)
    : IsCompactOperator nE nG (fun v => B (T v)).
  Proof.
    intros u hu. refine (Trunc_functor (-1) _ (cT u hu)). intros [phi [hphi [x lx]]].
    exact (phi; (hphi, (B x; is_lim_bounded_image abs nF nG B _ x lx))).
  Qed.

  (** Axler's 10.69(b), [T S]: [S] takes a bounded sequence to a bounded
      one. *)
  Theorem iscompact_compose_r `{ua : Univalence} (T : E -> F) (B : G -> E)
      `{!IsBoundedLinear (K := K) nG nE B} (cT : IsCompactOperator nE nF T)
    : IsCompactOperator nG nF (fun v => T (B v)).
  Proof.
    intros u hu. apply (cT (fun k => B (u k))).
    pose proof (bounded_const nG nE B) as b. strip_truncations. destruct b as [c [hc hb]].
    destruct hu as [M hM].
    exact (tr (c * M; fun k => Rle_trans _ _ _ (hb (u k)) (Rmult_le_compat_l _ _ _ hc (hM k)))).
  Qed.

End Ideal.

(** * 4. Examples *)

Section Examples.

  Context {E F : Type} `{Plus F, Zero F, Neg F} (nE : E -> R) (nF : F -> R).

  #[local] Instance open_examples_F : Open F := open_metric (norm_dist nF).

  (** The zero map is compact: every subsequence of its images is
      constant. *)
  Example iscompact_zero_map : IsCompactOperator nE nF (fun _ : E => 0).
  Proof.
    intros u _. exact (tr (idmap; ((fun k => leq_refl _), (0; is_lim_const eventually (IsPreFilter0 := filter_prefilter) 0)))).
  Defined. (* data: the subsequence is the identity *)

End Examples.
