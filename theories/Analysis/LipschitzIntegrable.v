(** Integrability from a uniform modulus, without [ExcludedMiddle]. If
    [f] is uniformly continuous on [a, b], given as data rather than by
    Heine-Cantor, then the equal pieces of IntegralContinuous squeeze
    its upper and lower sums together, so [f] is Darboux integrable on
    [a, b]. A function that is Lipschitz on [a, b] has a modulus
    [eps / (L + 1)], so it is integrable there; this lets constants
    such as [π] be defined as integrals without excluded middle.

    Original; the argument is that of [continuity_implies_RiemannInt]
    in Analysis/IntegralContinuous with the modulus supplied.

    Contents:
    1. A uniform modulus gives integrability
    2. Lipschitz functions

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Analysis Require Import Sequences UniformContinuity DarbouxSums Integral
  IntegralContinuous.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. A uniform modulus gives integrability *)

Theorem uniform_continuity_integrable (f : R -> R) (a b : R) (hab : a ≤ b)
  (hu : uniform_continuity_ab f a b) : Riemann_integrable f a b.
Proof.
  intros eps he.
  assert (hL : 0 ≤ b - a).
  { refine (Rle_rewrite_l (x := a - a) _ (Rplus_le_compat_r _ _ _ hab)). cring_paths. }
  destruct (eps_split eps (b - a) he hL) as [he' hlt].
  pose proof (two_L_plus_1_pos _ hL) as hK.
  refine (Trunc_rec _ (hu _ he')). intros [d [hd hmod]].
  refine (Trunc_rec _ (pieces_shorter a b d hab hd)). intros [N [hN hNd]].
  pose proof (Rmult_le_pos _ _ hL (Rlt_le_incl _ _ (Rinv_pos _ hN))) as hh.
  destruct (equal_pieces f _ ((b - a) / INR N) a b hh
              (fun y z h1 h2 h3 h4 h5 => hmod y z h1 h2 h3 h4 (Rle_lt_trans _ _ _ h5 hNd))
              N a b (Rle_refl a) (Rle_refl b) ltac:(cfield_lra)) as [s [S [[hs hS] p]]].
  apply tr. exists s, S. refine (hs, hS, _).
  refine (Rlt_rewrite_l (p @ _)^ hlt). cfield_lra.
Qed.

(** * 2. Lipschitz functions *)

Definition lipschitz_on (f : R -> R) (a b L : R) : Type
  := forall y z, a ≤ y -> y ≤ b -> a ≤ z -> z ≤ b -> Rdist (f y) (f z) ≤ L * Rdist y z.

Example lipschitz_on_id (a b : R) : lipschitz_on (fun x => x) a b 1
  := fun y z _ _ _ _ => Rle_rewrite_r (Rmult_1_l _)^ (Rle_refl _).

Lemma lipschitz_uniform (f : R -> R) (a b L : R) (hL : 0 ≤ L) (h : lipschitz_on f a b L)
  : uniform_continuity_ab f a b.
Proof.
  intros eps he.
  pose proof (Rle_lt_trans _ _ _ hL (Rlt_plus_pos L 1 Rlt_0_1)) as pk.
  pose proof (Rdiv_pos _ _ he pk) as pd.
  apply tr. exists (eps / (L + 1)). refine (pd, fun y z h1 h2 h3 h4 hd => _).
  refine (Rle_lt_trans _ _ _ (h y z h1 h2 h3 h4) _).
  refine (Rle_lt_trans _ _ _ (Rmult_le_compat_l _ _ _ hL (Rlt_le_incl _ _ hd)) _).
  refine (Rlt_rewrite_r _ (Rmult_lt_compat_r _ _ _ pd (Rlt_plus_pos L 1 Rlt_0_1))).
  cfield_paths. exact (Rlt_neq _ pk).
Qed.

Corollary lipschitz_integrable (f : R -> R) (a b L : R) (hab : a ≤ b) (hL : 0 ≤ L)
  (h : lipschitz_on f a b L) : Riemann_integrable f a b.
Proof. exact (uniform_continuity_integrable f a b hab (lipschitz_uniform f a b L hL h)). Qed.

End Classical.
