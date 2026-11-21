(** The continuous functional calculus is multiplicative and unique. For
    a self-adjoint [T] with [0 ≤ T ≤ I] on a real Hilbert space and [f],
    [g] continuous on [[0, 1]]: [(f g)(T) = f(T) ∘ g(T)] ([cfc_mult]),
    hence [(c f)(T) = c f(T)] ([cfc_scal]); and any assignment
    [f ↦ Φ(f)] that sends the identity to [T], constants to scalars, sums
    to sums and products to composites, and is bounded by the sup norm on
    [[0, 1]], is [cfc] ([cfc_unique]).

    Written here, after the route of the hint for section 27's bounded
    self-adjoint operators (step 6), and the uniqueness half of
    Schnaubelt's Theorem 4.11 (KIT notes, 2025), whose proof, as that hint
    records it, agrees on polynomials and extends by density; here
    density is the uniform convergence of the Bernstein approximants.

    Contents:
    1. Multiplicativity
    2. Uniqueness
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import PolyFun.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Probability Require Import Bernstein.
From Quince.Probability Require Import Weierstrass.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PolyOperator.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import PolyOperatorBound.
From Quince.Functional Require Import ContinuousCalculus.

Local Open Scope hierarchy_scope.

Section ContinuousCalculusMult.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Local Notation nrm := (inner_norm ip).
  Local Notation dist := (inner_dist ip).
  Local Notation cfc := (cfc ip T sT h0 h1).

  (** * 1. Multiplicativity *)

  (** [(f g)(T) = f(T) ∘ g(T)]. *)
  Theorem cfc_mult (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
      (hfg : continuous_on (fun x => f x * g x) 0 1) (v : V)
    : cfc (fun x => f x * g x) hfg v = cfc f hf (cfc g hg v).
  Proof.
    pose proof (inner_module (ip := ip)). pose proof (ishset_metric dist) as hV.
    pose proof (continuity_ab_abs_bound f 0 1 (Rlt_le_incl _ _ Rlt_0_1) hf) as bf.
    pose proof (continuity_ab_abs_bound g 0 1 (Rlt_le_incl _ _ Rlt_0_1) hg) as bg.
    strip_truncations. destruct bf as [Mf bf], bg as [Mg bg].
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (bf 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1))) as Mf0.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (bg 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1))) as Mg0.
    pose proof (inner_norm_nonneg ip v) as n0.
    apply (dist_eq (d := dist)). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
    apply (le_of_eps_mult _ ((2 * Mf + 2 * Mg) * nrm v)).
    { apply Rmult_le_pos; [linarith | exact n0]. }
    intros eps he.
    pose proof (bernstein_close f hf eps he) as a.
    pose proof (bernstein_close g hg eps he) as b.
    strip_truncations. destruct a as [n a], b as [m b]. apply tr.
    pose (hp := bernstein_polyfun f (S n)). pose (hq := bernstein_polyfun g (S m)).
    pose proof (bernstein_abs_le f Mf bf (S n)) as bp.
    pose proof (bernstein_abs_le g Mg bg (S m)) as bq.
    pose proof (ismodulehom_poly_op ip T hp).
    (* 1. [f g] against [p q] *)
    assert (hb : forall x, 0 ≤ x -> x ≤ 1
                 -> Rabs (f x * g x - bernstein f (S n) x * bernstein g (S m) x)
                    ≤ Mf * eps + eps * Mg).
    { intros x x0 x1.
      assert (e : f x * g x - bernstein f (S n) x * bernstein g (S m) x
                  = f x * (g x - bernstein g (S m) x)
                    + (f x - bernstein f (S n) x) * bernstein g (S m) x) by cring_paths.
      rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite !Rabs_mult.
      pose proof (Rmult_le_compat_r (Rabs (g x - bernstein g (S m) x)) _ _ (Rabs_pos _)
                    (bf x x0 x1)) as c1.
      pose proof (Rmult_le_compat_l _ _ _ Mf0 (b x x0 x1)) as c2.
      pose proof (Rmult_le_compat_r (Rabs (bernstein g (S m) x)) _ _ (Rabs_pos _)
                    (a x x0 x1)) as c3.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) (bq x x0 x1)) as c4.
      linarith. }
    pose proof (cfc_approx ip T sT h0 h1 _ hfg (polyfun_mult _ _ hp hq) _ hb v) as q1.
    cbn [poly_op] in q1.
    (* 2. [p(T) q(T) v] against [p(T) g(T) v] *)
    pose proof (cfc_approx ip T sT h0 h1 g hg hq eps b v) as q2.
    pose proof (poly_op_bound ip T sT h0 h1 hp Mf bp (poly_op hq T v - cfc g hg v)) as q3.
    rewrite (modulehom_minus (R := R) (poly_op hp T)) in q3.
    change (nrm (poly_op hp T (poly_op hq T v) - poly_op hp T (cfc g hg v)))
      with (dist (poly_op hp T (poly_op hq T v)) (poly_op hp T (cfc g hg v))) in q3.
    change (nrm (poly_op hq T v - cfc g hg v)) with (dist (poly_op hq T v) (cfc g hg v)) in q3.
    rewrite (dist_sym (poly_op hq T v)) in q3.
    pose proof (Rmult_le_compat_l _ _ _ Mf0 q2) as q4.
    (* 3. [p(T) g(T) v] against [f(T) g(T) v] *)
    pose proof (cfc_approx ip T sT h0 h1 f hf hp eps a (cfc g hg v)) as q5.
    rewrite (dist_sym (cfc f hf (cfc g hg v))) in q5.
    pose proof (cfc_bound ip T sT h0 h1 g hg Mg bg v) as q6.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) q6) as q7.
    pose proof (dist_tri (cfc (fun x => f x * g x) hfg v) (poly_op hp T (poly_op hq T v))
                  (poly_op hp T (cfc g hg v))) as t1.
    pose proof (dist_tri (cfc (fun x => f x * g x) hfg v) (poly_op hp T (cfc g hg v))
                  (cfc f hf (cfc g hg v))) as t2.
    assert (z1 : (Mf * eps + eps * Mg) * nrm v = eps * (Mf * nrm v) + eps * (Mg * nrm v))
      by cring_paths.
    assert (z2 : Mf * (eps * nrm v) = eps * (Mf * nrm v)) by cring_paths.
    assert (z4 : eps * ((2 * Mf + 2 * Mg) * nrm v)
                 = 2 * (eps * (Mf * nrm v)) + 2 * (eps * (Mg * nrm v))) by cring_paths.
    rewrite z1 in q1. rewrite z2 in q4. rewrite z4.
    linarith.
  Qed.

  (** [(c f)(T) = c f(T)]. *)
  Corollary cfc_scal (c : R) (f : R -> R) (hf : continuous_on f 0 1)
      (hcf : continuous_on (fun x => c * f x) 0 1) (v : V)
    : cfc (fun x => c * f x) hcf v = scalar c (cfc f hf v).
  Proof.
    rewrite (cfc_mult (fun _ => c) f (continuous_on_const c 0 1) hf hcf v).
    exact (cfc_poly ip T sT h0 h1 (polyfun_const c) _ _).
  Qed.

  (** * 2. Uniqueness *)

  Lemma polyfun_continuous_on {p : R -> R} (hp : IsPolyFun p) : continuous_on p 0 1.
  Proof. intros x _ _. exact (polyfun_continuous p hp x). Qed.

  Section Unique.

    Context (Phi : forall f : R -> R, continuous_on f 0 1 -> V -> V)
      (pid : forall hc v, Phi (fun x => x) hc v = T v)
      (pconst : forall (c : R) hc v, Phi (fun _ => c) hc v = scalar c v)
      (pplus : forall f g hf hg hfg v,
          Phi (fun x => f x + g x) hfg v = Phi f hf v + Phi g hg v)
      (pmult : forall f g hf hg hfg v,
          Phi (fun x => f x * g x) hfg v = Phi f hf (Phi g hg v))
      (pbound : forall f hf c, (forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c)
         -> forall v, nrm (Phi f hf v) ≤ c * nrm v).

    (** On polynomial functions, [Φ] is [poly_op]. *)
    Lemma phi_poly {p : R -> R} (hp : IsPolyFun p) (hcp : continuous_on p 0 1) (v : V)
      : Phi p hcp v = poly_op hp T v.
    Proof.
      induction hp as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg] in hcp, v |- *; cbn [poly_op].
      - exact (pconst c hcp v).
      - exact (pid hcp v).
      - rewrite (pplus f g (polyfun_continuous_on hf) (polyfun_continuous_on hg) hcp v), IHf, IHg.
        reflexivity.
      - rewrite (pmult f g (polyfun_continuous_on hf) (polyfun_continuous_on hg) hcp v), IHg, IHf.
        reflexivity.
    Qed.

    (** [Φ] is [cfc]. *)
    Theorem cfc_unique (f : R -> R) (hc : continuous_on f 0 1) (v : V)
      : Phi f hc v = cfc f hc v.
    Proof.
      pose proof (inner_norm_nonneg ip v) as n0.
      apply (dist_eq (d := dist)). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
      apply (le_of_eps_mult _ (2 * nrm v)); [linarith |]. intros eps he.
      pose proof (bernstein_close f hc eps he) as a. strip_truncations.
      destruct a as [n a]. apply tr.
      pose (hp := bernstein_polyfun f (S n)). pose (p := bernstein f (S n)).
      pose (hcp := polyfun_continuous_on hp).
      pose (cr := polyfun_continuous_on (polyfun_mult _ _ (polyfun_const (- (1 : R))) hp)).
      assert (hd : continuous_on (fun x => f x + (fun x => (fun _ => - (1 : R)) x * p x) x) 0 1).
      { intros x x0 x1. exact (continuity_pt_plus _ _ x (hc x x0 x1) (cr x x0 x1)). }
      pose proof (pplus f _ hc cr hd v) as e1.
      rewrite (pmult (fun _ => - (1 : R)) p (continuous_on_const _ 0 1) hcp cr v), pconst,
        (phi_poly hp hcp v), (scalar_neg_one ip) in e1.
      assert (hb : forall x, 0 ≤ x -> x ≤ 1
                   -> Rabs ((fun x => f x + (fun x => (fun _ => - (1 : R)) x * p x) x) x) ≤ eps).
      { intros x x0 x1. cbn beta.
        assert (z : f x + - (1 : R) * p x = f x - p x) by cring_paths. rewrite z. exact (a x x0 x1). }
      pose proof (pbound _ hd eps hb v) as q1. rewrite e1 in q1.
      change (nrm (Phi f hc v - poly_op hp T v)) with (dist (Phi f hc v) (poly_op hp T v)) in q1.
      pose proof (cfc_approx ip T sT h0 h1 f hc hp eps a v) as q2.
      rewrite (dist_sym (cfc f hc v)) in q2.
      pose proof (dist_tri (Phi f hc v) (poly_op hp T v) (cfc f hc v)) as t.
      assert (z : eps * (2 * nrm v) = eps * nrm v + eps * nrm v) by cring_paths.
      rewrite z. linarith.
    Qed.

  End Unique.

  (** * 3. Examples *)

  (** The identity gives [T]. *)
  Example cfc_id (hc : continuous_on (fun x => x) 0 1) (v : V) : cfc (fun x => x) hc v = T v
    := cfc_poly ip T sT h0 h1 polyfun_id hc v.

End ContinuousCalculusMult.
