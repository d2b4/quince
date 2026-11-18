(** Real polynomials as coefficient lists, for calculus. A list
    [a₀ :: a₁ :: …] is evaluated by Horner's rule
    ([rpoly_eval (a :: q) u = a + u · rpoly_eval q u]); coefficientwise
    sums and scalar multiples evaluate to sums and multiples
    ([rpoly_eval_add], [rpoly_eval_scale]); the formal derivative
    [rpoly_deriv] is the derivative of the evaluation
    ([rpoly_eval_derivable]). The exponential beats every polynomial:
    [uᵏ q(u) e^{-u}] tends to [0] as [u] grows
    ([rpoly_exp_decay]), from Analysis/ExpPolyDecay's
    [poly_exp_decay] one coefficient at a time. Examples evaluate
    [1 + 2u] at [3] and differentiate [1 + 2u + 3u²].

    Original. Algebra/PolyEval evaluates polynomials over any
    commutative ring; this file keeps plain lists over [R], where the
    derivative and the analysis live.

    Contents:
    1. Evaluation, sums and scalar multiples
    2. The derivative
    3. Decay against the exponential

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow MinMax Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpPolyDecay Derivatives.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Evaluation, sums and scalar multiples *)

Fixpoint rpoly_eval (p : list R) (u : R) : R
  := match p with
     | nil => 0
     | a :: q => a + u * rpoly_eval q u
     end.

Fixpoint rpoly_add (p q : list R) : list R
  := match p, q with
     | nil, _ => q
     | _, nil => p
     | a :: p', b :: q' => (a + b) :: rpoly_add p' q'
     end.

Fixpoint rpoly_scale (c : R) (p : list R) : list R
  := match p with
     | nil => nil
     | a :: q => (c * a) :: rpoly_scale c q
     end.

Example rpoly_eval_at : rpoly_eval (1 :: 2 :: nil) 3 = 1 + 3 * (2 + 3 * 0)
  := idpath.

Example rpoly_add_at (a b c : R) : rpoly_add (a :: b :: nil) (c :: nil) = (a + c) :: b :: nil
  := idpath.

Example rpoly_scale_at (c a : R) : rpoly_scale c (a :: nil) = (c * a) :: nil
  := idpath.

Lemma rpoly_eval_add (p q : list R) (u : R)
  : rpoly_eval (rpoly_add p q) u = rpoly_eval p u + rpoly_eval q u.
Proof.
  revert q. induction p as [| a p ih]; intro q; [cbn; cring_paths|].
  destruct q as [| b q]; cbn; [cring_paths|].
  rewrite ih. cring_paths.
Qed.

Lemma rpoly_eval_scale (c : R) (p : list R) (u : R)
  : rpoly_eval (rpoly_scale c p) u = c * rpoly_eval p u.
Proof.
  induction p as [| a p ih]; cbn; [cring_paths|].
  rewrite ih. cring_paths.
Qed.

(** * 2. The derivative *)

(** [(a + u q)' = q + u q'], as coefficient lists. *)
Fixpoint rpoly_deriv (p : list R) : list R
  := match p with
     | nil => nil
     | a :: q => rpoly_add q (0 :: rpoly_deriv q)
     end.

Example rpoly_deriv_at (a b c : R)
  : rpoly_deriv (a :: b :: c :: nil) = (b + 0) :: (c + (c + 0)) :: 0 :: nil
  := idpath.

Lemma rpoly_eval_derivable (p : list R) (u : R)
  : derivable_pt_lim (rpoly_eval p) u (rpoly_eval (rpoly_deriv p) u).
Proof.
  induction p as [| a p ih]; [exact (derivable_pt_lim_const 0 u)|].
  refine (transport (derivable_pt_lim (rpoly_eval (a :: p)) u) _
            (derivable_pt_lim_plus (fun _ => a) (fun v => v * rpoly_eval p v) u _ _
               (derivable_pt_lim_const a u)
               (derivable_pt_lim_mult (fun v => v) (rpoly_eval p) u _ _
                  (derivable_pt_lim_id u) ih))).
  cbn. rewrite rpoly_eval_add. cbn. cring_paths.
Qed.

(** * 3. Decay against the exponential *)

(** [uᵏ q(u) e^{-u}] is eventually below any [ε > 0]: induction on [q],
    the constant term by [poly_exp_decay] and the rest by the case
    [k + 1]. *)
Theorem rpoly_exp_decay (q : list R) (k : nat) (eps : R) (he : 0 < eps)
  : {B : R & prod (0 < B)
       (forall u, B ≤ u -> Rabs (pow u k * rpoly_eval q u * exp (- u)) < eps)}.
Proof.
  revert k eps he. induction q as [| a q ih]; intros k eps he.
  - exists 1. refine (Rlt_0_1, fun u _ => _). cbn.
    assert (z : pow u k * 0 * exp (- u) = 0) by cring_paths. rewrite z, Rabs_R0. exact he.
  - pose proof (Rabs_pos a) as a0.
    pose proof (Rlt_plus_pos (Rabs a) 1 Rlt_0_1) as a2.
    assert (a1 : 0 < 2 * (Rabs a + 1)) by linarith.
    pose proof (Rdiv_pos _ _ he a1) as e1.
    pose proof (Rdiv_pos _ _ he Rlt_0_2) as e2.
    destruct (poly_exp_decay 1 Rlt_0_1 k _ e1) as [B1 [b1 h1]].
    destruct (ih (S k) _ e2) as [B2 [b2 h2]].
    exists (Rmax B1 B2).
    refine (Rlt_le_trans _ _ _ b1 (Rmax_l B1 B2), fun u hu => _).
    pose proof (Rle_trans _ _ _ (Rmax_l B1 B2) hu) as u1.
    pose proof (Rle_trans _ _ _ (Rmax_r B1 B2) hu) as u2.
    pose proof (Rlt_le_trans _ _ _ b1 u1) as u0.
    assert (split : pow u k * rpoly_eval (a :: q) u * exp (- u)
                    = a * (pow u k * exp (- (1 * u))) + pow u (S k) * rpoly_eval q u * exp (- u)).
    { cbn. assert (h1u : 1 * u = u) by cring_paths. rewrite h1u. cring_paths. }
    rewrite split.
    pose proof (h1 u u1) as x1. pose proof (h2 u u2) as x2.
    set (X := pow u k * exp (- (1 * u))) in *.
    assert (X0 : 0 ≤ X).
    { exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (pow_lt u k u0) (exp_pos _))). }
    refine (Rle_lt_trans _ _ _ (Rabs_triang _ _) _).
    rewrite Rabs_mult, (Rabs_pos_eq X X0).
    assert (x3 : Rabs a * X ≤ (Rabs a + 1) * (eps / (2 * (Rabs a + 1)))).
    { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ X0 (Rlt_le_incl _ _ a2)) _).
      exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ a0 a2))
               (Rlt_le_incl _ _ x1)). }
    assert (x4 : (Rabs a + 1) * (eps / (2 * (Rabs a + 1))) = eps / 2).
    { cfield_paths.
      split; apply Rlt_neq; [exact Rlt_0_2 | exact (Rle_lt_trans _ _ _ a0 a2)]. }
    rewrite x4 in x3.
    assert (x5 : eps / 2 + eps / 2 = eps) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    linarith.
Qed.

End Classical.
