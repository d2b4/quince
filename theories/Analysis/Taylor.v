(** Taylor's theorem with the Lagrange remainder, under
    [ExcludedMiddle]: if [D 0, ..., D (S n)] is a tower of derivatives
    on [[a, x]] with [a < x], then for some [c] strictly between them
    [D 0 x] differs from its Taylor polynomial of order [n] at [a] by
    [D (S n) c (x - a)^(S n) / (S n)!]. The proof applies Rolle to
    [g t = D 0 x - taylor D n t x - K (x - t)^(S n) / (S n)!], with [K]
    chosen so that [g a = 0]; [g x = 0] since the polynomial at its
    centre is [D 0 x], and [g' c = 0] forces [K = D (S n) c]. At
    [n = 0] this is the mean value theorem.

    Original; Spivak, Calculus, the chapter on Taylor polynomials, gave
    the statement and the auxiliary function.

    Contents:
    1. The auxiliary function
    2. Taylor's theorem
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ExtremeValue Rolle
  TaylorPoly.
Local Open Scope hierarchy_scope.

(** * 1. The auxiliary function *)

Section Auxiliary.

  Definition taylor_K `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : nat -> R -> R) (n : nat) (a x : R) : R
    := (D O x - taylor D n a x) * Rfact (S n) / pow (x - a) (S n).

  Definition taylor_aux `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : nat -> R -> R) (n : nat) (a x : R) (t : R) : R
    := D O x - taylor D n t x - (taylor_K D n a x) * pow (x - t) (S n) / Rfact (S n).

  Lemma taylor_aux_a `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : nat -> R -> R) (n : nat) (a x : R) (hax : a < x) : taylor_aux D n a x a = 0.
  Proof.
    unfold taylor_aux, taylor_K.
    pose proof (pow_lt _ (S n) (Rlt_minus_pos _ _ hax)) as pp.
    cfield_paths. split; [exact (Rlt_neq _ pp) | exact (Rlt_neq _ (Rfact_pos _))].
  Qed.

  Lemma taylor_aux_x `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : nat -> R -> R) (n : nat) (a x : R) : taylor_aux D n a x x = 0.
  Proof.
    unfold taylor_aux. rewrite taylor_centre, pow_S, (Rplus_opp_r x). cring_paths.
  Qed.

  Lemma derivable_pt_lim_taylor_aux `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : nat -> R -> R) (n : nat) (a x : R) (t : R)
    (hD : forall k, (k <= n)%nat -> derivable_pt_lim (D k) t (D (S k) t))
    : derivable_pt_lim (taylor_aux D n a x) t
        (- (D (S n) t * pow (x - t) n / Rfact n)
         + (taylor_K D n a x) * (INR (S n) * pow (x - t) n) / Rfact (S n)).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_minus _ _ t _ _
                 (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const (D O x) t)
                    (derivable_pt_lim_taylor D n x t hD))
                 (derivable_pt_lim_ext (fun s => (taylor_K D n a x / Rfact (S n)) * pow (x - s) (S n))
                    (fun s => (taylor_K D n a x) * pow (x - s) (S n) / Rfact (S n)) t _
                    (fun s => ltac:(cbv beta; cring_paths))
                    (derivable_pt_lim_scal _ _ t _ (derivable_pt_lim_pow_sub x t n))))).
    cring_paths.
  Qed.

End Auxiliary.

(** * 2. Taylor's theorem *)

Theorem taylor_lagrange `{lem : ExcludedMiddle} `{ua : Univalence}
    (D : nat -> R -> R) (n : nat) (a x : R)
  (hax : a < x) (hD : derivs_upto D n a x)
  : merely {c : R & prod (prod (a < c) (c < x))
      (D O x - taylor D n a x = D (S n) c * pow (x - a) (S n) / Rfact (S n))}.
Proof.
  pose (hD' := fun t h1 h2 k (p : (k <= n)%nat) => hD k t p h1 h2).
  pose (dg := fun t h1 h2 => derivable_pt_lim_taylor_aux D n a x t (hD' t h1 h2)).
  refine (Trunc_functor (-1) _
            (Rolle (taylor_aux D n a x) a x hax
               (fun t h1 h2 => derivable_continuous_pt _ t _ (dg t h1 h2))
               (fun t h1 h2 => (_; dg t (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)))
               (taylor_aux_a D n a x hax @ (taylor_aux_x D n a x)^))).
  intros [c [[ac cx] d0]]. exists c. refine ((ac, cx), _).
  pose proof (uniqueness_limite _ _ _ _ d0
                (dg c (Rlt_le_incl _ _ ac) (Rlt_le_incl _ _ cx))) as e0.
  pose proof (pow_lt _ n (Rlt_minus_pos _ _ cx)) as pp.
  pose proof (pow_lt _ (S n) (Rlt_minus_pos _ _ hax)) as pp'.
  pose proof (Rfact_pos n) as pf.
  assert (eK : taylor_K D n a x = D (S n) c).
  { set (K := taylor_K D n a x) in *.
    assert (e1 : K - D (S n) c = 0).
    { refine (_ @ ap (fun w => w * Rfact n / pow (x - c) n) e0^ @ _).
      - rewrite Rfact_S. cfield_paths.
        repeat split; apply Rlt_neq; first [exact pp | exact pf | exact (INR_S_pos n)].
      - cfield_paths. exact (Rlt_neq _ pp). }
    refine (_ @ ap (fun w => w + D (S n) c) e1 @ _); cring_paths. }
  rewrite <- eK. unfold taylor_K.
  cfield_paths. split; [exact (Rlt_neq _ pp') | exact (Rlt_neq _ (Rfact_pos _))].
Qed.

(** * 3. Examples *)

Example taylor_K_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (D : nat -> R -> R) (n : nat) (a x : R)
  : taylor_K D n a x = (D O x - taylor D n a x) * Rfact (S n) / pow (x - a) (S n)
  := idpath.

Example taylor_aux_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (D : nat -> R -> R) (n : nat) (a x t : R)
  : taylor_aux D n a x t
    = D O x - taylor D n t x - taylor_K D n a x * pow (x - t) (S n) / Rfact (S n)
  := idpath.
