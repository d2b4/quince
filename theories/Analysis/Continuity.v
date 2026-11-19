(** Continuity of real functions at a point: [continuity_pt f x0] is
    [limit_pt f x0 (f x0)], as in Stdlib, so the algebra of continuous
    functions is the algebra of limits. Since paths in [R] are
    decidable, the punctured neighbourhood can be filled in at [x0]
    ([continuity_pt_full]); from that form follow composition and
    sequential continuity. Clamping to an interval is continuous. A
    function within [K |x - x0|] of [F x0] for [|x - x0| ≤ 1] is
    continuous at [x0] ([continuity_pt_of_near_lipschitz]), and so is a
    Lipschitz function ([continuity_pt_of_lipschitz]).

    Original. The statements follow Rocq Stdlib's Ranalysis1.v and
    Rlimit.v in name ([continuity_pt], [continuity_pt_const],
    [continuity_pt_plus], [continuity_pt_opp], [continuity_pt_minus],
    [continuity_pt_scal], [continuity_pt_mult], [continuity_pt_comp])
    with the truncated existential in place of Stdlib's [exists];
    nothing is copied.

    Contents:
    1. [continuity_pt] and its full-neighbourhood form
    2. The algebra of continuous functions
    3. Composition and sequences
    4. Continuity from a Lipschitz bound

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits.
Local Open Scope hierarchy_scope.

(** * 1. [continuity_pt] and its full-neighbourhood form *)

Definition continuity_pt `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x0 : R) : Type := limit_pt f x0 (f x0).

Lemma continuity_pt_full `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x0 : R)
  : continuity_pt f x0
    -> forall eps : R, 0 < eps
       -> merely {d : R & ((0 < d) * (forall x, Rdist x x0 < d -> Rdist (f x) (f x0) < eps))%type}.
Proof.
  intros Hf eps Heps. refine (Trunc_rec _ (Hf eps Heps)). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun x Hx => _).
  destruct (R_decidable_paths x x0) as [e | n].
  - destruct e^. exact (Rlt_rewrite_l (Rdist_eq (f x0))^ Heps).
  - exact (H x n Hx).
Qed.

Lemma continuity_pt_of_full `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x0 : R)
  : (forall eps : R, 0 < eps
     -> merely {d : R & ((0 < d) * (forall x, Rdist x x0 < d -> Rdist (f x) (f x0) < eps))%type})
    -> continuity_pt f x0.
Proof.
  intros h eps Heps. refine (Trunc_rec _ (h eps Heps)). intros [d [Hd H]].
  apply tr. exists d. exact (Hd, fun x _ Hx => H x Hx).
Qed.

(** * 2. The algebra of continuous functions *)

Lemma continuity_pt_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c x0 : R) : continuity_pt (fun _ => c) x0.
Proof. exact (limit_const c x0). Qed.

Lemma continuity_pt_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (x0 : R) : continuity_pt (fun x => x) x0.
Proof. exact (limit_id x0). Qed.

Example continuity_pt_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : continuity_pt (fun _ => 1) 0 := continuity_pt_const 1 0.

Lemma continuity_pt_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 : R)
  : continuity_pt f x0 -> continuity_pt g x0 -> continuity_pt (fun x => f x + g x) x0.
Proof. exact (limit_plus f g x0 (f x0) (g x0)). Qed.

Lemma continuity_pt_opp `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x0 : R)
  : continuity_pt f x0 -> continuity_pt (fun x => - f x) x0.
Proof. exact (limit_opp f x0 (f x0)). Qed.

Lemma continuity_pt_minus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 : R)
  : continuity_pt f x0 -> continuity_pt g x0 -> continuity_pt (fun x => f x - g x) x0.
Proof. exact (limit_minus f g x0 (f x0) (g x0)). Qed.

Lemma continuity_pt_scal `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (f : R -> R) (x0 : R)
  : continuity_pt f x0 -> continuity_pt (fun x => c * f x) x0.
Proof. exact (limit_scal c f x0 (f x0)). Qed.

Lemma continuity_pt_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 : R)
  : continuity_pt f x0 -> continuity_pt g x0 -> continuity_pt (fun x => f x * g x) x0.
Proof. exact (limit_mult f g x0 (f x0) (g x0)). Qed.

(** Clamping does not increase distances ([clamp_dist]), so it is continuous. *)
Lemma continuity_pt_clamp `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi x0 : R) : continuity_pt (clamp lo hi) x0.
Proof.
  apply continuity_pt_of_full. intros eps peps.
  exact (tr (eps; (peps, fun x hx => Rle_lt_trans _ _ _ (clamp_dist lo hi x x0) hx))).
Qed.

Lemma continuity_pt_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R -> R) (n : nat) (x : R)
  (h : forall k, continuity_pt (f k) x)
  : continuity_pt (fun y => sum_range (fun k => f k y) n) x.
Proof.
  induction n as [| n IH].
  - exact (continuity_pt_const 0 x).
  - exact (continuity_pt_plus _ _ x IH (h n)).
Qed.

(** * 3. Composition and sequences *)

Lemma continuity_pt_comp `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 : R)
  : continuity_pt f x0 -> continuity_pt g (f x0) -> continuity_pt (fun x => g (f x)) x0.
Proof.
  intros Hf Hg eps Heps.
  refine (Trunc_rec _ (continuity_pt_full g (f x0) Hg eps Heps)). intros [d [Hd H]].
  exact (near_mono _ _ _ (fun x Hx => H (f x) Hx) (Hf d Hd)).
Qed.

Lemma continuity_seq `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (u : nat -> R) (x0 : R)
  : continuity_pt f x0 -> Un_cv u x0 -> Un_cv (fun n => f (u n)) (f x0).
Proof.
  intros Hf Hu eps Heps.
  refine (Trunc_rec _ (continuity_pt_full f x0 Hf eps Heps)). intros [d [Hd H]].
  refine (Trunc_rec _ (Hu d Hd)). intros [N HN].
  apply tr. exists N. intros n Hn. exact (H (u n) (HN n Hn)).
Qed.

(** * 4. Continuity from a Lipschitz bound *)

(** A bound [|F x - F x0| ≤ K |x - x0|] for [|x - x0| ≤ 1] gives
    continuity at [x0], with [δ = min 1 (ε / (K + 1))]. *)
Lemma continuity_pt_of_near_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : R -> R) (x0 K : R) (hK : 0 ≤ K)
  (h : forall x, Rabs (x - x0) ≤ 1 -> Rabs (F x - F x0) ≤ K * Rabs (x - x0))
  : continuity_pt F x0.
Proof.
  apply continuity_pt_of_full. intros eps he.
  assert (K1 : 0 < K + 1) by linarith.
  pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ K1)) as ep.
  apply tr. exists (Rmin 1 (eps / (K + 1))). refine (Rmin_pos _ _ Rlt_0_1 ep, _).
  intros x hx. unfold Rdist in *.
  pose proof (Rlt_le_trans _ _ _ hx (Rmin_l _ _)) as h1.
  pose proof (Rlt_le_trans _ _ _ hx (Rmin_r _ _)) as h2.
  pose proof (h x (Rlt_le_incl _ _ h1)) as b.
  pose proof (Rabs_pos (x - x0)) as a0.
  pose proof (Rmult_le_compat_r _ K (K + 1) a0 ltac:(linarith)) as b2.
  pose proof (Rmult_lt_compat_l _ _ _ K1 h2) as b3.
  assert (q : (K + 1) * (eps / (K + 1)) = eps) by (cfield_paths; exact (Rlt_neq _ K1)).
  rewrite q in b3. linarith.
Qed.

(** A Lipschitz function is continuous: the bound holds everywhere with
    [K = |β|]. *)
Lemma continuity_pt_of_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (beta : R)
  (hlip : forall u v, Rabs (f u - f v) ≤ beta * Rabs (u - v)) (x0 : R)
  : continuity_pt f x0.
Proof.
  refine (continuity_pt_of_near_lipschitz f x0 (Rabs beta) (Rabs_pos beta) _).
  intros x _. refine (Rle_trans _ _ _ (hlip x x0) _).
  apply Rmult_le_compat_r; [exact (Rabs_pos _) | exact (Rle_abs beta)].
Qed.

Example continuity_pt_of_lipschitz_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (x0 : R) : continuity_pt (fun x => x) x0.
Proof.
  refine (continuity_pt_of_lipschitz (fun x => x) 1 _ x0).
  intros u v. exact (Rle_rewrite_r (Rmult_1_l _)^ (Rle_refl _)).
Qed.
