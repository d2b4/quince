(** Reciprocals and quotients: a limit [l ≠ 0] of [g] gives the limit
    [/ l] of [/ g], and a derivative [m] of [g] at [x] with [g x ≠ 0]
    gives the derivative [- m / (g x)²] of [/ g] there; the quotient
    rule follows by the product rule. The difference quotient of [/ g]
    is [- ((g (x + h) - g x) / h) * (/ g (x + h) * / g x)] only where
    [g (x + h) ≠ 0], so the limits are taken up to agreement on a
    punctured neighbourhood.

    Original; textbook statements, Rocq Stdlib [Ranalysis1]
    ([derivable_pt_lim_inv], [derivable_pt_lim_div]) for the names. No
    [ExcludedMiddle].

    Contents:
    1. Limits up to agreement near the point
    2. The reciprocal of a limit
    3. Derivatives of reciprocals and quotients

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, MinMax; Analysis Sequences, FunctionLimits, Continuity,
    Derivatives; Numbers Linarith; Hierarchy Operations, Notations, OrderedRing;
    HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives.
Local Open Scope hierarchy_scope.

(** * 1. Limits up to agreement near the point *)

Lemma limit_near_ext (f g : R -> R) (x0 l : R) (h : near x0 (fun x => f x = g x))
  : limit_pt f x0 l -> limit_pt g x0 l.
Proof.
  intros Hf eps he. refine (near_mono _ _ _ (fun x H => _) (near_and _ _ _ h (Hf eps he))).
  destruct H as [e H]. exact (transport (fun w => Rdist w l < eps) e H).
Qed.

(** * 2. The reciprocal of a limit *)

(** A path disequality as the [Req] side condition [field] asks for. *)
Lemma neq_not_Req (x y : R) : x <> y -> Logic.not (Req x y).
Proof. intros h q. exact (Empty_False (h (Req_paths _ _ q))). Qed.

Lemma Rdist_inv_mult (u v : R) (hu : u <> 0) (hv : v <> 0)
  : Rdist (/ u) (/ v) * (Rabs u * Rabs v) = Rdist u v.
Proof.
  unfold Rdist. rewrite <- !Rabs_mult, (Rabs_minus_sym u v). apply ap. field_paths.
  exact (Logic.conj (neq_not_Req _ _ hv) (neq_not_Req _ _ hu)).
Qed.

(** Near a nonzero limit [l], [g] stays above [|l| / 2] in absolute
    value. *)
Lemma limit_abs_lower (g : R -> R) (x0 l : R) (hl : l <> 0)
  : limit_pt g x0 l -> near x0 (fun x => Rabs l / 2 < Rabs (g x)).
Proof.
  intro Hg. pose proof (Rabs_pos_lt l hl) as hm.
  assert (p : 0 < Rabs l / 2) by linarith.
  refine (near_mono _ _ _ (fun x H => _) (Hg _ p)).
  pose proof (Rabs_triang_inv l (g x)). unfold Rdist in H. rewrite Rabs_minus_sym in H. linarith.
Qed.

Lemma limit_inv (g : R -> R) (x0 l : R) (hl : l <> 0)
  : limit_pt g x0 l -> limit_pt (fun x => / g x) x0 (/ l).
Proof.
  intros Hg eps he.
  pose proof (Rabs_pos_lt l hl) as hm.
  pose proof (Rmult_lt_0_compat _ _ he (Rmult_lt_0_compat _ _ hm hm)) as q.
  assert (p : 0 < eps * (Rabs l * Rabs l) / 2) by linarith.
  refine (near_mono _ _ _ (fun x H => _) (near_and _ _ _ (limit_abs_lower g x0 l hl Hg) (Hg _ p))).
  destruct H as [hb H].
  assert (hgx : g x <> 0) by (intro e; rewrite e, Rabs_R0 in hb; linarith).
  pose proof (Rmult_le_compat_l _ _ _ (Rdist_pos (/ g x) (/ l))
                (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hm) (Rlt_le_incl _ _ hb))) as k.
  rewrite (Rdist_inv_mult _ _ hgx hl) in k.
  refine (Rmult_lt_reg_l (Rabs l / 2 * Rabs l) _ _ (Rmult_lt_0_compat _ _ (Rhalf_pos _ hm) hm) _).
  assert (e : Rabs l / 2 * Rabs l * eps = eps * (Rabs l * Rabs l) / 2) by ring_paths.
  rewrite e, (Rmult_comm (Rabs l / 2 * Rabs l)). linarith.
Qed.

(** * 3. Derivatives of reciprocals and quotients *)

Lemma near_punctured (x0 : R) : near x0 (fun x => x <> x0).
Proof. apply tr. exists 1. exact (Rlt_0_1, fun x n _ => n). Qed.

Lemma continuity_pt_inv (g : R -> R) (x0 : R) (hx : g x0 <> 0)
  : continuity_pt g x0 -> continuity_pt (fun x => / g x) x0.
Proof. exact (limit_inv g x0 (g x0) hx). Qed.

(** The difference quotient of [/ g] is [- ((g (x + h) - g x) / h)]
    times [/ g (x + h) * / g x] wherever [g (x + h) ≠ 0], which holds
    near [h = 0] since [g (x + h)] tends to [g x ≠ 0]. *)
Lemma derivable_pt_lim_inv (g : R -> R) (x m : R) (hx : g x <> 0)
  : derivable_pt_lim g x m -> derivable_pt_lim (fun y => / g y) x (- m / (g x * g x)).
Proof.
  intro Hg. pose proof (derivable_limit_shift g x m Hg) as Hs.
  refine (limit_value _ _ (- m * (/ g x * / g x)) _ _ _).
  { field_paths. exact (neq_not_Req _ _ hx). }
  refine (limit_near_ext (fun h => - ((g (x + h) - g x) / h) * (/ g (x + h) * / g x)) _ 0 _ _
            (limit_mult _ _ 0 _ _ (limit_opp _ 0 m Hg)
               (limit_mult _ _ 0 _ _ (limit_inv _ 0 _ hx Hs) (limit_const _ 0)))).
  refine (near_mono _ _ _ (fun h H => _)
            (near_and _ _ _ (near_punctured 0) (limit_abs_lower _ 0 _ hx Hs))).
  destruct H as [n hb].
  assert (hgh : g (x + h) <> 0)
    by (intro e; rewrite e, Rabs_R0 in hb; pose proof (Rabs_pos_lt _ hx); linarith).
  field_paths.
  exact (Logic.conj (neq_not_Req _ _ n) (Logic.conj (neq_not_Req _ _ hx) (neq_not_Req _ _ hgh))).
Qed.

(** The quotient rule, by the product rule with [/ g]. *)
Lemma derivable_pt_lim_div (f g : R -> R) (x l m : R) (hx : g x <> 0)
  : derivable_pt_lim f x l -> derivable_pt_lim g x m
    -> derivable_pt_lim (fun y => f y / g y) x ((l * g x - f x * m) / (g x * g x)).
Proof.
  intros Hf Hg.
  refine (limit_value _ _ _ _ _ (derivable_pt_lim_mult f (fun y => / g y) x _ _ Hf
                                   (derivable_pt_lim_inv g x m hx Hg))).
  field_paths. exact (neq_not_Req _ _ hx).
Qed.

(** The derivative of [/ y] at [2] is [- 1 / 4]. *)
Example derivable_pt_lim_inv_2 : derivable_pt_lim (fun y => / y) 2 (- (1 : R) / (2 * 2))
  := derivable_pt_lim_inv (fun y => y) 2 1 (fun e => Rlt_irrefl 0 (transport (Rlt 0) e Rlt_0_2))
       (derivable_pt_lim_id 2).
