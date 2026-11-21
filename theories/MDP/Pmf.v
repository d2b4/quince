(** Finitely supported probability mass functions on a type, as lists
    of weighted outcomes, and their monad. A mass function on [A] is a
    list of pairs [(w, a)] with non-negative weights summing to one; an
    outcome may appear more than once, and its mass is the sum of its
    weights. Return puts weight one on a single outcome; bind replaces
    each weighted outcome [(w, a)] by the outcomes of [f a] with weights
    scaled by [w]. Equality of mass functions is equality of their
    outcome lists, so the three monad laws hold as equations.

    Re-proved from FormalML CertRL/pmf_monad ([Pmf], [Pmf_ext],
    [Pmf_pure], [dist_bind_outcomes], [dist_bind_outcomes_cat],
    [list_fst_sum_const_mult], [dist_bind_sum1], [Pmf_bind],
    [Pmf_ret_of_bind], [Pmf_bind_of_ret], [Pmf_bind_of_bind]; the module
    names no author; IBM's FormalML project).
    Changes: weights are reals with a [for_all] non-negativity proof
    over the list rather than a list of [nonnegreal]s, so the laws are
    list equations up to ring identities; bind is defined on raw lists
    first; no ExtLib [Monad] instance.

    Contents:
    1. Weighted outcome lists
    2. Mass functions
    3. Bind on outcome lists
    4. Return, bind and the monad laws

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/pmf_monad (`Pmf`, `Pmf_ext`,
    `Pmf_pure`, `dist_bind_outcomes`, `dist_bind_outcomes_cat`,
    `list_fst_sum_const_mult`, `dist_bind_sum1`, `Pmf_bind`,
    `Pmf_ret_of_bind`, `Pmf_bind_of_ret`, `Pmf_bind_of_bind`, lines 1-300
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 909 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListTheory Notations ListPairs.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Inequalities.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Weighted outcome lists *)

Definition weight_sum {A : Type} (l : list (R * A)) : R := list_sum (list_map fst l).

Definition scale_outcome {A : Type} (c : R) (y : R * A) : R * A := (c * fst y, snd y).

Example weight_sum_two (a b : nat) : weight_sum ((1, a) :: (0, b) :: nil) = 1 + (0 + 0) := idpath.

Example scale_outcome_one (a : nat) : scale_outcome 0 (1, a) = (0 * 1, a) := idpath.

Lemma weight_sum_app `{ua : Univalence} {A : Type} (l l' : list (R * A))
  : weight_sum (l ++ l') = weight_sum l + weight_sum l'.
Proof.
  unfold weight_sum. rewrite list_map_app. pose proof R_plus_monoid. exact (fold_list_app _ _).
Qed.

Lemma weight_sum_scale `{ua : Univalence} {A : Type} (c : R) (l : list (R * A))
  : weight_sum (list_map (scale_outcome c) l) = c * weight_sum l.
Proof.
  unfold weight_sum. rewrite <- list_map_compose. exact (list_sum_map_mult_l c fst l).
Qed.

Definition nonneg_weight {A : Type} (y : R * A) : Type := 0 ≤ fst y.

Lemma scale_outcome_nonneg `{ua : Univalence} {A : Type} (c : R) (hc : 0 ≤ c) (l : list (R * A))
  : for_all nonneg_weight l -> for_all nonneg_weight (list_map (scale_outcome c) l).
Proof. apply for_all_list_map. intros y hy. exact (Rmult_le_pos _ _ hc hy). Qed.

(** * 2. Mass functions *)

Record Pmf (A : Type) := {
  pmf_outcomes : list (R * A) ;
  pmf_nonneg : for_all nonneg_weight pmf_outcomes ;
  pmf_sum : weight_sum pmf_outcomes = 1 }.

#[global] Arguments Build_Pmf {A} _ _ _.
#[global] Arguments pmf_outcomes {A} _.
#[global] Arguments pmf_nonneg {A} _.
#[global] Arguments pmf_sum {A} _.

Lemma path_pmf `{ua : Univalence}
  {A : Type} (p q : Pmf A) (e : pmf_outcomes p = pmf_outcomes q) : p = q.
Proof.
  destruct p as [l np sp], q as [l' nq sq]. cbn in e. destruct e.
  exact (ap011 (Build_Pmf l) (path_ishprop np nq) (path_ishprop sp sq)).
Qed.

(** * 3. Bind on outcome lists *)

Fixpoint bind_outcomes {A B : Type} (f : A -> list (R * B)) (l : list (R * A))
  : list (R * B)
  := match l with
     | nil => nil
     | y :: l' => list_map (scale_outcome (fst y)) (f (snd y)) ++ bind_outcomes f l'
     end.

Example bind_outcomes_two (a b : nat)
  : bind_outcomes (fun n => (1, S n) :: nil) ((1, a) :: (0, b) :: nil) = ((1 * 1, S a) :: (0 * 1, S b) :: nil)
  := idpath.

Lemma bind_outcomes_app {A B : Type} (f : A -> list (R * B)) (l l' : list (R * A))
  : bind_outcomes f (l ++ l') = bind_outcomes f l ++ bind_outcomes f l'.
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn. rewrite IH. apply app_assoc.
Qed.

Lemma weight_sum_bind `{ua : Univalence}
  {A B : Type} (f : A -> list (R * B)) (hf : forall a, weight_sum (f a) = 1)
  (l : list (R * A))
  : weight_sum (bind_outcomes f l) = weight_sum l.
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn [bind_outcomes]. rewrite weight_sum_app, weight_sum_scale, hf, IH. exact (ap (fun t => t + _) (Rmult_1_r _)).
Qed.

Lemma bind_outcomes_nonneg `{ua : Univalence} {A B : Type} (f : A -> list (R * B))
  (hf : forall a, for_all nonneg_weight (f a)) (l : list (R * A))
  : for_all nonneg_weight l -> for_all nonneg_weight (bind_outcomes f l).
Proof.
  induction l as [| y l IH]; [intros _; exact tt |].
  intros [hy hl]. exact (for_all_app _ _ _ (scale_outcome_nonneg _ hy _ (hf _)) (IH hl)).
Qed.

Lemma scale_outcome_scale `{ua : Univalence} {A : Type} (c d : R) (y : R * A)
  : scale_outcome c (scale_outcome d y) = scale_outcome (c * d) y.
Proof. exact (path_prod' (Rmult_assoc _ _ _) idpath). Qed.

Lemma list_map_scale_scale `{ua : Univalence} {A : Type} (c d : R) (l : list (R * A))
  : list_map (scale_outcome c) (list_map (scale_outcome d) l)
    = list_map (scale_outcome (c * d)) l.
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn. rewrite IH, scale_outcome_scale. reflexivity.
Qed.

Lemma bind_outcomes_scale `{ua : Univalence}
  {A B : Type} (f : A -> list (R * B)) (c : R) (l : list (R * A))
  : bind_outcomes f (list_map (scale_outcome c) l)
    = list_map (scale_outcome c) (bind_outcomes f l).
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn. rewrite IH, list_map_app, list_map_scale_scale. reflexivity.
Qed.

Lemma bind_outcomes_ret_l `{ua : Univalence} {A B : Type} (f : A -> list (R * B)) (a : A)
  : bind_outcomes f ((1, a) :: nil) = f a.
Proof.
  cbn. rewrite app_nil. apply list_map_id. intros y _.
  exact (path_prod' (Rmult_1_l _) idpath).
Qed.

Lemma bind_outcomes_ret_r `{ua : Univalence} {A : Type} (l : list (R * A))
  : bind_outcomes (fun a => (1, a) :: nil) l = l.
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn. rewrite IH. exact (ap (fun z => z :: l) (path_prod' (Rmult_1_r _) idpath)).
Qed.

Lemma bind_outcomes_assoc `{ua : Univalence}
  {A B C : Type} (f : A -> list (R * B)) (g : B -> list (R * C))
  (l : list (R * A))
  : bind_outcomes g (bind_outcomes f l) = bind_outcomes (fun a => bind_outcomes g (f a)) l.
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn. rewrite bind_outcomes_app, bind_outcomes_scale, IH. reflexivity.
Qed.

(** * 4. Return, bind and the monad laws *)

Definition pmf_ret `{ua : Univalence} {A : Type} (a : A) : Pmf A
  := Build_Pmf ((1, a) :: nil) (Rlt_le_incl _ _ Rlt_0_1, tt) (Rplus_0_r 1).

Definition pmf_bind `{ua : Univalence} {A B : Type} (p : Pmf A) (f : A -> Pmf B) : Pmf B
  := Build_Pmf (bind_outcomes (fun a => pmf_outcomes (f a)) (pmf_outcomes p))
       (bind_outcomes_nonneg _ (fun a => pmf_nonneg (f a)) _ (pmf_nonneg p))
       (weight_sum_bind _ (fun a => pmf_sum (f a)) _ @ pmf_sum p).

Example pmf_ret_outcomes `{ua : Univalence}
  (a : nat) : pmf_outcomes (pmf_ret a) = (1, a) :: nil := idpath.

Example pmf_bind_outcomes `{ua : Univalence} (a : nat)
  : pmf_outcomes (pmf_bind (pmf_ret a) (fun n => pmf_ret (S n))) = (1 * 1, S a) :: nil
  := idpath.

Theorem pmf_bind_ret_l `{ua : Univalence}
  {A B : Type} (a : A) (f : A -> Pmf B) : pmf_bind (pmf_ret a) f = f a.
Proof. apply path_pmf. exact (bind_outcomes_ret_l _ a). Qed.

Theorem pmf_bind_ret_r `{ua : Univalence} {A : Type} (p : Pmf A) : pmf_bind p pmf_ret = p.
Proof. apply path_pmf. exact (bind_outcomes_ret_r _). Qed.

Theorem pmf_bind_assoc `{ua : Univalence}
  {A B C : Type} (p : Pmf A) (f : A -> Pmf B) (g : B -> Pmf C)
  : pmf_bind (pmf_bind p f) g = pmf_bind p (fun a => pmf_bind (f a) g).
Proof. apply path_pmf. exact (bind_outcomes_assoc _ _ _). Qed.
