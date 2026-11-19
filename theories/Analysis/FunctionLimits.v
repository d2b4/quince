(** Limits of real functions at a point: [near x0 P] holds when, merely,
    some positive [d] makes [P] true at every point other than [x0]
    within distance [d] of it; [limit_pt f x0 l] holds when every
    positive [eps] has [f] within [eps] of [l] near [x0]. Constants and
    the identity have limits, limits respect sums, opposites,
    differences, scalars and products, and a limit is unique.

    Original. The statements follow Rocq Stdlib's Rlimit.v
    ([limit1_in] over the domain of points other than [x0], [limit_plus],
    [limit_Ropp], [limit_minus], [limit_mul], [single_limit]) with the
    truncated existential in place of Stdlib's [exists]; nothing is
    copied, the proofs are written against Reals/ and follow
    Analysis/LimitAlgebra.

    Contents:
    1. Punctured neighbourhoods
    2. [limit_pt]; constants and the identity
    3. Sums, opposites, differences, scalars
    4. Local bounds and products
    5. Uniqueness of the limit

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import Sequences LimitAlgebra.
Local Open Scope hierarchy_scope.

(** * 1. Punctured neighbourhoods *)

Definition near `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R) (P : R -> Type) : Type
  := merely {d : R & ((0 < d) * (forall x, x <> x0 -> Rdist x x0 < d -> P x))%type}.

Lemma near_true `{lem : ExcludedMiddle} `{ua : Univalence}
  (x0 : R) (P : R -> Type) : (forall x, P x) -> near x0 P.
Proof. intro h. apply tr. exists 1. exact (Rlt_0_1, fun x _ _ => h x). Qed.

Lemma near_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (x0 : R) (P Q : R -> Type) : (forall x, P x -> Q x) -> near x0 P -> near x0 Q.
Proof.
  intros h HP. refine (Trunc_rec _ HP). intros [d [Hd HdP]].
  apply tr. exists d. exact (Hd, fun x n Hx => h x (HdP x n Hx)).
Qed.

Lemma near_and `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R) (P Q : R -> Type)
  : near x0 P -> near x0 Q -> near x0 (fun x => P x * Q x)%type.
Proof.
  intros HP HQ.
  refine (Trunc_rec _ HP). intros [d1 [Hd1 H1]].
  refine (Trunc_rec _ HQ). intros [d2 [Hd2 H2]].
  apply tr. exists (Rmin d1 d2). refine (Rmin_pos _ _ Hd1 Hd2, fun x n Hx => (_, _)).
  - exact (H1 x n (Rlt_le_trans _ _ _ Hx (Rmin_l d1 d2))).
  - exact (H2 x n (Rlt_le_trans _ _ _ Hx (Rmin_r d1 d2))).
Qed.

(** * 2. [limit_pt]; constants and the identity *)

Definition limit_pt `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x0 l : R) : Type
  := forall eps : R, 0 < eps -> near x0 (fun x => Rdist (f x) l < eps).

Global Instance ishprop_limit_pt `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (f : R -> R) (x0 l : R) : IsHProp (limit_pt f x0 l).
Proof. unfold limit_pt, near. exact _. Qed.

Lemma limit_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c x0 : R) : limit_pt (fun _ => c) x0 c.
Proof.
  intros eps Heps. apply near_true. intros _. exact (Rlt_rewrite_l (Rdist_eq c)^ Heps).
Qed.

Lemma limit_id `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R) : limit_pt (fun x => x) x0 x0.
Proof. intros eps Heps. apply tr. exists eps. exact (Heps, fun x _ Hx => Hx). Qed.

Example limit_id_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : limit_pt (fun x => x) 0 0 := limit_id 0.

Lemma limit_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x0 l : R) (h : forall x, f x = g x)
  : limit_pt f x0 l -> limit_pt g x0 l.
Proof.
  intros Hf eps Heps. refine (near_mono _ _ _ (fun x Hx => _) (Hf eps Heps)).
  exact (Rlt_rewrite_l (ap (fun w => Rdist w l) (h x)) Hx).
Qed.

(** * 3. Sums, opposites, differences, scalars *)

Lemma limit_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 l m : R)
  : limit_pt f x0 l -> limit_pt g x0 m -> limit_pt (fun x => f x + g x) x0 (l + m).
Proof.
  intros Hf Hg eps Heps.
  refine (near_mono _ _ _ (fun x H => _)
            (near_and _ _ _ (Hf (eps / 2) (Rhalf_pos eps Heps)) (Hg (eps / 2) (Rhalf_pos eps Heps)))).
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  exact (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ (fst H) (snd H))).
Qed.

Lemma limit_opp `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x0 l : R) : limit_pt f x0 l -> limit_pt (fun x => - f x) x0 (- l).
Proof.
  intros Hf eps Heps. refine (near_mono _ _ _ (fun x H => _) (Hf eps Heps)).
  exact (Rlt_rewrite_l (Rdist_opp (f x) l)^ H).
Qed.

Lemma limit_minus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 l m : R)
  : limit_pt f x0 l -> limit_pt g x0 m -> limit_pt (fun x => f x - g x) x0 (l - m).
Proof. intros Hf Hg. exact (limit_plus f (fun x => - g x) x0 l (- m) Hf (limit_opp g x0 m Hg)). Qed.

Lemma limit_scal `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (f : R -> R) (x0 l : R)
  : limit_pt f x0 l -> limit_pt (fun x => c * f x) x0 (c * l).
Proof.
  intros Hf eps Heps.
  refine (near_mono _ _ _ (fun x H => _)
            (Hf (eps / (Rabs c + 1)) (Rdiv_pos _ _ Heps (Rabs_plus_1_pos c)))).
  refine (Rlt_rewrite_l (Rdist_mult_l c (f x) l)^ _).
  exact (Rmult_bound_lt _ _ _ _ (Rabs_plus_1_pos c) (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1))
           (Rdist_pos _ _) H).
Qed.

(** * 4. Local bounds and products *)

Lemma limit_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x0 l : R)
  : limit_pt f x0 l -> near x0 (fun x => Rabs (f x) ≤ Rabs l + 1).
Proof.
  intro Hf. refine (near_mono _ _ _ (fun x H => _) (Hf 1 Rlt_0_1)).
  apply Rlt_le_incl.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (Rabs l)
            (Rle_lt_trans _ _ _ (Rabs_triang_inv (f x) l) H)))); cring_paths.
Qed.

Lemma limit_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x0 l m : R)
  : limit_pt f x0 l -> limit_pt g x0 m -> limit_pt (fun x => f x * g x) x0 (l * m).
Proof.
  intros Hf Hg eps Heps.
  pose proof (Rabs_plus_1_pos l) as HM.
  pose proof (Rabs_plus_1_pos m) as HN.
  refine (near_mono _ _ _ (fun x H => _)
            (near_and _ _ _ (limit_bounded f x0 l Hf)
               (near_and _ _ _ (Hg (eps / 2 / (Rabs l + 1)) (Rdiv_pos _ _ (Rhalf_pos eps Heps) HM))
                  (Hf (eps / 2 / (Rabs m + 1)) (Rdiv_pos _ _ (Rhalf_pos eps Heps) HN))))).
  destruct H as [Hb [H1 H2]].
  refine (Rle_lt_trans _ _ _ (Rdist_mult_bound (f x) (g x) l m) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (Rmult_bound_lt _ _ _ _ HM Hb (Rdist_pos _ _) H1).
  - exact (Rmult_bound_lt _ _ _ _ HN (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1))
             (Rdist_pos _ _) H2).
Qed.

(** * 5. Uniqueness of the limit *)

(** Every punctured neighbourhood has a point. *)
Lemma near_point `{lem : ExcludedMiddle} `{ua : Univalence}
  (x0 : R) (P : R -> Type) : near x0 P -> merely {x : R & P x}.
Proof.
  intro HP. refine (Trunc_rec _ HP). intros [d [Hd H]].
  pose proof (Rhalf_pos d Hd) as Hd2.
  apply tr. exists (x0 + d / 2). refine (H _ _ _).
  - intro e. refine (Rlt_neq _ Hd2 _).
    transitivity (x0 + d / 2 - x0); [cring_paths |].
    rewrite e. cring_paths.
  - unfold Rdist.
    refine (Rlt_rewrite_l ((Rabs_pos_eq _ (Rlt_le_incl _ _ Hd2))^ @ ap Rabs _) _);
      [cring_paths |].
    refine (Rlt_rewrite_r (Rhalf_sum d) (Rlt_plus_pos _ _ Hd2)).
Qed.

Lemma single_limit `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x0 l m : R) : limit_pt f x0 l -> limit_pt f x0 m -> l = m.
Proof.
  intros Hl Hm. apply cond_eq. intros eps Heps.
  refine (Trunc_rec _ (near_point _ _ (near_and _ _ _ (Hl (eps / 2) (Rhalf_pos eps Heps))
                                                       (Hm (eps / 2) (Rhalf_pos eps Heps))))).
  intros [x [H1 H2]].
  refine (Rle_lt_trans _ _ _ (Rdist_tri l m (f x)) _).
  exact (Rlt_rewrite_r (Rhalf_sum eps)
           (Rplus_lt_compat _ _ _ _ (Rlt_rewrite_l (Rdist_sym _ _) H1) H2)).
Qed.
