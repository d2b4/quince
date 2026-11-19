(** Paths in [C], given by a map [g] and its derivative [g'] on [[a, b]]: the
    derivative of a path by parts, C¹ on an interval, and piecewise C¹ along a
    list of break points. The chain rule along a path, [path_deriv_comp], is a
    holomorphic map after a path.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course
    in Complex Analysis, edition 1.6 (August 2025), section 4.1 (p. 60), read
    in the authors' PDF on the rendered page. A smooth path in the book has a
    nonzero derivative; nothing here needs that, so C¹ does not ask for it.

    Contents:
    1. The derivative of a path
    2. The chain rule along a path
    3. C¹ and piecewise C¹ paths

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  Field CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives ExtremeValue
  Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CIntegral.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The derivative of a path *)

Definition path_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> C) (t : R) (l : C) : Type
  := derivable_pt_lim (fun s => Re (g s)) t (Re l) * derivable_pt_lim (fun s => Im (g s)) t (Im l).

Example path_deriv_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (t : R) : path_deriv (fun _ => c) t 0
  := (derivable_pt_lim_const _ _, derivable_pt_lim_const _ _).

(** A path is continuous where it has a derivative, in the modulus of [C]. *)
Lemma path_continuous_near `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (t : R) (m : C) (hg : path_deriv g t m)
  (eps : R) (heps : 0 < eps) : near t (fun s => Cmod (g s - g t) < eps).
Proof.
  destruct hg as [hr hi].
  pose proof (Rhalf_pos eps heps) as P. pose proof (Rhalf_sum eps) as S.
  refine (near_mono _ _ _ (fun s H => _)
            (near_and _ _ _ (derivable_continuous_pt _ _ _ hr _ P)
               (derivable_continuous_pt _ _ _ hi _ P))).
  destruct H as [H1 H2]. cbn beta in H1, H2. unfold Rdist in H1, H2.
  refine (Rle_lt_trans _ _ _ (Cmod_le_parts _) _).
  change (Rabs (Re (g s) - Re (g t)) + Rabs (Im (g s) - Im (g t)) < eps).
  linarith.
Qed.

(** A map continuous at [g t], after a map tending to [g t]. *)
Lemma near_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (k : R -> C) (t : R) (z : C) (cf : C_continuous_at f z)
  (hk : forall d, 0 < d -> near t (fun s => Cmod (k s - z) < d))
  (eps : R) (heps : 0 < eps) : near t (fun s => Cmod (f (k s) - f z) < eps).
Proof.
  refine (Trunc_rec _ (cf eps heps)). intros [d [Hd H]].
  refine (near_mono _ _ _ (fun s Hs => _) (hk d Hd)). cbn beta in Hs.
  destruct (C_decpaths (k s) z) as [p | n].
  - rewrite p.
    assert (e : f z - f z = 0) by cring_paths.
    rewrite e, Cmod_0. exact heps.
  - exact (H (k s) n Hs).
Qed.

(** The two parts of a limit in the modulus of [C]. *)
Lemma limit_Re `{lem : ExcludedMiddle} `{ua : Univalence} (k : R -> C) (t : R) (L : C)
  (hk : forall eps, 0 < eps -> near t (fun s => Cmod (k s - L) < eps))
  : limit_pt (fun s => Re (k s)) t (Re L).
Proof.
  intros eps heps. refine (near_mono _ _ _ (fun s H => _) (hk eps heps)).
  exact (Rle_lt_trans _ _ _ (Rabs_Re_le (k s - L)) H).
Qed.

Lemma limit_Im `{lem : ExcludedMiddle} `{ua : Univalence} (k : R -> C) (t : R) (L : C)
  (hk : forall eps, 0 < eps -> near t (fun s => Cmod (k s - L) < eps))
  : limit_pt (fun s => Im (k s)) t (Im L).
Proof.
  intros eps heps. refine (near_mono _ _ _ (fun s H => _) (hk eps heps)).
  exact (Rle_lt_trans _ _ _ (Rabs_Im_le (k s - L)) H).
Qed.

(** * 2. The chain rule along a path *)

(** [F (g s) - F (g t)] is the slope of [F] from [g t] times [g s - g t], and
    the slope tends to [l]. *)
Lemma path_deriv_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : C -> C) (l : C) (g : R -> C) (t : R) (m : C)
  (hg : path_deriv g t m) (hF : C_derivable_pt_lim F (g t) l)
  : path_deriv (fun s => F (g s)) t (l * m).
Proof.
  assert (hS : forall eps, 0 < eps
               -> near 0 (fun h => Cmod (C_slope F (g t) l (g (t + h)) - l) < eps)).
  { intros eps heps. apply (near_shift t (fun s => Cmod (C_slope F (g t) l (g s) - l) < eps)).
    pose proof (near_comp _ g t (g t) (C_slope_continuous F (g t) l hF)
                  (path_continuous_near g t m hg) eps heps) as H.
    rewrite C_slope_at in H. exact H. }
  pose proof (limit_Re _ 0 l hS) as Sr. pose proof (limit_Im _ 0 l hS) as Si.
  destruct hg as [hr hi].
  assert (er : forall w, Re (F w) - Re (F (g t))
                 = Re (C_slope F (g t) l w) * (Re w - Re (g t))
                   - Im (C_slope F (g t) l w) * (Im w - Im (g t))).
  { intro w. pose proof (ap Re (C_slope_mult F (g t) l w)) as e. cbn in e. cbn.
    rewrite <- e. reflexivity. }
  assert (ei : forall w, Im (F w) - Im (F (g t))
                 = Re (C_slope F (g t) l w) * (Im w - Im (g t))
                   + Im (C_slope F (g t) l w) * (Re w - Re (g t))).
  { intro w. pose proof (ap Im (C_slope_mult F (g t) l w)) as e. cbn in e. cbn.
    rewrite <- e. reflexivity. }
  split.
  - assert (ev : Re (l * m) = Re l * Re m - Im l * Im m) by reflexivity.
    unfold derivable_pt_lim. rewrite ev.
    refine (limit_ext _ _ 0 _ (fun h => _)
              (limit_minus _ _ 0 _ _ (limit_mult _ _ 0 _ _ Sr hr) (limit_mult _ _ 0 _ _ Si hi))).
    cbn beta. rewrite (er (g (t + h))). cring_paths.
  - assert (ev : Im (l * m) = Re l * Im m + Im l * Re m) by reflexivity.
    unfold derivable_pt_lim. rewrite ev.
    refine (limit_ext _ _ 0 _ (fun h => _)
              (limit_plus _ _ 0 _ _ (limit_mult _ _ 0 _ _ Sr hi) (limit_mult _ _ 0 _ _ Si hr))).
    cbn beta. rewrite (ei (g (t + h))). cring_paths.
Qed.

(** * 3. C¹ and piecewise C¹ paths *)

Definition IsC1On `{lem : ExcludedMiddle} `{ua : Univalence} (g g' : R -> C) (a b : R) : Type
  := (forall t, a ≤ t -> t ≤ b -> path_deriv g t (g' t)) * C_continuous_on g' a b.

(** A piece agrees with a C¹ map on the closed interval, and with its
    derivative off the ends, so a piecewise [g'] may take any value at a break
    point. *)
Definition IsC1Piece `{lem : ExcludedMiddle} `{ua : Univalence} (g g' : R -> C) (a b : R) : Type
  := (a ≤ b) * merely {h : R -> C & {h' : R -> C & (IsC1On h h' a b
       * (forall t, a ≤ t -> t ≤ b -> g t = h t)
       * (forall t, a < t -> t < b -> g' t = h' t))%type}}.

(** Piecewise C¹ from [a] to [b], with the listed break points in order. *)
Fixpoint IsPiecewiseC1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (g g' : R -> C) (a : R) (ts : list R) (b : R) : Type :=
  match ts with
  | nil => IsC1Piece g g' a b
  | t :: ts' => IsC1Piece g g' a t * IsPiecewiseC1 g g' t ts' b
  end.

Lemma IsC1On_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (a b : R) : IsC1On (fun _ => c) (fun _ => 0) a b.
Proof.
  refine ((fun t _ _ => path_deriv_const c t), _).
  split; intros t _ _; apply continuity_pt_const.
Qed.

Lemma IsC1On_piece `{lem : ExcludedMiddle} `{ua : Univalence}
  (g g' : R -> C) (a b : R) (hab : a ≤ b) (h : IsC1On g g' a b)
  : IsC1Piece g g' a b.
Proof.
  refine (hab, tr (g; (g'; ((h, fun _ _ _ => idpath), fun _ _ _ => idpath)))).
Qed.

Example IsPiecewiseC1_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (a b : R) (hab : a ≤ b)
  : IsPiecewiseC1 (fun _ => c) (fun _ => 0) a (b :: nil) b.
Proof.
  exact (IsC1On_piece _ _ a b hab (IsC1On_const c a b),
         IsC1On_piece _ _ b b (Rle_refl b) (IsC1On_const c b b)).
Qed.

Lemma IsPiecewiseC1_le `{lem : ExcludedMiddle} `{ua : Univalence} (g g' : R -> C) (ts : list R)
  : forall a b, IsPiecewiseC1 g g' a ts b -> a ≤ b.
Proof.
  induction ts as [|t ts IH]; intros a b h.
  - exact (fst h).
  - exact (Rle_trans _ _ _ (fst (fst h)) (IH t b (snd h))).
Qed.
