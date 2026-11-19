(** Derivatives of real functions at a point: [derivable_pt_lim f x l]
    holds when the difference quotient (f (x + h) - f x) / h tends to
    [l] as [h] tends to 0. The derivative is unique and respects
    pointwise equality, and maps equal near the point have the same
    derivatives there; constants, the identity, sums, opposites,
    differences and scalar multiples have their derivatives; a
    function with a derivative at [x] is continuous there; products
    obey Leibniz's rule. An error bound quadratic in the increment
    gives the derivative ([derivable_pt_lim_quadratic]).

    Original. The statements follow Rocq Stdlib's Ranalysis1.v and
    Rderiv.v in name ([derivable_pt_lim], [uniqueness_limite],
    [derivable_pt_lim_const], [derivable_pt_lim_id],
    [derivable_pt_lim_plus], [derivable_pt_lim_opp],
    [derivable_pt_lim_minus], [derivable_pt_lim_scal],
    [derivable_continuous_pt], [derivable_pt_lim_mult]); nothing is
    copied, the proofs are written against Analysis/FunctionLimits.

    Contents:
    1. Limits that agree off the point, or near it
    2. [derivable_pt_lim]; extensionality, local agreement and uniqueness
    3. Constants, identity, sums, opposites, differences, scalars
    4. Continuity and products
    5. Derivatives from a quadratic error bound

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import LimitAlgebra FunctionLimits Continuity.
Local Open Scope hierarchy_scope.

(** * 1. Limits that agree off the point, or near it *)

Lemma limit_ext_off `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x0 l : R) (h : forall x, x <> x0 -> f x = g x)
  : limit_pt f x0 l -> limit_pt g x0 l.
Proof.
  intros Hf eps Heps. refine (Trunc_rec _ (Hf eps Heps)). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun x n Hx => _).
  exact (Rlt_rewrite_l (ap (fun w => Rdist w l) (h x n)) (H x n Hx)).
Qed.

(** Limits up to agreement on a punctured neighbourhood. *)
Lemma limit_near_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x0 l : R) (h : near x0 (fun x => f x = g x))
  : limit_pt f x0 l -> limit_pt g x0 l.
Proof.
  intros Hf eps he. refine (near_mono _ _ _ (fun x H => _) (near_and _ _ _ h (Hf eps he))).
  destruct H as [e H]. exact (transport (fun w => Rdist w l < eps) e H).
Qed.

Lemma limit_value `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x0 l m : R) : l = m -> limit_pt f x0 l -> limit_pt f x0 m.
Proof. intro p. exact (transport (limit_pt f x0) p). Qed.

(** * 2. [derivable_pt_lim]; extensionality, local agreement and uniqueness *)

Definition derivable_pt_lim `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R) : Type
  := limit_pt (fun h => (f (x + h) - f x) / h) 0 l.

Lemma derivable_pt_lim_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x l : R) (h : forall y, f y = g y)
  : derivable_pt_lim f x l -> derivable_pt_lim g x l.
Proof.
  apply limit_ext. intro k. rewrite (h (x + k)), (h x). reflexivity.
Qed.

Lemma uniqueness_limite `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l m : R)
  : derivable_pt_lim f x l -> derivable_pt_lim f x m -> l = m.
Proof. exact (single_limit _ 0 l m). Qed.

(** Moving a punctured neighbourhood of [x] to one of [0]. *)
Lemma near_shift `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (P : R -> Type) : near x P -> near 0 (fun k => P (x + k)).
Proof.
  intro HP. refine (Trunc_rec _ HP). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun k n Hk => H (x + k) _ _).
  - intro e. apply n. refine (_ @ ap (fun w => w - x) e @ _); cring_paths.
  - refine (Rlt_rewrite_l _ Hk). unfold Rdist. apply ap. cring_paths.
Qed.

(** Maps equal near [x], and at [x], have the same derivatives there. *)
Lemma derivable_pt_lim_near `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x l : R) (hx : f x = g x)
    (h : near x (fun y => f y = g y))
  : derivable_pt_lim f x l -> derivable_pt_lim g x l.
Proof.
  apply limit_near_ext. refine (near_mono _ _ _ (fun k e => _) (near_shift x _ h)).
  cbn in e. rewrite e, hx. reflexivity.
Qed.

(** A property on a ball around [x] holds near [x]. *)
Lemma near_of_ball `{lem : ExcludedMiddle} `{ua : Univalence} (x d : R) (pd : 0 < d) (P : R -> Type)
  (h : forall y, Rdist y x < d -> P y) : near x P.
Proof. apply tr. exists d. exact (pd, fun y _ hy => h y hy). Qed.

(** Maps equal on a ball around [x] have the same derivatives there. *)
Lemma derivable_pt_lim_local `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x l d : R) (pd : 0 < d)
  (h : forall y, Rdist y x < d -> f y = g y)
  : derivable_pt_lim f x l -> derivable_pt_lim g x l.
Proof.
  refine (derivable_pt_lim_near f g x l (h x _) (near_of_ball x d pd _ h)).
  exact (Rlt_rewrite_l (Rdist_eq x)^ pd).
Qed.

(** * 3. Constants, identity, sums, opposites, differences, scalars *)

Lemma derivable_pt_lim_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c x : R) : derivable_pt_lim (fun _ => c) x 0.
Proof. refine (limit_ext _ _ 0 0 (fun h => _) (limit_const 0 0)). cring_paths. Qed.

Example derivable_pt_lim_const_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : derivable_pt_lim (fun _ => 1) 0 0
  := derivable_pt_lim_const 1 0.

Lemma derivable_pt_lim_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : derivable_pt_lim (fun y => y) x 1.
Proof.
  refine (limit_ext_off (fun _ => 1) _ 0 1 (fun h n => _) (limit_const 1 0)).
  refine ((Rinv_l h n)^ @ _). cring_paths.
Qed.

Lemma derivable_pt_lim_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x l m : R)
  : derivable_pt_lim f x l -> derivable_pt_lim g x m
    -> derivable_pt_lim (fun y => f y + g y) x (l + m).
Proof.
  intros Hf Hg. refine (limit_ext _ _ 0 _ (fun h => _) (limit_plus _ _ 0 l m Hf Hg)).
  cring_paths.
Qed.

Lemma derivable_pt_lim_opp `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : derivable_pt_lim f x l -> derivable_pt_lim (fun y => - f y) x (- l).
Proof.
  intro Hf. refine (limit_ext _ _ 0 _ (fun h => _) (limit_opp _ 0 l Hf)). cring_paths.
Qed.

Lemma derivable_pt_lim_minus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x l m : R)
  : derivable_pt_lim f x l -> derivable_pt_lim g x m
    -> derivable_pt_lim (fun y => f y - g y) x (l - m).
Proof.
  intros Hf Hg. refine (limit_ext _ _ 0 _ (fun h => _) (limit_minus _ _ 0 l m Hf Hg)).
  cring_paths.
Qed.

Lemma derivable_pt_lim_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) (f : R -> R) (x l : R)
  : derivable_pt_lim f x l -> derivable_pt_lim (fun y => c * f y) x (c * l).
Proof.
  intro Hf. refine (limit_ext _ _ 0 _ (fun h => _) (limit_scal c _ 0 l Hf)). cring_paths.
Qed.

(** * 4. Continuity and products *)

(** f (x + h) tends to f x as h tends to 0. *)
Lemma derivable_limit_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : derivable_pt_lim f x l -> limit_pt (fun h => f (x + h)) 0 (f x).
Proof.
  intro Hf.
  refine (limit_value _ _ (f x + 0 * l) _ _ _); [cring_paths |].
  refine (limit_ext_off (fun h => f x + h * ((f (x + h) - f x) / h)) _ 0 _ (fun h n => _)
            (limit_plus _ _ 0 _ _ (limit_const (f x) 0) (limit_mult _ _ 0 0 l (limit_id 0) Hf))).
  transitivity (f x + (f (x + h) - f x) * (h / h)); [cring_paths |].
  rewrite (Rinv_l h n). cring_paths.
Qed.

(** Moving the point of a limit. *)
Lemma limit_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : limit_pt (fun h => f (x + h)) 0 l -> limit_pt f x l.
Proof.
  intros Hf eps Heps. refine (Trunc_rec _ (Hf eps Heps)). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun y n Hy => _).
  assert (p : x + (y - x) = y) by cring_paths.
  refine (Rlt_rewrite_l (ap (fun w => Rdist (f w) l) p) (H (y - x) _ _)).
  - intro e. apply n. refine (p^ @ _). rewrite e. cring_paths.
  - refine (Rlt_rewrite_l _ Hy). unfold Rdist. apply ap. cring_paths.
Qed.

Lemma derivable_continuous_pt `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : derivable_pt_lim f x l -> continuity_pt f x.
Proof. intro Hf. exact (limit_shift f x (f x) (derivable_limit_shift f x l Hf)). Qed.

Lemma derivable_pt_lim_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x l m : R)
  : derivable_pt_lim f x l -> derivable_pt_lim g x m
    -> derivable_pt_lim (fun y => f y * g y) x (l * g x + f x * m).
Proof.
  intros Hf Hg.
  refine (limit_ext (fun h => (f (x + h) - f x) / h * g (x + h) + f x * ((g (x + h) - g x) / h))
            _ 0 _ (fun h => _)
            (limit_plus _ _ 0 _ _ (limit_mult _ _ 0 _ _ Hf (derivable_limit_shift g x m Hg))
               (limit_scal (f x) _ 0 m Hg))).
  cring_paths.
Qed.

(** * 5. Derivatives from a quadratic error bound *)

(** |q - l| |k| is the error of the linear approximation, for q the
    difference quotient at the increment k. *)
Lemma quotient_error `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x l k : R) (n : k <> 0)
  : Rabs ((f (x + k) - f x) / k - l) * Rabs k = Rabs (f (x + k) - f x - l * k).
Proof.
  refine ((Rabs_mult _ _)^ @ ap Rabs _).
  transitivity ((f (x + k) - f x) * (k / k) - l * k); [cring_paths |].
  rewrite (Rinv_l k n). cring_paths.
Qed.

Lemma derivable_pt_lim_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x l r K : R) (hr : 0 < r) (hK : 0 ≤ K)
  (h : forall k, k <> 0 -> Rabs k < r -> Rabs (f (x + k) - f x - l * k) ≤ K * (k * k))
  : derivable_pt_lim f x l.
Proof.
  intros eps Heps.
  pose proof (Rlt_plus_pos K 1 Rlt_0_1) as HK1.
  pose proof (Rle_lt_trans _ _ _ hK HK1) as HK1'.
  apply tr. exists (Rmin r (eps / (K + 1))).
  refine (Rmin_pos _ _ hr (Rdiv_pos _ _ Heps HK1'), fun k n Hk => _).
  pose proof (Rlt_rewrite_l (Rdist_0_r k) Hk) as Hk'.
  assert (Hq : Rabs ((f (x + k) - f x) / k - l) ≤ K * Rabs k).
  { refine (Rmult_le_reg_r _ _ _ (Rabs_pos_lt k n) _).
    refine (Rle_rewrite_l (quotient_error f x l k n)^ _).
    refine (Rle_rewrite_r _ (h k n (Rlt_le_trans _ _ _ Hk' (Rmin_l _ _)))).
    transitivity (K * (Rabs k * Rabs k)); [| cring_paths].
    rewrite <- (Rabs_mult k k), (Rabs_pos_eq _ (Rle_0_sqr k)). reflexivity. }
  exact (Rle_lt_trans _ _ _ Hq (Rmult_bound_lt _ _ _ _ HK1' (Rlt_le_incl _ _ HK1) (Rabs_pos k)
           (Rlt_le_trans _ _ _ Hk' (Rmin_r _ _)))).
Qed.

Example derivable_pt_lim_quadratic_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : derivable_pt_lim (fun y => y) x 1.
Proof.
  refine (derivable_pt_lim_quadratic _ x 1 1 0 Rlt_0_1 (Rle_refl 0) (fun k _ _ => _)).
  right. refine (ap Rabs _ @ Rabs_R0 @ _); cring_paths.
Qed.
