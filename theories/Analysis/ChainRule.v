(** The chain rule and the derivative of powers. A limit passes through
    a function continuous at the limit ([limit_comp_cont]). The
    Caratheodory slope of [g] at [y] is the difference quotient off 0
    and the derivative at 0, chosen by decidable paths in [R]; it is
    continuous at 0 exactly when [g] has that derivative, and it
    factors the difference quotient of a composite, which gives the
    chain rule. Powers follow from products by induction. Precomposing
    with an affine map [t ↦ a + t d] multiplies the derivative by [d]
    ([derivable_pt_lim_affine]); a translate and the reflection are its
    cases.

    Original. The statements follow Rocq Stdlib's Ranalysis1.v and
    Ranalysis2.v in name ([derivable_pt_lim_comp],
    [derivable_pt_lim_pow]); the Caratheodory form of the proof is the
    textbook one, not Stdlib's; nothing is copied.

    Contents:
    1. Limits through a continuous function
    2. The Caratheodory slope
    3. The chain rule
    4. Powers
    5. Affine substitutions

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Pow.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives.
Local Open Scope hierarchy_scope.

(** * 1. Limits through a continuous function *)

Lemma limit_comp_cont `{lem : ExcludedMiddle} `{ua : Univalence} (k phi : R -> R) (x0 y0 : R)
  : limit_pt k x0 y0 -> continuity_pt phi y0 -> limit_pt (fun x => phi (k x)) x0 (phi y0).
Proof.
  intros Hk Hphi eps Heps.
  refine (Trunc_rec _ (continuity_pt_full phi y0 Hphi eps Heps)). intros [d [Hd H]].
  exact (near_mono _ _ _ (fun x Hx => H (k x) Hx) (Hk d Hd)).
Qed.

(** * 2. The Caratheodory slope *)

Definition slope `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (y l k : R) : R
  := match R_decidable_paths k 0 with
     | inl _ => l
     | inr _ => (g (y + k) - g y) / k
     end.

Lemma slope_0 `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (y l : R) : slope g y l 0 = l.
Proof.
  unfold slope. destruct (R_decidable_paths 0 0) as [_ | n]; [reflexivity |].
  exact (Empty_rec (n idpath)).
Qed.

Lemma slope_off `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (y l k : R) : k <> 0 -> slope g y l k = (g (y + k) - g y) / k.
Proof.
  intro n. unfold slope. destruct (R_decidable_paths k 0) as [e | _]; [| reflexivity].
  exact (Empty_rec (n e)).
Qed.

Example slope_example `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) : slope g 0 1 0 = 1 := slope_0 g 0 1.

Lemma slope_continuous `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (y l : R)
  : derivable_pt_lim g y l -> continuity_pt (slope g y l) 0.
Proof.
  intro Hg. unfold continuity_pt. rewrite slope_0.
  exact (limit_ext_off _ _ 0 l (fun k n => (slope_off g y l k n)^) Hg).
Qed.

(** The difference quotient of [g] after [f] factors through the slope. *)
Lemma slope_factor `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x l h : R)
  : (g (f (x + h)) - g (f x)) / h
    = slope g (f x) l (f (x + h) - f x) * ((f (x + h) - f x) / h).
Proof.
  unfold slope. destruct (R_decidable_paths (f (x + h) - f x) 0) as [e | n].
  - assert (p : f (x + h) = f x).
    { transitivity ((f (x + h) - f x) + f x); [cring_paths |]. rewrite e. cring_paths. }
    rewrite e, p. cring_paths.
  - assert (p : f x + (f (x + h) - f x) = f (x + h)) by cring_paths.
    rewrite p.
    transitivity ((g (f (x + h)) - g (f x)) / h * ((f (x + h) - f x) / (f (x + h) - f x)));
      [rewrite (Rinv_l _ n); cring_paths | cring_paths].
Qed.

(** * 3. The chain rule *)

Lemma derivable_pt_lim_comp `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x l m : R)
  : derivable_pt_lim f x l -> derivable_pt_lim g (f x) m
    -> derivable_pt_lim (fun y => g (f y)) x (m * l).
Proof.
  intros Hf Hg.
  assert (Hk : limit_pt (fun h => f (x + h) - f x) 0 0).
  { refine (limit_value _ _ (f x - f x) _ _ _); [cring_paths |].
    exact (limit_minus _ _ 0 _ _ (derivable_limit_shift f x l Hf) (limit_const (f x) 0)). }
  pose proof (limit_comp_cont _ _ 0 0 Hk (slope_continuous g (f x) m Hg)) as Hs.
  rewrite slope_0 in Hs.
  exact (limit_ext _ _ 0 _ (fun h => (slope_factor f g x m h)^) (limit_mult _ _ 0 m l Hs Hf)).
Qed.

(** * 4. Powers *)

Lemma derivable_pt_lim_pow `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (n : nat)
  : derivable_pt_lim (fun y => pow y (S n)) x (INR (S n) * pow x n).
Proof.
  induction n as [| n IH].
  - refine (limit_value _ _ 1 _ _ _).
    { rewrite pow_0. change (INR 1) with (1 + 0 : R). cring_paths. }
    exact (derivable_pt_lim_ext (fun y => y) _ x 1 (fun y => (pow_1 y)^) (derivable_pt_lim_id x)).
  - refine (limit_value _ _ (1 * pow x (S n) + x * (INR (S n) * pow x n)) _ _ _).
    { rewrite (pow_S x n). change (INR (S (S n))) with (1 + INR (S n)). cring_paths. }
    exact (derivable_pt_lim_ext (fun y => y * pow y (S n)) _ x _ (fun y => (pow_S y (S n))^)
             (derivable_pt_lim_mult _ _ x 1 _ (derivable_pt_lim_id x) IH)).
Qed.

(** * 5. Affine substitutions *)

Lemma derivable_pt_lim_affine `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a d x l : R)
  : derivable_pt_lim f (a + x * d) l -> derivable_pt_lim (fun t => f (a + t * d)) x (l * d).
Proof.
  intro hf. refine (derivable_pt_lim_comp (fun t => a + t * d) f x d l _ hf).
  refine (limit_value _ _ _ _ _ (derivable_pt_lim_plus _ _ x _ _ (derivable_pt_lim_const a x)
            (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_const d x)))).
  cring_paths.
Qed.

Lemma derivable_pt_lim_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a x l : R)
  : derivable_pt_lim f (a + x) l -> derivable_pt_lim (fun t => f (a + t)) x l.
Proof.
  intro hf.
  refine (derivable_pt_lim_ext (fun t => f (a + t * 1)) _ x _ (fun t => ap (fun z => f (a + z)) (Rmult_1_r t))
            (limit_value _ _ _ _ (Rmult_1_r l) (derivable_pt_lim_affine f a 1 x l _))).
  exact (transport (fun z => derivable_pt_lim f (a + z) l) (Rmult_1_r x)^ hf).
Qed.

Lemma derivable_pt_lim_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : derivable_pt_lim f (- x) l -> derivable_pt_lim (fun t => f (- t)) x (- l).
Proof.
  intro hf.
  refine (derivable_pt_lim_ext (fun t => f (0 + t * - (1))) _ x _ (fun t => ap f _)
            (limit_value _ _ _ _ _ (derivable_pt_lim_affine f 0 (- (1)) x l _))); [cring_paths | cring_paths |].
  refine (transport (fun z => derivable_pt_lim f z l) _ hf). cring_paths.
Qed.

Example derivable_pt_lim_affine_id `{lem : ExcludedMiddle} `{ua : Univalence} (a d x : R)
  : derivable_pt_lim (fun t => a + t * d) x (1 * d)
  := derivable_pt_lim_affine (fun y => y) a d x 1 (derivable_pt_lim_id _).
