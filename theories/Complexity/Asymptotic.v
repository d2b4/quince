(** Asymptotic notation on sequences of reals. For [f g : nat -> R],
    [big_o f g] says that eventually [|f n| ≤ c |g n|] for one constant
    [c]; [big_omega f g] is [big_o g f], [big_theta f g] is both, and
    [little_o f g] says that eventually [|f n| ≤ ε |g n|] for every [ε >
    0]. "Eventually" is section 12's filter
    [FilterConstructions.eventually]. Absolute values on both sides make
    [big_o] a preorder with no sign hypothesis on [f] or [g]. It is
    closed under constant multiples, sums, products and powers, the maximum of
    two absolute values is [Θ] of their sum, and composing on the inside
    with any [h : nat -> nat] that tends to infinity keeps a bound.

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 14.7, read in the
    rendered pages: Definition 14.7.9 ([f = O(g)] iff there are [c ≥
    0] and [x₀] with [|f(x)| ≤ c g(x)] for all [x ≥ x₀], for [g]
    nonnegative, page 632), Definition 14.7.13 ([Θ], page 633) and
    Definition 14.7.15 ([Ω], page 636).
    Statements only; the proofs are written here.

    Contents:
    1. Eventually, two at a time
    2. The relations
    3. A preorder
    4. Multiples, sums, products and maxima
    5. Composition on the inside

    Layer: Complexity.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle MinMax Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Filter FilterConstructions.

Local Open Scope hierarchy_scope.

(** * 1. Eventually, two at a time *)

(** The filter laws of [eventually], read off [isfilter_eventually]. *)
Definition isprefilter_eventually : IsPreFilter eventually
  := @filter_prefilter _ _ isfilter_eventually.

(** What holds eventually holds eventually of a weaker property. *)
Lemma eventually_map (P Q : nat -> HProp) (h : forall n, P n -> Q n)
  : eventually P -> eventually Q.
Proof. exact (@filter_imply _ _ isprefilter_eventually P Q h). Qed.

(** Two eventual facts hold together. *)
Lemma eventually_map2 (P Q S : nat -> HProp) (h : forall n, P n -> Q n -> S n)
  : eventually P -> eventually Q -> eventually S.
Proof.
  intros p q.
  exact (@filter_imply _ _ isprefilter_eventually _ _ (fun n hn => h n (fst hn) (snd hn))
           (@filter_meet _ _ isprefilter_eventually P Q p q)).
Qed.

(** What holds everywhere holds eventually. *)
Definition eventually_always (P : nat -> HProp) (h : forall n, P n) : eventually P
  := @filter_imply _ _ isprefilter_eventually _ _ (fun n _ => h n)
       (@filter_top _ _ isprefilter_eventually).

(** * 2. The relations *)

(** [f = O(g)]: eventually [|f n| ≤ c |g n|] for one [c]. *)
Definition big_o `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) : HProp
  := Build_HProp (merely {c : R & eventually (fun n => Build_HProp (Rabs (f n) ≤ c * Rabs (g n)))}).

(** [f = Ω(g)]: [g = O(f)] (Definition 14.7.15). *)
Definition big_omega `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) : HProp := big_o g f.

(** [f = Θ(g)]: both (Definition 14.7.13). *)
Definition big_theta `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) : Type := big_o f g * big_o g f.

(** [f = o(g)]: eventually [|f n| ≤ ε |g n|], for every [ε > 0]. *)
Definition little_o `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) : Type
  := forall eps : R, 0 < eps -> eventually (fun n => Build_HProp (Rabs (f n) ≤ eps * Rabs (g n))).

(** A bound with its constant and its start gives [big_o]. *)
Definition big_o_intro `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) (c : R) (N : nat)
  (h : forall n, (N <= n)%nat -> Rabs (f n) ≤ c * Rabs (g n))
  : big_o f g
  := tr (c; tr (N; h)).

(** The zero sequence is [O] of anything. *)
Example big_o_zero `{lem : ExcludedMiddle} `{ua : Univalence} (g : nat -> R) : big_o (fun _ => 0) g.
Proof.
  refine (big_o_intro _ _ 0 0 (fun n _ => _)).
  rewrite Rabs_R0. pose proof (Rabs_pos (g n)). linarith.
Qed.

(** [big_omega] reads [big_o] backwards. *)
Example big_omega_big_o `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) : big_omega f g = big_o g f := idpath.

(** [little_o] at [ε] is the bound at [ε]. *)
Example little_o_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) (l : little_o f g) (eps : R) (he : 0 < eps)
  : eventually (fun n => Build_HProp (Rabs (f n) ≤ eps * Rabs (g n)))
  := l eps he.

(** The constant can be taken nonnegative: replace it by its absolute
    value. *)
Lemma big_o_abs_const `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R)
  : big_o f g
    -> merely {c : R & prod (0 ≤ c)
                         (eventually (fun n => Build_HProp (Rabs (f n) ≤ c * Rabs (g n))))}.
Proof.
  intro b. strip_truncations. destruct b as [c e].
  refine (tr (Rabs c; (Rabs_pos c, eventually_map _ _ (fun n h => _) e))).
  exact (Rle_trans _ _ _ h (Rmult_le_compat_r _ _ _ (Rabs_pos _) (Rle_abs c))).
Qed.

(** * 3. A preorder *)

Lemma big_o_refl `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) : big_o f f.
Proof.
  refine (big_o_intro _ _ 1 0 (fun n _ => _)). linarith.
Qed.

Lemma big_o_trans `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g h : nat -> R) : big_o f g -> big_o g h -> big_o f h.
Proof.
  intros bfg bgh.
  pose proof (big_o_abs_const f g bfg) as b1. pose proof (big_o_abs_const g h bgh) as b2.
  clear bfg bgh. strip_truncations.
  destruct b1 as [c1 [hc1 e1]], b2 as [c2 [hc2 e2]].
  refine (tr (c1 * c2; eventually_map2 _ _ _ (fun n h1 h2 => _) e1 e2)); cbn in h1, h2 |- *.
  refine (Rle_trans _ _ _ h1 _).
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hc1 h2) _).
  rewrite Rmult_assoc. exact (Rle_refl _).
Qed.

Lemma big_theta_refl `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) : big_theta f f.
Proof. exact (big_o_refl f, big_o_refl f). Qed.

Lemma big_theta_sym `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) : big_theta f g -> big_theta g f.
Proof. intros [a b]. exact (b, a). Qed.

Lemma big_theta_trans `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g h : nat -> R) : big_theta f g -> big_theta g h -> big_theta f h.
Proof.
  intros [a b] [c d]. exact (big_o_trans _ _ _ a c, big_o_trans _ _ _ d b).
Qed.

(** * 4. Multiples, sums, products and maxima *)

(** [c f = O(f)]. *)
Lemma big_o_scal_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) (f : nat -> R) : big_o (fun n => c * f n) f.
Proof.
  refine (big_o_intro _ _ (Rabs c) 0 (fun n _ => _)).
  rewrite Rabs_mult. exact (Rle_refl _).
Qed.

(** [f = O(g)] gives [c f = O(g)]. *)
Lemma big_o_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) (f g : nat -> R) : big_o f g -> big_o (fun n => c * f n) g.
Proof. exact (big_o_trans _ _ _ (big_o_scal_l c f)). Qed.

(** [f = O(h)] and [g = O(h)] give [f + g = O(h)]. *)
Lemma big_o_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g h : nat -> R) : big_o f h -> big_o g h -> big_o (fun n => f n + g n) h.
Proof.
  intros bf bg.
  pose proof (big_o_abs_const f h bf) as b1. pose proof (big_o_abs_const g h bg) as b2.
  clear bf bg. strip_truncations.
  destruct b1 as [c1 [hc1 e1]], b2 as [c2 [hc2 e2]].
  refine (tr (c1 + c2; eventually_map2 _ _ _ (fun n h1 h2 => _) e1 e2)); cbn in h1, h2 |- *.
  pose proof (Rabs_triang (f n) (g n)). linarith.
Qed.

(** [f₁ = O(g₁)] and [f₂ = O(g₂)] give [f₁ f₂ = O(g₁ g₂)]. *)
Lemma big_o_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f1 f2 g1 g2 : nat -> R)
  : big_o f1 g1 -> big_o f2 g2 -> big_o (fun n => f1 n * f2 n) (fun n => g1 n * g2 n).
Proof.
  intros b1 b2.
  pose proof (big_o_abs_const f1 g1 b1) as a1. pose proof (big_o_abs_const f2 g2 b2) as a2.
  clear b1 b2. strip_truncations.
  destruct a1 as [c1 [hc1 e1]], a2 as [c2 [hc2 e2]].
  refine (tr (c1 * c2; eventually_map2 _ _ _ (fun n h1 h2 => _) e1 e2)); cbn in h1, h2 |- *.
  rewrite !Rabs_mult.
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos (f1 n)) h2) _).
  refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ h1) _).
  - exact (Rmult_le_pos _ _ hc2 (Rabs_pos _)).
  - assert (e : c1 * Rabs (g1 n) * (c2 * Rabs (g2 n))
                = c1 * c2 * (Rabs (g1 n) * Rabs (g2 n))) by cring_paths.
    rewrite e. exact (Rle_refl _).
Qed.

(** [O] passes to [k]-th powers. *)
Lemma big_o_pow `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) (k : nat) (h : big_o f g)
  : big_o (fun n => pow (f n) k) (fun n => pow (g n) k).
Proof.
  induction k as [| k IH].
  - exact (big_o_refl (fun _ => 1)).
  - exact (big_o_mult _ _ _ _ h IH).
Qed.

(** [max(|f|, |g|) = Θ(|f| + |g|)]: the maximum lies between half the
    sum and the sum. *)
Lemma big_theta_max_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R)
  : big_theta (fun n => Rmax (Rabs (f n)) (Rabs (g n))) (fun n => Rabs (f n) + Rabs (g n)).
Proof.
  split; [refine (big_o_intro _ _ 1 0 (fun n _ => _)) | refine (big_o_intro _ _ (1 + 1) 0 (fun n _ => _))].
  all: pose proof (Rabs_pos (f n)); pose proof (Rabs_pos (g n));
    pose proof (Rmax_l (Rabs (f n)) (Rabs (g n))); pose proof (Rmax_r (Rabs (f n)) (Rabs (g n))).
  all: rewrite (Rabs_pos_eq (Rmax (Rabs (f n)) (Rabs (g n)))) by linarith;
    rewrite (Rabs_pos_eq (Rabs (f n) + Rabs (g n))) by linarith.
  - apply Rmax_case with (P := fun m => m ≤ 1 * (Rabs (f n) + Rabs (g n))); linarith.
  - linarith.
Qed.

(** * 5. Composition on the inside *)

(** For [h] tending to infinity, [f = O(g)] gives [f ∘ h = O(g ∘ h)].
    No monotonicity is needed. *)
Lemma big_o_compose `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) (h : nat -> nat)
  (hh : forall N : nat, eventually (fun n => Build_HProp (N <= h n)%nat))
  : big_o f g -> big_o (fun n => f (h n)) (fun n => g (h n)).
Proof.
  intro b. strip_truncations. destruct b as [c e]. strip_truncations. destruct e as [N e].
  exact (tr (c; eventually_map _ _ (fun n hn => e (h n) hn) (hh N))).
Qed.
