(** Sufficiency for finite models. A finite model is a family [p θ] of
    mass functions on one finite type [X] of outcomes, indexed by any type
    [Th] of parameters; a statistic is a map [T : X -> Y] into a type
    with decidable paths. [T] is sufficient ([IsSufficient]) when
    [p θ x = q x · P_θ(T = T x)] for one [q] free of [θ]. That is
    Gentle's definition, the conditional law of the outcome given [T]
    free of the member ([sufficient_iff_cond_free]): where
    [P_θ(T = T x) > 0] the conditional probability of [{x}] given
    [T = T x] is [q x] ([sufficient_cond_prob]), and where it is [0] both
    sides vanish. The Fisher–Neyman factorisation ([factorisation]):
    [T] is sufficient if and only if [p θ x = g θ (T x) · h x] with
    non-negative [g] and [h], [h] free of [θ]. Forward, [g] is the
    fibre's mass and [h] is [q] cut at [0]; backward, [q x] is [h x]
    over the sum of [h] on the fibre of [T x], and [0] when that sum
    is [0], decided by the order of [R]. Exponential families,
    [p θ x = exp (η θ · t (T x) - A θ) · h x], have [T] sufficient
    ([exp_family_sufficient]).

    Original, following Gentle, Theory of Statistics (the author's PDF,
    © 2000–2025, read 2026-11-01), Definition 3.3 and Theorem 3.1
    (p. 222) and Definition 2.2, form (2.7) (p. 170). On a finite
    outcome type every family is dominated by counting measure, so
    Theorem 3.1's densities are the masses themselves; Gentle's draft
    gives no proof of it. The route is the hint's,
    docs/hints/22-statistics.md, "Sufficiency (a)".

    Contents:
    1. Fibres of a statistic
    2. Sufficiency, and the factorisation backward
    3. Exponential families
    4. The conditional law
    5. The factorisation criterion
    6. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing
  FiniteSumTypes.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Analysis Require Import Exp.
From Quince.Probability Require Import FiniteSpace Conditional.
Local Open Scope hierarchy_scope.

(** * 1. Fibres of a statistic *)

Section Model.

  Context {Th X Y : Type} `{Finite X} `{DecidablePaths X} `{DecidablePaths Y}
    (p : Th -> X -> R).

  (** The event [T = y], and the event [{x}]. *)
  Definition fiber (T : X -> Y) (y : Y) : X -> Bool
    := fun x => if dec (T x = y) then true else false.

  Definition point_event (x : X) : X -> Bool := fun w => if dec (w = x) then true else false.

  (** The sum of [f] over the fibre [T = y]; at [f = p θ] it is
      [P_θ(T = y)]. *)
  Definition fiber_sum `{ua : Univalence} (T : X -> Y) (f : X -> R) (y : Y) : R
    := fsum (fun x => if fiber T y x then f x else 0).

  Definition fiber_mass `{ua : Univalence}
      (T : X -> Y) (th : Th) (y : Y) : R := fiber_sum T (p th) y.

  Lemma fiber_self (T : X -> Y) (x : X) : fiber T (T x) x = true.
  Proof. unfold fiber. destruct (dec (T x = T x)) as [_ | n]; [reflexivity | destruct (n idpath)]. Qed.

  Lemma fiber_sum_nonneg `{ua : Univalence}
      (T : X -> Y) (f : X -> R) (hf : forall x, 0 ≤ f x) (y : Y)
    : 0 ≤ fiber_sum T f y.
  Proof.
    apply fsum_nonneg. intro x. destruct (fiber T y x); [exact (hf x) | exact (Rle_refl 0)].
  Qed.

  (** A fibre sum of non-negative terms that is [0] has each of its terms
      [0]. *)
  Lemma fiber_sum_zero `{ua : Univalence} (T : X -> Y) (f : X -> R) (hf : forall x, 0 ≤ f x) (x : X)
    (h0 : fiber_sum T f (T x) = 0) : f x = 0.
  Proof.
    refine (_ @ fsum_nonneg_zero _ _ h0 x).
    - rewrite (fiber_self T x). reflexivity.
    - intro w. destruct (fiber T (T x) w); [exact (hf w) | exact (Rle_refl 0)].
  Qed.

  (** A factor constant on each fibre comes out of the fibre's sum. *)
  Lemma fiber_sum_factor `{ua : Univalence} (T : X -> Y) (g : Y -> R) (h f : X -> R)
    (hf : forall x, f x = g (T x) * h x) (y : Y)
    : fiber_sum T f y = g y * fiber_sum T h y.
  Proof.
    unfold fiber_sum. refine (_ @ (fsum_mult_l _ _)^). apply fsum_ext. intro x.
    unfold fiber. destruct (dec (T x = y)) as [e | _]; cbn.
    - rewrite (hf x), e. reflexivity.
    - cring_paths.
  Qed.

  Example fiber_sum_unfold `{ua : Univalence} (T : X -> Y) (f : X -> R) (y : Y)
    : fiber_sum T f y = fsum (fun x => if fiber T y x then f x else 0) := idpath.

  Example fiber_mass_unfold `{ua : Univalence} (T : X -> Y) (th : Th) (y : Y)
    : fiber_mass T th y = fiber_sum T (p th) y := idpath.

  (** * 2. Sufficiency, and the factorisation backward *)

  (** [T] is sufficient: [p θ x = q x · P_θ(T = T x)] for one [q] free
      of [θ]. *)
  Definition IsSufficient `{ua : Univalence} (T : X -> Y) : Type
    := {q : X -> R & forall th x, p th x = q x * fiber_mass T th (T x)}.

  (** The backward half of the factorisation, which needs no law of the
      masses: from [p θ x = g θ (T x) · h x] with [h ≥ 0], [q x] is [h x]
      over the sum of [h] on the fibre of [T x], or [0]. *)
  Theorem sufficient_of_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : X -> Y) (g : Th -> Y -> R) (h : X -> R)
    (hh : forall x, 0 ≤ h x) (hf : forall th x, p th x = g th (T x) * h x)
    : IsSufficient T.
  Proof.
    exists (fun x => match Rle_lt_dec (fiber_sum T h (T x)) 0 with
                     | inl _ => 0
                     | inr _ => h x / fiber_sum T h (T x) end).
    intros th x. unfold fiber_mass.
    rewrite (fiber_sum_factor T (g th) h (p th) (hf th) (T x)).
    destruct (Rle_lt_dec (fiber_sum T h (T x)) 0) as [h0 | hpos].
    - assert (e : fiber_sum T h (T x) = 0)
        by exact (Rle_antisym _ _ h0 (fiber_sum_nonneg T h hh (T x))).
      rewrite (hf th x), (fiber_sum_zero T h hh x e). cring_paths.
    - rewrite (hf th x). cfield_paths. exact (Rlt_neq _ hpos).
  Defined. (* data: its [q] is read off *)

  (** * 3. Exponential families *)

  (** Gentle's form (2.7) with one natural parameter: in
      [p θ x = exp (η θ · t (T x) - A θ) · h x], [T] is sufficient. *)
  Corollary exp_family_sufficient `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : X -> Y) (eta A : Th -> R) (t : Y -> R) (h : X -> R)
    (hh : forall x, 0 ≤ h x) (he : forall th x, p th x = exp (eta th * t (T x) - A th) * h x)
    : IsSufficient T.
  Proof.
    exact (sufficient_of_factor T (fun th y => exp (eta th * t y - A th)) h hh he).
  Defined. (* data: its [q] is read off *)

  (** * 4. The conditional law *)

  (** The member [θ] as a finite probability space on [X]. *)
  Definition model_space `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th)) (th : Th) : FinProbSpace
    := Build_FinProbSpace X _ (p th) (hp th).

  Example model_space_mass `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th))
      (th : Th) (x : X) : fp_mass (model_space hp th) x = p th x
    := idpath.

  Lemma prob_point `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th))
      (th : Th) (x : X) : prob (model_space hp th) (point_event x) = p th x.
  Proof.
    refine (fsum_single _ x _ @ _).
    - intros w n. unfold point_event. destruct (dec (w = x)) as [e | _]; [destruct (n e) | reflexivity].
    - unfold point_event. destruct (dec (x = x)) as [_ | n]; [reflexivity | destruct (n idpath)].
  Qed.

  Lemma prob_point_fiber `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th)) (T : X -> Y) (th : Th) (x : X)
    : prob (model_space hp th) (ev_and (model_space hp th) (point_event x) (fiber T (T x))) = p th x.
  Proof.
    refine (prob_ext (model_space hp th) _ (point_event x) (fun w => _) @ (prob_point hp) th x).
    unfold ev_and, point_event. change X in w.
    destruct (dec (w = x)) as [e | _]; [destruct e; exact (fiber_self T w) | reflexivity].
  Qed.

  Lemma fiber_mass_nonneg `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th))
      (T : X -> Y) (th : Th) (y : Y) : 0 ≤ fiber_mass T th y.
  Proof. exact (prob_nonneg (model_space hp th) _). Qed.

  Lemma mass_le_fiber_mass `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th))
      (T : X -> Y) (th : Th) (x : X) : p th x ≤ fiber_mass T th (T x).
  Proof.
    refine (Rle_rewrite_l (prob_point hp th x) (prob_mono (model_space hp th) _ _ _)).
    intro w. unfold point_event. change X in w. destruct (dec (w = x)) as [e | _]; [ | intro c; destruct (false_ne_true c)].
    intros _. destruct e. exact (fiber_self T w).
  Qed.

  (** Where [P_θ(T = T x) > 0], the conditional probability of [{x}]
      given [T = T x] is [q x]. *)
  Theorem sufficient_cond_prob `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th)) (T : X -> Y) (s : IsSufficient T) (th : Th) (x : X)
    (hpos : 0 < fiber_mass T th (T x))
    : cond_prob (model_space hp th) (point_event x) (fiber T (T x)) = s.1 x.
  Proof.
    unfold cond_prob. rewrite (prob_point_fiber hp T th x), (s.2 th x).
    change (s.1 x * fiber_mass T th (T x) / fiber_mass T th (T x) = s.1 x).
    cfield_paths. exact (Rlt_neq _ hpos).
  Qed.

  (** Gentle's Definition 3.3: the conditional law of the outcome given
      [T] is one [q], whatever the member, wherever it is defined. *)
  Definition IsCondFree `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th)) (T : X -> Y) : Type
    := {q : X -> R & forall th x, 0 < fiber_mass T th (T x) ->
          cond_prob (model_space hp th) (point_event x) (fiber T (T x)) = q x}.

  Theorem sufficient_iff_cond_free `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th)) (T : X -> Y) : IsSufficient T <-> (IsCondFree hp) T.
  Proof.
    split.
    - intro s. exact (s.1; (sufficient_cond_prob hp) T s).
    - intros [q hq]. exists q. intros th x.
      destruct (Rle_lt_dec (fiber_mass T th (T x)) 0) as [h0 | hpos].
      + assert (e : fiber_mass T th (T x) = 0)
          by exact (Rle_antisym _ _ h0 (fiber_mass_nonneg hp T th (T x))).
        rewrite e. refine (Rle_antisym _ _ _ _ @ _).
        * exact (Rle_rewrite_r e (mass_le_fiber_mass hp T th x)).
        * exact (fin_mass_nonneg (Ω := X) x).
        * cring_paths.
      + refine ((prob_point_fiber hp T th x)^ @ _ @ ap (fun c => c * _) (hq th x hpos)).
        exact (cond_prob_mult (model_space hp th) _ _ hpos).
  Qed.

  (** * 5. The factorisation criterion *)

  (** Gentle's Theorem 3.1 for a finite model: [T] is sufficient if and
      only if [p θ x = g θ (T x) · h x] with [g] and [h] non-negative,
      [h] free of [θ]. *)
  Theorem factorisation `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall th, IsFinProbMass X (p th)) (T : X -> Y)
    : IsSufficient T
      <-> {g : Th -> Y -> R & {h : X -> R &
            prod (prod (forall th y, 0 ≤ g th y) (forall x, 0 ≤ h x))
              (forall th x, p th x = g th (T x) * h x)}}.
  Proof.
    split.
    - intros [q hq]. exists (fiber_mass T), (fun x => Rmax 0 (q x)).
      refine (fiber_mass_nonneg hp T, fun x => Rmax_l _ _, fun th x => _).
      destruct (Rle_lt_dec (fiber_mass T th (T x)) 0) as [h0 | hpos].
      + assert (e : fiber_mass T th (T x) = 0)
          by exact (Rle_antisym _ _ h0 (fiber_mass_nonneg hp T th (T x))).
        rewrite (hq th x), e. cring_paths.
      + assert (hqx : 0 ≤ q x).
        { assert (e : q x = p th x * / fiber_mass T th (T x)).
          { rewrite (hq th x). cfield_paths. exact (Rlt_neq _ hpos). }
          rewrite e. exact (Rmult_le_pos _ _ (fin_mass_nonneg (Ω := X) x)
                              (Rlt_le_incl _ _ (Rinv_pos _ hpos))). }
        rewrite (Rmax_right _ _ hqx), (hq th x). cring_paths.
    - intros [g [h [[_ hh] hf]]]. exact (sufficient_of_factor T g h hh hf).
  Qed.

End Model.

(** * 6. Examples *)

(** The identity statistic is sufficient, with [q = 1]. *)
Example sufficient_idmap `{ua : Univalence}
    {Th X : Type} `{Finite X} `{DecidablePaths X} (p : Th -> X -> R)
  : IsSufficient p idmap.
Proof.
  exists (fun _ => 1). intros th x. refine (_ @ (Rmult_1_l _)^).
  unfold fiber_mass, fiber_sum. refine (_ @ (fsum_single _ x _)^).
  - unfold fiber. destruct (dec (x = x)) as [_ | n]; [reflexivity | destruct (n idpath)].
  - intros w n. unfold fiber. destruct (dec (w = x)) as [e | _]; [destruct (n e) | reflexivity].
Defined. (* data: its [q] is read off *)

Example fiber_bool : fiber (fun b : Bool => b) true true = true := idpath.

Example point_bool : point_event true false = false := idpath.

(** So the identity statistic leaves the conditional law free of the
    member. *)
Example cond_free_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
    {Th X : Type} `{Finite X} `{DecidablePaths X} (p : Th -> X -> R)
  (hp : forall th, IsFinProbMass X (p th))
  : IsCondFree p hp idmap
  := fst (sufficient_iff_cond_free p hp idmap) (sufficient_idmap p).

(** The number of successes in two trials. *)
Definition successes (x : Bool * Bool) : nat
  := match x with
     | (true, true) => S (S O)
     | (false, false) => O
     | _ => S O
     end.

Example successes_true_false : successes (true, false) = S O := idpath.

(** Two trials with natural parameter [θ]: the number of successes is
    sufficient. *)
Example two_trials_sufficient `{lem : ExcludedMiddle} `{ua : Univalence} (A : R -> R)
  : IsSufficient (fun th x => exp (th * INR (successes x) - A th)) successes.
Proof.
  refine (exp_family_sufficient _ _ idmap A INR (fun _ => 1) (fun _ => Rlt_le_incl _ _ Rlt_0_1) _).
  intros th x. exact (Rmult_1_r _)^.
Defined. (* data: its [q] is read off *)
