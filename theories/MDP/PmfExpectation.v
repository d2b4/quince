(** The expectation of a real function under a finitely supported mass
    function: the weighted sum [∑ f a * w] over its outcomes [(w, a)].
    The expectation is linear, monotone and fixes constants; it lies
    between the bounds of the function, and its absolute value is at most
    the expectation of the absolute value, and a sum over [Fin n] passes
    through it. It is [f a] under [return a],
    the iterated expectation under a bind, and under a product the
    iterated expectation in either order (Fubini), since permuting the
    outcomes does not change it.

    Re-proved from FormalML CertRL/pmf_monad ([expt_value],
    [expt_value_zero], [expt_value_const_mul], [expt_value_add],
    [expt_value_sub], [expt_value_minus], [expt_value_le],
    [expt_value_Rabs_Rle], [expt_value_Rle], [expt_value_bdd],
    [expt_value_lbdd], [expt_value_const], [expt_value_pure],
    [expt_value_bind], [expt_value_bind_ret], [expt_value_expt_value],
    [expt_value_expt_value_pure], [expt_value_prod_pmf]; the module names
    no author; IBM's FormalML project).
    Changes: stated over outcome lists first, by induction on the list
    rather than through Coquelicot's [list_sum] lemmas; the product's
    expectation also in the swapped order, from the permutation of
    PmfFunctor; no [ExcludedMiddle].

    Contents:
    1. Expectation over outcome lists
    2. Linearity and order
    3. Bounds
    4. Return, bind, map and product

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/pmf_monad (`expt_value`,
    `expt_value_const_mul`, `expt_value_add`, `expt_value_sub`,
    `expt_value_minus`, `expt_value_le`, `expt_value_Rabs_Rle`,
    `expt_value_Rle`, `expt_value_bdd`, `expt_value_lbdd`, `expt_value_const`,
    `expt_value_pure`, `expt_value_bind`, `expt_value_bind_ret`,
    `expt_value_expt_value_pure`, `expt_value_prod_pmf`, lines 451-835 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 909 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List FinSets Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap Permutation.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.MDP Require Import Pmf PmfFunctor.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Expectation over outcome lists *)

Definition outcome_expect {A : Type} (l : list (R * A)) (f : A -> R) : R
  := list_sum (list_map (fun y => f (snd y) * fst y) l).

Definition pmf_expect {A : Type} (p : Pmf A) (f : A -> R) : R
  := outcome_expect (pmf_outcomes p) f.

Example outcome_expect_two (a b : nat) (f : nat -> R)
  : outcome_expect ((1, a) :: (0, b) :: nil) f = f a * 1 + (f b * 0 + 0)
  := idpath.

Example pmf_expect_ret_compute `{ua : Univalence}
    (a : nat) (f : nat -> R) : pmf_expect (pmf_ret a) f = f a * 1 + 0
  := idpath.

Definition outcome_expect_cons {A : Type} (y : R * A) (l : list (R * A)) (f : A -> R)
  : outcome_expect (y :: l) f = f (snd y) * fst y + outcome_expect l f
  := idpath.

Lemma outcome_expect_app `{ua : Univalence} {A : Type} (l l' : list (R * A)) (f : A -> R)
  : outcome_expect (l ++ l') f = outcome_expect l f + outcome_expect l' f.
Proof.
  induction l as [| y l IH]; [exact (Rplus_0_l _)^ |].
  refine (outcome_expect_cons y (l ++ l') f @ _). rewrite IH, outcome_expect_cons. cring_paths.
Qed.

Lemma outcome_expect_scale `{ua : Univalence} {A : Type} (c : R) (l : list (R * A)) (f : A -> R)
  : outcome_expect (list_map (scale_outcome c) l) f = c * outcome_expect l f.
Proof.
  induction l as [| y l IH]; [cbn; cring_paths |].
  change (list_map (scale_outcome c) (y :: l))
    with (scale_outcome c y :: list_map (scale_outcome c) l).
  rewrite !outcome_expect_cons, IH. cbn. cring_paths.
Qed.

Lemma outcome_expect_const `{ua : Univalence} {A : Type} (l : list (R * A)) (c : R)
  : outcome_expect l (fun _ => c) = c * weight_sum l.
Proof.
  induction l as [| y l IH]; [cbn; cring_paths |].
  rewrite outcome_expect_cons, IH.
  change (weight_sum (y :: l)) with (fst y + weight_sum l). cring_paths.
Qed.

Lemma outcome_expect_ext {A : Type} (l : list (R * A)) (f g : A -> R) (e : forall a, f a = g a)
  : outcome_expect l f = outcome_expect l g.
Proof.
  apply list_sum_map_ext. intros y _. exact (ap (fun t => t * _) (e (snd y))).
Qed.

Lemma outcome_expect_perm `{ua : Univalence}
    {A : Type} {l l' : list (R * A)} (h : Permutation l l') (f : A -> R)
  : outcome_expect l f = outcome_expect l' f.
Proof. exact (perm_list_sum (perm_map _ h)). Qed.

Lemma pmf_expect_ext {A : Type} (p : Pmf A) (f g : A -> R) (e : forall a, f a = g a)
  : pmf_expect p f = pmf_expect p g.
Proof. exact (outcome_expect_ext _ f g e). Qed.

(** * 2. Linearity and order *)

Section Laws.

  Lemma pmf_expect_plus `{ua : Univalence} {A : Type} (p : Pmf A) (f g : A -> R)
    : pmf_expect p (fun a => f a + g a) = pmf_expect p f + pmf_expect p g.
  Proof.
    unfold pmf_expect. induction (pmf_outcomes p) as [| y l IH]; [cbn; cring_paths |].
    rewrite !outcome_expect_cons, IH. cring_paths.
  Qed.

  Lemma pmf_expect_scal `{ua : Univalence} {A : Type} (p : Pmf A) (c : R) (f : A -> R)
    : pmf_expect p (fun a => c * f a) = c * pmf_expect p f.
  Proof.
    unfold pmf_expect. induction (pmf_outcomes p) as [| y l IH]; [cbn; cring_paths |].
    rewrite !outcome_expect_cons, IH. cring_paths.
  Qed.

  Lemma pmf_expect_scal_r `{ua : Univalence} {A : Type} (p : Pmf A) (c : R) (f : A -> R)
    : pmf_expect p (fun a => f a * c) = c * pmf_expect p f.
  Proof.
    refine (pmf_expect_ext p _ _ (fun a => Rmult_comm _ _) @ (pmf_expect_scal p) c f).
  Qed.

  Lemma pmf_expect_zero `{ua : Univalence} {A : Type} (p : Pmf A) : pmf_expect p (fun _ => 0) = 0.
  Proof. refine (pmf_expect_ext p _ _ (fun a => _) @ (pmf_expect_scal p) 0 (fun _ => 0) @ _); cring_paths. Qed.

  (** The expectation of a sum over [Fin n] is the sum of the expectations. *)
  Lemma pmf_expect_sum_fin `{ua : Univalence} {A : Type} (p : Pmf A) (n : nat) (f : Fin n -> A -> R)
    : pmf_expect p (fun a => sum_fin n (fun j => f j a)) = sum_fin n (fun j => pmf_expect p (f j)).
  Proof. exact (sum_fin_hom_pointwise (pmf_expect p) (pmf_expect_zero p) (pmf_expect_plus p) n f). Qed.

  Lemma pmf_expect_opp `{ua : Univalence}
      {A : Type} (p : Pmf A) (f : A -> R) : pmf_expect p (fun a => - f a) = - pmf_expect p f.
  Proof.
    unfold pmf_expect. induction (pmf_outcomes p) as [| y l IH]; [cbn; cring_paths |].
    rewrite !outcome_expect_cons, IH. cring_paths.
  Qed.

  Lemma pmf_expect_minus `{ua : Univalence} {A : Type} (p : Pmf A) (f g : A -> R)
    : pmf_expect p (fun a => f a - g a) = pmf_expect p f - pmf_expect p g.
  Proof. rewrite (pmf_expect_plus p), (pmf_expect_opp p). reflexivity. Qed.

  Lemma pmf_expect_const `{ua : Univalence}
      {A : Type} (p : Pmf A) (c : R) : pmf_expect p (fun _ => c) = c.
  Proof.
    exact (outcome_expect_const _ c @ ap (fun t => c * t) (pmf_sum p) @ Rmult_1_r c).
  Qed.

  Lemma pmf_expect_le `{ua : Univalence}
      {A : Type} (p : Pmf A) (f g : A -> R) (h : forall a, f a ≤ g a)
    : pmf_expect p f ≤ pmf_expect p g.
  Proof.
    unfold pmf_expect. generalize (pmf_nonneg p).
    induction (pmf_outcomes p) as [| y l IH]; [intros _; exact (Rle_refl _) |].
    intros [hy hl]. rewrite !outcome_expect_cons.
    exact (Rplus_le_compat _ _ _ _ (Rmult_le_compat_r _ _ _ hy (h _)) (IH hl)).
  Qed.

  (** * 3. Bounds *)

  Lemma pmf_expect_upper `{ua : Univalence}
      {A : Type} (p : Pmf A) (D : R) (f : A -> R) (h : forall a, f a ≤ D) : pmf_expect p f ≤ D.
  Proof. exact (Rle_rewrite_r (pmf_expect_const p D) (pmf_expect_le p _ _ h)). Qed.

  Lemma pmf_expect_lower `{ua : Univalence}
      {A : Type} (p : Pmf A) (D : R) (f : A -> R) (h : forall a, D ≤ f a) : D ≤ pmf_expect p f.
  Proof. exact (Rle_rewrite_l (pmf_expect_const p D) (pmf_expect_le p _ _ h)). Qed.

  Lemma pmf_expect_nonneg `{ua : Univalence}
      {A : Type} (p : Pmf A) (f : A -> R) (h : forall a, 0 ≤ f a) : 0 ≤ pmf_expect p f.
  Proof. exact (pmf_expect_lower p 0 f h). Qed.

  Lemma pmf_expect_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (p : Pmf A)
      (f : A -> R) : Rabs (pmf_expect p f) ≤ pmf_expect p (fun a => Rabs (f a)).
  Proof.
    apply Rabs_le.
    - rewrite <- (pmf_expect_opp p). apply (pmf_expect_le p). intro a. exact (Rabs_opp_le (f a)).
    - apply (pmf_expect_le p). intro a. exact (Rle_abs (f a)).
  Qed.

  Lemma pmf_expect_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (p : Pmf A) (D : R) (f : A -> R) (h : forall a, Rabs (f a) ≤ D)
    : Rabs (pmf_expect p f) ≤ D.
  Proof. exact (Rle_trans _ _ _ (pmf_expect_abs p f) (pmf_expect_upper p D _ h)). Qed.

End Laws.

(** * 4. Return, bind, map and product *)

Theorem pmf_expect_ret `{ua : Univalence}
    {A : Type} (a : A) (f : A -> R) : pmf_expect (pmf_ret a) f = f a.
Proof. change (f a * 1 + 0 = f a). cring_paths. Qed.

Lemma outcome_expect_bind `{ua : Univalence}
    {A B : Type} (g : A -> list (R * B)) (l : list (R * A)) (f : B -> R)
  : outcome_expect (bind_outcomes g l) f = outcome_expect l (fun a => outcome_expect (g a) f).
Proof.
  induction l as [| y l IH]; [reflexivity |].
  cbn [bind_outcomes]. rewrite outcome_expect_app, outcome_expect_scale, IH, outcome_expect_cons.
  cring_paths.
Qed.

Theorem pmf_expect_bind `{ua : Univalence} {A B : Type} (p : Pmf A) (g : A -> Pmf B) (f : B -> R)
  : pmf_expect (pmf_bind p g) f = pmf_expect p (fun a => pmf_expect (g a) f).
Proof. exact (outcome_expect_bind _ _ f). Qed.

Corollary pmf_expect_bind_ret `{ua : Univalence} {A B : Type} (a : A) (g : A -> Pmf B) (f : B -> R)
  : pmf_expect (pmf_bind (pmf_ret a) g) f = pmf_expect (g a) f.
Proof. rewrite pmf_bind_ret_l. reflexivity. Qed.

Corollary pmf_expect_expect_ret `{ua : Univalence} {A : Type} (p : Pmf A) (f : A -> R)
  : pmf_expect p (fun a => pmf_expect (pmf_ret a) f) = pmf_expect p f.
Proof. exact (pmf_expect_ext p _ _ (fun a => pmf_expect_ret a f)). Qed.

Theorem pmf_expect_map `{ua : Univalence} {A B : Type} (h : A -> B) (p : Pmf A) (f : B -> R)
  : pmf_expect (pmf_map h p) f = pmf_expect p (fun a => f (h a)).
Proof.
  refine (pmf_expect_bind _ _ _ @ pmf_expect_ext p _ _ (fun a => _)). exact (pmf_expect_ret _ _).
Qed.

Theorem pmf_expect_prod `{ua : Univalence} {A B : Type} (p : Pmf A) (q : Pmf B) (f : A -> B -> R)
  : pmf_expect (pmf_prod p q) (fun ab => f (fst ab) (snd ab))
    = pmf_expect p (fun a => pmf_expect q (f a)).
Proof.
  refine (pmf_expect_bind _ _ _ @ pmf_expect_ext p _ _ (fun a => _)).
  refine (pmf_expect_bind _ _ _ @ pmf_expect_ext q _ _ (fun b => _)).
  exact (pmf_expect_ret _ _).
Qed.

Theorem pmf_expect_fubini `{ua : Univalence} {A B : Type} (p : Pmf A) (q : Pmf B) (f : A -> B -> R)
  : pmf_expect p (fun a => pmf_expect q (f a))
    = pmf_expect q (fun b => pmf_expect p (fun a => f a b)).
Proof.
  refine ((pmf_expect_prod p q f)^ @ _ @ pmf_expect_prod q p (fun b a => f a b)).
  refine ((pmf_expect_map (fun ab => (snd ab, fst ab)) (pmf_prod p q)
             (fun ba => f (snd ba) (fst ba)))^ @ _).
  exact (outcome_expect_perm (pmf_prod_swap p q) _).
Qed.
