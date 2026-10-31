(** Tools for bounded quantification over Diophantine relations
    (Theorem 2.8, (e4d4d3)):
    - a [Drel] does not tell apart valuations that agree everywhere
      ([drel_ext]);
    - a conjunction over [x < K] and over a list of Diophantine
      relations is Diophantine ([drel_all_below], [drel_for_all]);
    - [∃] over [K] variables at once, put ahead of the valuation by
      [vapp], is Diophantine ([drel_ex_many]), by [drel_ex] [K] times;
    - [∀ i < n, ∃ φ, P i φ] is [∃ Φ, ∀ i < n, P i (Φ i)]
      ([hexists_below_iff]), by [Combinatorics/ChoiceBelow].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Theorem 2.8, p. 35:10, and section 5.2, p. 35:16,
    where these steps are used without being named.

    Contents:
    1. Pointwise-equal valuations
    2. Finite conjunctions
    3. Many existential variables
    4. Finite choice

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun; Combinatorics ChoiceBelow; Hierarchy
    List; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import ChoiceBelow.
From Quince.Logic Require Import DioLogic DioFun.

Local Open Scope nat_scope.

(** * 1. Pointwise-equal valuations *)

Lemma drel_ext {R : (nat -> nat) -> Type} (h : Drel R) (ν μ : nat -> nat)
  (e : forall i, ν i = μ i)
  : R ν -> R μ.
Proof.
  destruct h as [A hA]. intro r. exact (fst (hA μ) (df_sem_ext A ν μ e (snd (hA ν) r))).
Qed.

(** * 2. Finite conjunctions *)

Lemma drel_all_below (K : nat) {T : nat -> (nat -> nat) -> Type} (h : forall x, Drel (T x))
  : Drel (fun ν => forall x, x < K -> T x ν).
Proof.
  induction K as [| K IH].
  - refine (drel_equiv _ drel_true). intro ν. split; [exact (fun _ => tt) |].
    intros _ x l. destruct (not_lt_zero_r x l).
  - refine (drel_equiv _ (drel_and IH (h K))). intro ν. split.
    + intro a. exact (fun x l => a x (leq_succ_r l), a K (leq_refl _)).
    + intros [a t] x l. destruct (leq_succ_dichotomy l) as [e | l'].
      * exact (transport (fun y => T y ν) (ap nat_pred e)^ t).
      * exact (a x l').
Defined. (* data: the formula is built *)

Lemma drel_for_all {A : Type} (l : list A) {T : A -> (nat -> nat) -> Type}
  (h : forall a, Drel (T a))
  : Drel (fun ν => for_all (fun a => T a ν) l).
Proof.
  induction l as [| a l IH]; [exact drel_true | exact (drel_and (h a) IH)].
Defined. (* data: the formula is built *)

(** * 3. Many existential variables *)

(** [vapp K c ν]: [c 0, …, c (K − 1)] put ahead of [ν]. *)
Fixpoint vapp (K : nat) (c ν : nat -> nat) : nat -> nat
  := match K with O => ν | S K => vapp K c (vcons (c K) ν) end.

Example vapp_example : (vapp 2 (fun x => x + 10) (fun j => j) 1, vapp 2 (fun x => x + 10) (fun j => j) 3)
  = (11, 1) := idpath.

Lemma vapp_ge (K : nat) (c ν : nat -> nat) (j : nat) : vapp K c ν (K + j) = ν j.
Proof.
  revert ν j; induction K as [| K IH]; intros ν j; [reflexivity |].
  cbn [vapp]. change (S K + j) with (S (K + j)). rewrite <- nat_add_succ_r.
  exact (IH (vcons (c K) ν) (S j)).
Qed.

Lemma vapp_lt (K : nat) (c ν : nat -> nat) (x : nat) (h : x < K) : vapp K c ν x = c x.
Proof.
  revert ν; induction K as [| K IH]; intro ν; [destruct (not_lt_zero_r x h) |].
  cbn [vapp]. destruct (leq_succ_dichotomy h) as [e | l].
  - pose proof (ap nat_pred e) as e'; cbn in e'. destruct e'^.
    exact ((ap (vapp K c (vcons (c K) ν)) (nat_add_zero_r K))^ @ vapp_ge K c _ 0).
  - exact (IH l _).
Qed.

Lemma vapp_ext (K : nat) (c c' ν ν' : nat -> nat) (hc : forall x, x < K -> c x = c' x)
  (hν : forall j, ν j = ν' j)
  : forall j, vapp K c ν j = vapp K c' ν' j.
Proof.
  revert ν ν' hν; induction K as [| K IH]; intros ν ν' hν; [exact hν |].
  refine (IH (fun x l => hc x (leq_succ_r l)) _ _ _).
  intros [| j]; [exact (hc K (leq_refl _)) | exact (hν j)].
Qed.

Lemma below_or_lt {Y : Type} (m : nat) (y : Y) (g : nat -> Y) (k : nat) (h : k < m)
  : below_or m y g k = g k.
Proof.
  unfold below_or. destruct (leq_dichotomy (S k) m) as [_ | g']; [reflexivity |].
  destruct (lt_irrefl _ (lt_lt_leq_trans g' h)).
Qed.

Lemma below_or_eq {Y : Type} (m : nat) (y : Y) (g : nat -> Y) : below_or m y g m = y.
Proof.
  unfold below_or. destruct (leq_dichotomy (S m) m) as [l | _]; [| reflexivity].
  destruct (lt_irrefl _ l).
Qed.

(** [∃] over the first [K] variables. *)
Theorem drel_ex_many (K : nat) {T : (nat -> nat) -> Type} (h : Drel T)
  : Drel (fun ν => hexists (fun c : nat -> nat => T (vapp K c ν))).
Proof.
  induction K as [| K IH].
  - refine (drel_equiv (R := fun ν => hexists (fun x : nat => T ν)) _
              (drel_ex (fun _ ν => T ν) (drel_ren S h))).
    intro ν. split.
    + exact (Trunc_functor (-1) (fun m : {c : nat -> nat & T ν} => (0; m.2))).
    + exact (Trunc_functor (-1) (fun m : {x : nat & T ν} => (fun _ => 0; m.2))).
  - refine (drel_equiv (R := fun ν => hexists (fun x => hexists (fun c => T (vapp K c (vcons x ν)))))
              _ _).
    + intro ν. split.
      * intro m. strip_truncations. destruct m as [c t]. exact (tr (c K; tr (c; t))).
      * intro m. strip_truncations. destruct m as [x m]. strip_truncations. destruct m as [c t].
        refine (tr (below_or K x c; drel_ext h _ _ _ t)).
        refine (vapp_ext K c _ _ _ (fun y l => (below_or_lt K x c y l)^) _).
        intros [| j]; [exact (below_or_eq K x c)^ | reflexivity].
    + refine (drel_ex (fun x ν => hexists (fun c => T (vapp K c (vcons x ν)))) _).
      refine (drel_equiv _ IH). intro ν. split.
      * intro m. strip_truncations. destruct m as [c t]. refine (tr (c; drel_ext h _ _ _ t)).
        refine (vapp_ext K c c _ _ (fun _ _ => idpath) _). intros [| j]; reflexivity.
      * intro m. strip_truncations. destruct m as [c t]. refine (tr (c; drel_ext h _ _ _ t)).
        refine (vapp_ext K c c _ _ (fun _ _ => idpath) _). intros [| j]; reflexivity.
Defined. (* data: the formula is built *)

(** * 4. Finite choice *)

Theorem hexists_below_iff (n : nat) (P : nat -> (nat -> nat) -> Type)
  : (forall i, i < n -> hexists (P i))
    <-> hexists (fun Φ : nat -> nat -> nat => forall i, i < n -> P i (Φ i)).
Proof.
  split.
  - intro h. exact (choice_below (fun _ => 0) P n h).
  - intros m i l. strip_truncations. destruct m as [Φ p]. exact (tr (Φ i; p i l)).
Qed.

Example hexists_below_example
  : hexists (fun Φ : nat -> nat -> nat => forall i, i < 2 -> Φ i 0 = i)
  := fst (hexists_below_iff 2 (fun i φ => φ 0 = i)) (fun i _ => tr (fun _ => i; idpath)).
