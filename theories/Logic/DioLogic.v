(** Diophantine logic. Its formulas ([dform]) are atoms [x = n],
    [x = y], [x = y + z] and [x = y × z] between variables, combined
    with [∧], [∨] and [∃], over valuations [nat -> nat] in de Bruijn
    style ([df_sem]). A relation on valuations is Diophantine ([Drel])
    when some formula is equivalent to it. Diophantine relations are closed under [∧], [∨], [∃], equivalence
    and renaming (Proposition 2.2); Diophantine functions are in
    [DioFun].

    Original, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022),
    section 2.2, Definition 2.1 and Proposition 2.2, pp. 35:6-35:7.
    Relations are [Type]-valued; [∨] and [∃] are truncated.

    Contents:
    1. Formulas and their semantics
    2. Renaming
    3. Diophantine relations (Proposition 2.2)

    Layer: Logic.
    Dependencies: HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.

Local Open Scope nat_scope.

(** * 1. Formulas and their semantics *)

Inductive dform : Type :=
| df_cst : nat -> nat -> dform
| df_eq : nat -> nat -> dform
| df_add : nat -> nat -> nat -> dform
| df_mul : nat -> nat -> nat -> dform
| df_and : dform -> dform -> dform
| df_or : dform -> dform -> dform
| df_ex : dform -> dform.

(** [n · ν]: [n] pushed ahead of [ν]. *)
Definition vcons (n : nat) (ν : nat -> nat) : nat -> nat
  := fun i => match i with 0 => n | S i => ν i end.

Example vcons_one : vcons 5 (fun i => i) 1 = 0 := idpath.

Fixpoint df_sem (A : dform) (ν : nat -> nat) : Type
  := match A with
     | df_cst i n => ν i = n
     | df_eq i j => ν i = ν j
     | df_add i j k => ν i = ν j + ν k
     | df_mul i j k => ν i = ν j * ν k
     | df_and A B => df_sem A ν * df_sem B ν
     | df_or A B => hor (df_sem A ν) (df_sem B ν)
     | df_ex A => hexists (fun n => df_sem A (vcons n ν))
     end.

Example df_sem_add : df_sem (df_add 0 1 2) (fun i => i) = (0 = 1 + 2) := idpath.

(** [∃y. y = x + x] at [x := 3], [y] the first variable. *)
Example df_sem_double : df_sem (df_ex (df_add 0 1 1)) (fun _ => 3)
  := tr (6; idpath).

Lemma df_sem_ext (A : dform) (ν μ : nat -> nat) (h : forall i, ν i = μ i)
  : df_sem A ν -> df_sem A μ.
Proof.
  revert ν μ h.
  induction A as [i n | i j | i j k | i j k | A IHA B IHB | A IHA B IHB | A IH];
    intros ν μ h s; cbn in s |- *.
  - exact ((h i)^ @ s).
  - exact ((h i)^ @ s @ h j).
  - exact ((h i)^ @ s @ ap011 nat_add (h j) (h k)).
  - exact ((h i)^ @ s @ ap011 nat_mul (h j) (h k)).
  - exact (IHA ν μ h (fst s), IHB ν μ h (snd s)).
  - strip_truncations. apply tr. destruct s as [s | s].
    + exact (inl (IHA ν μ h s)).
    + exact (inr (IHB ν μ h s)).
  - strip_truncations. destruct s as [n s]. apply tr. exists n.
    refine (IH _ _ _ s). intros [|i]; [reflexivity | exact (h i)].
Qed.

Lemma df_sem_ext_iff (A : dform) (ν μ : nat -> nat) (h : forall i, ν i = μ i)
  : df_sem A ν <-> df_sem A μ.
Proof.
  exact (df_sem_ext A ν μ h, df_sem_ext A μ ν (fun i => (h i)^)).
Qed.

(** * 2. Renaming *)

(** A renaming under one more binder. *)
Definition vlift (ρ : nat -> nat) : nat -> nat
  := fun i => match i with 0 => 0 | S i => S (ρ i) end.

Example vlift_one : vlift (fun i => i + 2) 1 = 3 := idpath.

Fixpoint df_ren (ρ : nat -> nat) (A : dform) : dform
  := match A with
     | df_cst i n => df_cst (ρ i) n
     | df_eq i j => df_eq (ρ i) (ρ j)
     | df_add i j k => df_add (ρ i) (ρ j) (ρ k)
     | df_mul i j k => df_mul (ρ i) (ρ j) (ρ k)
     | df_and A B => df_and (df_ren ρ A) (df_ren ρ B)
     | df_or A B => df_or (df_ren ρ A) (df_ren ρ B)
     | df_ex A => df_ex (df_ren (vlift ρ) A)
     end.

Example df_ren_ex : df_ren S (df_ex (df_eq 0 1)) = df_ex (df_eq 0 2) := idpath.

Lemma df_sem_ren (ρ : nat -> nat) (A : dform) (ν : nat -> nat)
  : df_sem (df_ren ρ A) ν <-> df_sem A (ν o ρ).
Proof.
  revert ρ ν.
  induction A as [i n | i j | i j k | i j k | A IHA B IHB | A IHA B IHB | A IH];
    intros ρ ν; cbn.
  - exact (idmap, idmap).
  - exact (idmap, idmap).
  - exact (idmap, idmap).
  - exact (idmap, idmap).
  - exact (functor_prod (fst (IHA ρ ν)) (fst (IHB ρ ν)),
           functor_prod (snd (IHA ρ ν)) (snd (IHB ρ ν))).
  - exact (Trunc_functor (-1) (functor_sum (fst (IHA ρ ν)) (fst (IHB ρ ν))),
           Trunc_functor (-1) (functor_sum (snd (IHA ρ ν)) (snd (IHB ρ ν)))).
  - assert (h : forall n, df_sem (df_ren (vlift ρ) A) (vcons n ν)
                          <-> df_sem A (vcons n (ν o ρ))).
    { intro n. refine (iff_compose (IH (vlift ρ) (vcons n ν)) _).
      apply df_sem_ext_iff. intros [|i]; reflexivity. }
    exact (Trunc_functor (-1) (fun s => (s.1; fst (h s.1) s.2)),
           Trunc_functor (-1) (fun s => (s.1; snd (h s.1) s.2))).
Qed.

(** * 3. Diophantine relations (Proposition 2.2) *)

(** Definition 2.1. *)
Definition Drel (R : (nat -> nat) -> Type) : Type
  := {A : dform & forall ν, df_sem A ν <-> R ν}.

Example drel_df_sem (A : dform) : Drel (df_sem A) := (A; fun ν => (idmap, idmap)).

Lemma drel_and {R S : (nat -> nat) -> Type} (hR : Drel R) (hS : Drel S)
  : Drel (fun ν => (R ν * S ν)%type).
Proof.
  destruct hR as [A hA], hS as [B hB]. exists (df_and A B). intro ν.
  exact (functor_prod (fst (hA ν)) (fst (hB ν)), functor_prod (snd (hA ν)) (snd (hB ν))).
Defined. (* data: the formula is read off *)

Lemma drel_or {R S : (nat -> nat) -> Type} (hR : Drel R) (hS : Drel S)
  : Drel (fun ν => hor (R ν) (S ν)).
Proof.
  destruct hR as [A hA], hS as [B hB]. exists (df_or A B). intro ν.
  exact (Trunc_functor (-1) (functor_sum (fst (hA ν)) (fst (hB ν))),
         Trunc_functor (-1) (functor_sum (snd (hA ν)) (snd (hB ν)))).
Defined. (* data: the formula is read off *)

(** The quantified variable is [0]; the others move down by one. *)
Lemma drel_ex (T : nat -> (nat -> nat) -> Type) (h : Drel (fun ν => T (ν 0) (fun i => ν (S i))))
  : Drel (fun ν => hexists (fun u => T u ν)).
Proof.
  destruct h as [A hA]. exists (df_ex A). intro ν.
  exact (Trunc_functor (-1) (fun s => (s.1; fst (hA (vcons s.1 ν)) s.2)),
         Trunc_functor (-1) (fun s => (s.1; snd (hA (vcons s.1 ν)) s.2))).
Defined. (* data: the formula is read off *)

Lemma drel_equiv {R S : (nat -> nat) -> Type} (e : forall ν, S ν <-> R ν) (h : Drel R)
  : Drel S.
Proof.
  destruct h as [A hA]. exists A. intro ν. exact (iff_compose (hA ν) (iff_inverse (e ν))).
Defined. (* data: the formula is kept *)

Lemma drel_ren {R : (nat -> nat) -> Type} (ρ : nat -> nat) (h : Drel R)
  : Drel (fun ν => R (ν o ρ)).
Proof.
  destruct h as [A hA]. exists (df_ren ρ A). intro ν.
  exact (iff_compose (df_sem_ren ρ A ν) (hA (ν o ρ))).
Defined. (* data: the formula is renamed *)
