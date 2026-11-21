(** Diophantine logic reduced to one polynomial equation. A
    polynomial ([upoly m]) has unknowns [Fin m] and parameters [nat];
    a single equation ([dsingle]) is a pair of them over some [m],
    holding at [ν] when some values of the unknowns solve it
    ([ds_sem]). Every formula of Diophantine logic becomes one equation
    ([df_single]) equivalent to it ([df_single_spec]), so every
    Diophantine relation is the solvability of one equation
    ([drel_single]); [DioFinite] restricts it to [n] parameters, as an
    [IsDiophantine] relation.

    Original, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022),
    sections 3 and 4, Proposition 4.1, Theorem 4.3, Corollary 4.4 and
    the paragraph after Proposition 4.5, pp. 35:11-35:13. The source
    passes through lists of elementary constraints (section 3) to keep
    the unknowns of [∧] and [∨] disjoint; here the unknowns of the two
    halves are the two blocks of [Fin (m₁ + m₂)], so each connective
    merges two equations into one directly, by [DioConvex]. The
    source's Corollary 4.4 has unknowns [φ : ℕ -> ℕ]; [drel_single],
    with unknowns [Fin m], is the form the paragraph after its
    Proposition 4.5 draws from the two, Proposition 4.5 renaming the
    unknowns that occur into a finite type.

    Contents:
    1. Polynomials with unknowns and parameters
    2. Single equations and the connectives
    3. Formulas to one equation (Theorem 4.3, Corollary 4.4)

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinBlocks.
From Quince.Logic Require Import DioConvex DioLogic.

Local Open Scope nat_scope.

(** * 1. Polynomials with unknowns and parameters *)

Inductive upoly (m : nat) : Type :=
| up_cst : nat -> upoly m
| up_unk : Fin m -> upoly m
| up_par : nat -> upoly m
| up_add : upoly m -> upoly m -> upoly m
| up_mul : upoly m -> upoly m -> upoly m.

Arguments up_cst {m} k.
Arguments up_unk {m} i.
Arguments up_par {m} j.
Arguments up_add {m} p q.
Arguments up_mul {m} p q.

Fixpoint up_eval {m : nat} (p : upoly m) (w : Fin m -> nat) (ν : nat -> nat) : nat
  := match p with
     | up_cst k => k
     | up_unk i => w i
     | up_par j => ν j
     | up_add p q => up_eval p w ν + up_eval q w ν
     | up_mul p q => up_eval p w ν * up_eval q w ν
     end.

Example up_eval_add
  : up_eval (m := 1) (up_add (up_unk (inr tt : Fin 1)) (up_par 1)) (fun _ => 2) (fun j => j) = 3
  := idpath.

(** Unknowns and parameters replaced by polynomials. *)
Fixpoint up_subst {m k : nat} (f : Fin m -> upoly k) (g : nat -> upoly k) (p : upoly m)
  : upoly k
  := match p with
     | up_cst c => up_cst c
     | up_unk i => f i
     | up_par j => g j
     | up_add p q => up_add (up_subst f g p) (up_subst f g q)
     | up_mul p q => up_mul (up_subst f g p) (up_subst f g q)
     end.

Example up_subst_par
  : up_subst (m := 0) (k := 0) Empty_rec (fun j => up_par j.+1) (up_par 0) = up_par 1
  := idpath.

Lemma up_eval_subst {m k : nat} (f : Fin m -> upoly k) (g : nat -> upoly k) (p : upoly m)
  (w : Fin k -> nat) (ν : nat -> nat)
  : up_eval (up_subst f g p) w ν
    = up_eval p (fun i => up_eval (f i) w ν) (fun j => up_eval (g j) w ν).
Proof.
  induction p as [c | i | j | p IHp q IHq | p IHp q IHq]; cbn.
  1-3: reflexivity.
  1-2: exact (ap011 _ IHp IHq).
Qed.

Lemma up_eval_ext {m : nat} (p : upoly m) (w w' : Fin m -> nat) (ν ν' : nat -> nat)
  (hw : forall i, w i = w' i) (hν : forall j, ν j = ν' j)
  : up_eval p w ν = up_eval p w' ν'.
Proof.
  induction p as [c | i | j | p IHp q IHq | p IHp q IHq]; cbn.
  - reflexivity.
  - exact (hw i).
  - exact (hν j).
  - exact (ap011 nat_add IHp IHq).
  - exact (ap011 nat_mul IHp IHq).
Qed.

(** The unknowns moved into the left or right block of [Fin (a + b)]. *)
Definition up_l (a b : nat) : upoly a -> upoly (a + b)
  := up_subst (fun i => up_unk (fin_l a b i)) up_par.

Definition up_r (a b : nat) : upoly b -> upoly (a + b)
  := up_subst (fun i => up_unk (fin_r a b i)) up_par.

Example up_l_par : up_l 1 1 (up_par 3) = up_par 3 := idpath.

Lemma up_eval_l (a b : nat) (p : upoly a) (w : Fin a -> nat) (w' : Fin b -> nat) ν
  : up_eval (up_l a b p) (fin_app a b w w') ν = up_eval p w ν.
Proof.
  unfold up_l. rewrite up_eval_subst.
  exact (up_eval_ext p _ _ _ _ (fin_app_l a b w w') (fun _ => idpath)).
Qed.

Lemma up_eval_r (a b : nat) (p : upoly b) (w : Fin a -> nat) (w' : Fin b -> nat) ν
  : up_eval (up_r a b p) (fin_app a b w w') ν = up_eval p w' ν.
Proof.
  unfold up_r. rewrite up_eval_subst.
  exact (up_eval_ext p _ _ _ _ (fin_app_r a b w w') (fun _ => idpath)).
Qed.

(** * 2. Single equations and the connectives *)

Definition dsingle : Type := {m : nat & (upoly m * upoly m)%type}.

Definition ds_sem (E : dsingle) (ν : nat -> nat) : Type
  := merely {w : Fin E.1 -> nat & up_eval (fst E.2) w ν = up_eval (snd E.2) w ν}.

Example ds_sem_double
  : ds_sem (1; (up_par 0, up_add (up_unk (inr tt : Fin 1)) (up_unk (inr tt : Fin 1)))) (fun _ => 6)
  := tr ((fun _ => 3); idpath).

(** An equation with no unknowns. *)
Lemma ds_sem_atom (p q : upoly 0) (ν : nat -> nat)
  : ds_sem (0; (p, q)) ν <-> up_eval p Empty_rec ν = up_eval q Empty_rec ν.
Proof.
  split.
  - intro s. strip_truncations. destruct s as [w e]. refine (_ @ e @ _).
    1, 2: apply up_eval_ext; [intros [] | intro; reflexivity].
  - intro e. exact (tr (Empty_rec; e)).
Qed.

(** Proposition 4.1 for two pairs: [2p₁q₁ + 2p₂q₂ = p₁² + q₁² + p₂² + q₂²]. *)
Definition dsingle_and (E F : dsingle) : dsingle
  := let p1 := up_l E.1 F.1 (fst E.2) in let q1 := up_l E.1 F.1 (snd E.2) in
     let p2 := up_r E.1 F.1 (fst F.2) in let q2 := up_r E.1 F.1 (snd F.2) in
     (E.1 + F.1; (up_add (up_add (up_mul p1 q1) (up_mul p1 q1))
                         (up_add (up_mul p2 q2) (up_mul p2 q2)),
                  up_add (up_add (up_mul p1 p1) (up_mul q1 q1))
                         (up_add (up_mul p2 p2) (up_mul q2 q2)))).

(** [(p₁ - q₁)(p₂ - q₂) = 0], without subtraction. *)
Definition dsingle_or (E F : dsingle) : dsingle
  := let p1 := up_l E.1 F.1 (fst E.2) in let q1 := up_l E.1 F.1 (snd E.2) in
     let p2 := up_r E.1 F.1 (fst F.2) in let q2 := up_r E.1 F.1 (snd F.2) in
     (E.1 + F.1; (up_add (up_mul p1 p2) (up_mul q1 q2),
                  up_add (up_mul p1 q2) (up_mul q1 p2))).

(** The parameter [0] becomes the new unknown, the last of [Fin (S m)]. *)
Definition dsingle_ex (E : dsingle) : dsingle
  := let f := fun i : Fin E.1 => up_unk (inl i : Fin E.1.+1) in
     let g := fun j => match j with 0 => up_unk (inr tt : Fin E.1.+1) | S j => up_par j end in
     (E.1.+1; (up_subst f g (fst E.2), up_subst f g (snd E.2))).

Example ds_and_size (E F : dsingle) : (dsingle_and E F).1 = E.1 + F.1 := idpath.
Example ds_or_size (E F : dsingle) : (dsingle_or E F).1 = E.1 + F.1 := idpath.
Example ds_ex_size (E : dsingle) : (dsingle_ex E).1 = E.1.+1 := idpath.


(** A valuation of [Fin (a + b)] is its two blocks put together. *)
Local Lemma up_eval_eta {a b : nat} (p : upoly (a + b)) (w : Fin (a + b) -> nat) ν
  : up_eval p w ν
    = up_eval p (fin_app a b (fun i => w (fin_l a b i)) (fun j => w (fin_r a b j))) ν.
Proof.
  exact (up_eval_ext p _ _ _ _ (fun k => (fin_app_eta a b w k)^) (fun _ => idpath)).
Qed.

Local Definition ds_solves (E : dsingle) (w : Fin E.1 -> nat) (ν : nat -> nat) : Type
  := up_eval (fst E.2) w ν = up_eval (snd E.2) w ν.

Local Lemma ds_and_holds (E F : dsingle) w w' ν
  : ds_solves (dsingle_and E F) (fin_app _ _ w w') ν <-> prod (ds_solves E w ν) (ds_solves F w' ν).
Proof.
  unfold ds_solves; cbn. rewrite !up_eval_l, !up_eval_r. apply nat_sq_and.
Qed.

Local Lemma ds_or_holds (E F : dsingle) w w' ν
  : ds_solves (dsingle_or E F) (fin_app _ _ w w') ν <-> (ds_solves E w ν + ds_solves F w' ν)%type.
Proof.
  unfold ds_solves; cbn. rewrite !up_eval_l, !up_eval_r. apply nat_prod_or.
Qed.

Lemma ds_sem_and (E F : dsingle) (ν : nat -> nat)
  : ds_sem (dsingle_and E F) ν <-> prod (ds_sem E ν) (ds_sem F ν).
Proof.
  split.
  - intro s. strip_truncations. destruct s as [w e].
    pose (e' := (up_eval_eta _ w ν)^ @ e @ up_eval_eta _ w ν).
    destruct (fst (ds_and_holds E F _ _ ν) e') as [e1 e2].
    exact (tr ((fun i => w (fin_l _ _ i)); e1), tr ((fun j => w (fin_r _ _ j)); e2)).
  - intros [s1 s2]. strip_truncations. destruct s1 as [w1 e1], s2 as [w2 e2].
    exact (tr (fin_app _ _ w1 w2; snd (ds_and_holds E F w1 w2 ν) (e1, e2))).
Qed.

Lemma ds_sem_or (E F : dsingle) (ν : nat -> nat)
  : ds_sem (dsingle_or E F) ν <-> hor (ds_sem E ν) (ds_sem F ν).
Proof.
  split.
  - intro s. strip_truncations. destruct s as [w e].
    pose (e' := (up_eval_eta _ w ν)^ @ e @ up_eval_eta _ w ν).
    apply tr. destruct (fst (ds_or_holds E F _ _ ν) e') as [e1 | e2].
    + exact (inl (tr ((fun i => w (fin_l _ _ i)); e1))).
    + exact (inr (tr ((fun j => w (fin_r _ _ j)); e2))).
  - intro s. strip_truncations. destruct s as [s | s]; strip_truncations; destruct s as [w e].
    + exact (tr (fin_app _ _ w (fun _ => 0); snd (ds_or_holds E F w _ ν) (inl e))).
    + exact (tr (fin_app _ _ (fun _ => 0) w; snd (ds_or_holds E F _ w ν) (inr e))).
Qed.

Lemma ds_sem_ex (E : dsingle) (ν : nat -> nat)
  : ds_sem (dsingle_ex E) ν <-> hexists (fun n => ds_sem E (vcons n ν)).
Proof.
  assert (h : forall w : Fin E.1.+1 -> nat,
            ds_solves (dsingle_ex E) w ν
            <-> ds_solves E (fun i => w (inl i)) (vcons (w (inr tt)) ν)).
  { intro w. unfold ds_solves; cbn. rewrite !up_eval_subst.
    assert (hν : forall j, up_eval (match j with 0 => up_unk (inr tt : Fin E.1.+1)
                                     | S j => up_par j end) w ν = vcons (w (inr tt)) ν j).
    { intros [|j]; reflexivity. }
    rewrite (up_eval_ext (fst E.2) _ _ _ _ (fun _ => idpath) hν),
      (up_eval_ext (snd E.2) _ _ _ _ (fun _ => idpath) hν).
    exact (idmap, idmap). }
  split.
  - intro s. strip_truncations. destruct s as [w e].
    exact (tr (w (inr tt); tr ((fun i => w (inl i)); fst (h w) e))).
  - intro s. strip_truncations. destruct s as [n s]. strip_truncations. destruct s as [w e].
    exact (tr ((fun i : Fin E.1.+1 => match i with inl i => w i | inr _ => n end);
               snd (h _) e)).
Qed.

(** * 3. Formulas to one equation (Theorem 4.3, Corollary 4.4) *)

Fixpoint df_single (A : dform) : dsingle
  := match A with
     | df_cst i n => (0; (up_par i, up_cst n))
     | df_eq i j => (0; (up_par i, up_par j))
     | df_add i j k => (0; (up_par i, up_add (up_par j) (up_par k)))
     | df_mul i j k => (0; (up_par i, up_mul (up_par j) (up_par k)))
     | df_and A B => dsingle_and (df_single A) (df_single B)
     | df_or A B => dsingle_or (df_single A) (df_single B)
     | df_ex A => dsingle_ex (df_single A)
     end.

Example df_single_eq : df_single (df_eq 0 1) = (0; (up_par 0, up_par 1)) := idpath.

(** [∃y. y = x + x]: one unknown. *)
Example df_single_double : (df_single (df_ex (df_add 0 1 1))).1 = 1 := idpath.

Theorem df_single_spec (A : dform) (ν : nat -> nat) : df_sem A ν <-> ds_sem (df_single A) ν.
Proof.
  revert ν.
  induction A as [i n | i j | i j k | i j k | A IHA B IHB | A IHA B IHB | A IH];
    intro ν.
  1-4: cbn [df_single];
    match goal with |- _ <-> ds_sem (_; (?p, ?q)) _ => exact (iff_inverse (ds_sem_atom p q ν)) end.
  - refine (iff_compose _ (iff_inverse (ds_sem_and _ _ ν))).
    exact (functor_prod (fst (IHA ν)) (fst (IHB ν)), functor_prod (snd (IHA ν)) (snd (IHB ν))).
  - refine (iff_compose _ (iff_inverse (ds_sem_or _ _ ν))).
    exact (Trunc_functor (-1) (functor_sum (fst (IHA ν)) (fst (IHB ν))),
           Trunc_functor (-1) (functor_sum (snd (IHA ν)) (snd (IHB ν)))).
  - refine (iff_compose _ (iff_inverse (ds_sem_ex _ ν))).
    exact (Trunc_functor (-1) (fun s => (s.1; fst (IH (vcons s.1 ν)) s.2)),
           Trunc_functor (-1) (fun s => (s.1; snd (IH (vcons s.1 ν)) s.2))).
Qed.

(** Corollary 4.4 with finitely many unknowns, as in the paragraph after
    Proposition 4.5. *)
Theorem drel_single {R : (nat -> nat) -> Type} (h : Drel R)
  : {E : dsingle & forall ν, R ν <-> ds_sem E ν}.
Proof.
  destruct h as [A hA]. exists (df_single A). intro ν.
  exact (iff_compose (iff_inverse (hA ν)) (df_single_spec A ν)).
Defined. (* data: the equation is read off *)
