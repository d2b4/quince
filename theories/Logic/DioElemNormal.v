(** Every formula of Diophantine logic is equivalent to the
    satisfiability of a list of elementary constraints ([df_elem],
    Theorem 3.1), and so is every Diophantine relation ([drel_elem]).

    The proof computes a representation ([drep], Definition 3.2): a
    list that is always satisfiable and a reference variable that is
    [0] exactly when the relation holds. An atom [s = t] adds [u₃ = u₀ +
    u₁], [u₂ = u₀ + s], [u₂ = u₁ + t] with reference [u₃] ([drep_eq]).
    The reference of [A ∧ B] is the sum of those of [A] and [B], that of
    [A ∨ B] their product, and under [∃] the parameter [x₀] becomes a
    variable (Lemma 3.3). The bound [n ≤ 8|A|] of Lemma 3.3 is not
    kept, nor are the interval of Definition 3.2's item (2) and the
    parameter [a] of Lemma 3.3: the odd and even variables of
    [DioElem] need no interval; [DioElemIntervalRep] proves Lemma 3.3
    with all three. Satisfiability is the truncated
    [hexists] in [drep], [df_elem] and [drel_elem].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 3, Theorem 3.1, Definition 3.2 and Lemma 3.3,
    pp. 35:11-35:12.

    Contents:
    1. Representations (Definition 3.2)
    2. Atoms
    3. Conjunction, disjunction and the existential (Lemma 3.3)
    4. Theorem 3.1

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import DioLogic DioElem.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Representations (Definition 3.2) *)

(** A list that some [φ] always satisfies, and a reference variable
    that some such [φ] sets to [0] exactly when [R] holds. *)
Definition drep (R : (nat -> nat) -> Type) : Type
  := {l : list dcstr & {r : nat &
       ((forall ν, {φ : nat -> nat & dcs_sem l φ ν})
        * (forall ν, R ν <-> hexists (fun φ => (φ r = 0) * dcs_sem l φ ν)))%type}}.

(** * 2. Atoms *)

Lemma nat_add_eq_zero {x y : nat} (h : x + y = 0) : (x = 0) * (y = 0).
Proof. exact ((equiv_nat_add_zero x y)^-1%equiv h). Qed.

Lemma nat_mul_eq_zero {x y : nat} (h : x * y = 0) : ((x = 0) + (y = 0))%type.
Proof.
  destruct x as [|x].
  - exact (inl idpath).
  - destruct y as [|y].
    + exact (inr idpath).
    + exact (Empty_rec (neq_nat_zero_succ _ h^)).
Qed.

(** An equation [s = t] from a list [l₀] that is always satisfiable
    and gives [s] at [p] and [t] at [q]: with [u₀], [u₁], [u₂] and the
    reference [u₃], add [u₃ = u₀ + u₁], [u₂ = u₀ + p], [u₂ = u₁ + q]. *)
Lemma drep_eq (l : list dcstr) (p q : nat) (s t : (nat -> nat) -> nat)
  (sat : forall ν, {φ : nat -> nat & dcs_sem l φ ν})
  (val : forall φ ν, dcs_sem l φ ν -> ((φ p = s ν) * (φ q = t ν))%type)
  : drep (fun ν => s ν = t ν).
Proof.
  exists (dc_add 3 0 1 :: dc_add 2 0 (4 + p) :: dc_add 2 1 (4 + q)
          :: list_map (dc_ren (fun x => 4 + x)) l).
  exists 3. split.
  - intro ν. destruct (sat ν) as [φ hφ].
    exists (vcons (φ q) (vcons (φ p) (vcons (φ q + φ p) (vcons (φ q + φ p) φ)))).
    cbn. rewrite dcs_sem_ren.
    exact (idpath, (idpath, (nat_add_comm _ _, hφ))).
  - intro ν. split.
    + intro e. destruct (sat ν) as [φ hφ]. apply tr.
      exists (vcons 0 (vcons 0 (vcons (φ p) (vcons 0 φ)))).
      cbn. rewrite dcs_sem_ren.
      refine (idpath, (idpath, (idpath, (_, hφ)))).
      destruct (val φ ν hφ) as [ep et]. exact (ep @ e @ et^).
    + intro m. strip_truncations. destruct m as [φ [z [e3 [e2 [e2' h]]]]].
      cbn in h. rewrite dcs_sem_ren in h.
      destruct (val _ ν h) as [ep et].
      destruct (nat_add_eq_zero (e3^ @ z)) as [z0 z1].
      refine (ep^ @ _ @ et). cbn in e2, e2'. rewrite z0 in e2. rewrite z1 in e2'.
      exact (e2^ @ e2').
Defined. (* data: the list and the reference are read off *)

Definition drep_cst (i n : nat) : drep (fun ν => ν i = n)
  := drep_eq [dc_par 0 i, dc_cst 1 n] 0 1 (fun ν => ν i) (fun _ => n)
       (fun ν => (vcons (ν i) (vcons n (fun _ => 0)); (idpath, (idpath, tt))))
       (fun φ ν h => (fst h, fst (snd h))).

Definition drep_eqv (i j : nat) : drep (fun ν => ν i = ν j)
  := drep_eq [dc_par 0 i, dc_par 1 j] 0 1 (fun ν => ν i) (fun ν => ν j)
       (fun ν => (vcons (ν i) (vcons (ν j) (fun _ => 0)); (idpath, (idpath, tt))))
       (fun φ ν h => (fst h, fst (snd h))).

Lemma drep_add (i j k : nat) : drep (fun ν => ν i = ν j + ν k).
Proof.
  refine (drep_eq [dc_par 0 i, dc_par 1 j, dc_par 2 k, dc_add 3 1 2] 0 3
            (fun ν => ν i) (fun ν => ν j + ν k) _ _).
  - intro ν. exists (vcons (ν i) (vcons (ν j) (vcons (ν k) (vcons (ν j + ν k) (fun _ => 0))))).
    exact (idpath, (idpath, (idpath, (idpath, tt)))).
  - intros φ ν [e0 [e1 [e2 [e3 _]]]]. cbn in *. refine (e0, _).
    rewrite e3, e1, e2. reflexivity.
Defined. (* data: the list is read off *)

Lemma drep_mul (i j k : nat) : drep (fun ν => ν i = ν j * ν k).
Proof.
  refine (drep_eq [dc_par 0 i, dc_par 1 j, dc_par 2 k, dc_mul 3 1 2] 0 3
            (fun ν => ν i) (fun ν => ν j * ν k) _ _).
  - intro ν. exists (vcons (ν i) (vcons (ν j) (vcons (ν k) (vcons (ν j * ν k) (fun _ => 0))))).
    exact (idpath, (idpath, (idpath, (idpath, tt)))).
  - intros φ ν [e0 [e1 [e2 [e3 _]]]]. cbn in *. refine (e0, _).
    rewrite e3, e1, e2. reflexivity.
Defined. (* data: the list is read off *)

(** * 3. Conjunction, disjunction and the existential (Lemma 3.3) *)

Lemma drep_and {R S : (nat -> nat) -> Type} (hR : drep R) (hS : drep S)
  : drep (fun ν => (R ν * S ν)%type).
Proof.
  destruct hR as [l [r [sat spec]]], hS as [l' [r' [sat' spec']]].
  exists (dc_add 0 (dshift_l r) (dshift_r r') :: dc_merge l l'). exists 0. split.
  - intro ν. destruct (sat ν) as [φ hφ], (sat' ν) as [φ' hφ'].
    exists (vcons (φ r + φ' r') (il φ φ')). refine (_, dcs_sem_merge _ _ _ _ _ _ hφ hφ').
    exact (ap011 nat_add (il_even r φ φ') (il_odd φ φ' r'))^.
  - intro ν. split.
    + intros [x y]. pose proof (fst (spec ν) x) as m. pose proof (fst (spec' ν) y) as m'.
      strip_truncations. destruct m as [φ [z h]], m' as [φ' [z' h']]. apply tr.
      exists (vcons 0 (il φ φ')). refine (idpath, (_, dcs_sem_merge _ _ _ _ _ _ h h')).
      exact (ap011 nat_add (il_even r φ φ' @ z) (il_odd φ φ' r' @ z'))^.
    + intro m. split; [apply (snd (spec ν)) | apply (snd (spec' ν))];
        refine (Trunc_functor (-1) _ m); intros [Φ [z [e h]]];
        destruct (dcs_sem_unmerge _ _ _ _ h) as [a b];
        destruct (nat_add_eq_zero (e^ @ z)) as [z0 z1].
      * exact (Φ o dshift_l; (z0, a)).
      * exact (Φ o dshift_r; (z1, b)).
Defined. (* data: the list is read off *)

Lemma drep_or {R S : (nat -> nat) -> Type} (hR : drep R) (hS : drep S)
  : drep (fun ν => hor (R ν) (S ν)).
Proof.
  destruct hR as [l [r [sat spec]]], hS as [l' [r' [sat' spec']]].
  exists (dc_mul 0 (dshift_l r) (dshift_r r') :: dc_merge l l'). exists 0. split.
  - intro ν. destruct (sat ν) as [φ hφ], (sat' ν) as [φ' hφ'].
    exists (vcons (φ r * φ' r') (il φ φ')). refine (_, dcs_sem_merge _ _ _ _ _ _ hφ hφ').
    exact (ap011 nat_mul (il_even r φ φ') (il_odd φ φ' r'))^.
  - intro ν. split.
    + intro hxy. strip_truncations. destruct hxy as [x|y].
      * pose proof (fst (spec ν) x) as m. strip_truncations. destruct m as [φ [z h]].
        destruct (sat' ν) as [φ' h']. apply tr.
        exists (vcons 0 (il φ φ')). refine (idpath, (_, dcs_sem_merge _ _ _ _ _ _ h h')).
        exact (ap011 nat_mul (il_even r φ φ' @ z) (il_odd φ φ' r'))^.
      * pose proof (fst (spec' ν) y) as m'. strip_truncations. destruct m' as [φ' [z' h']].
        destruct (sat ν) as [φ h]. apply tr.
        exists (vcons 0 (il φ φ')). refine (idpath, (_, dcs_sem_merge _ _ _ _ _ _ h h')).
        exact (ap011 nat_mul (il_even r φ φ') (il_odd φ φ' r' @ z') @ nat_mul_zero_r _)^.
    + intro m. strip_truncations. destruct m as [Φ [z [e h]]].
      destruct (dcs_sem_unmerge _ _ _ _ h) as [a b]. apply tr.
      destruct (nat_mul_eq_zero (e^ @ z)) as [z0|z1].
      * exact (inl (snd (spec ν) (tr (Φ o dshift_l; (z0, a))))).
      * exact (inr (snd (spec' ν) (tr (Φ o dshift_r; (z1, b))))).
Defined. (* data: the list is read off *)

Lemma drep_ex {T : (nat -> nat) -> Type} (h : drep T)
  : drep (fun ν => hexists (fun y => T (vcons y ν))).
Proof.
  destruct h as [l [r [sat spec]]].
  exists (list_map dc_open l). exists (S r). split.
  - intro ν. destruct (sat (vcons 0 ν)) as [φ hφ].
    exists (vcons 0 φ). rewrite dcs_sem_open. exact hφ.
  - intro ν. split.
    + intro m. strip_truncations. destruct m as [y x].
      pose proof (fst (spec (vcons y ν)) x) as m. strip_truncations. destruct m as [φ [z hφ]].
      apply tr. exists (vcons y φ). rewrite dcs_sem_open. exact (z, hφ).
    + intro m. strip_truncations. destruct m as [Φ [z hΦ]].
      rewrite dcs_sem_open in hΦ. apply tr. exists (Φ 0).
      exact (snd (spec _) (tr (fun x => Φ (S x); (z, hΦ)))).
Defined. (* data: the list is read off *)

(** * 4. Theorem 3.1 *)

Fixpoint df_rep (A : dform) : drep (df_sem A)
  := match A with
     | df_cst i n => drep_cst i n
     | df_eq i j => drep_eqv i j
     | df_add i j k => drep_add i j k
     | df_mul i j k => drep_mul i j k
     | df_and A B => drep_and (df_rep A) (df_rep B)
     | df_or A B => drep_or (df_rep A) (df_rep B)
     | df_ex A => drep_ex (df_rep A)
     end.

(** [x₀ = x₁] becomes [u₃ = u₀ + u₁], [u₂ = u₀ + u₄], [u₂ = u₁ + u₅],
    [u₄ = x₀], [u₅ = x₁] with reference [u₃]. *)
Example df_rep_eq
  : ((df_rep (df_eq 0 1)).1, (df_rep (df_eq 0 1)).2.1)
    = ([dc_add 3 0 1, dc_add 2 0 4, dc_add 2 1 5, dc_par 4 0, dc_par 5 1], 3)
  := idpath.

Theorem df_elem (A : dform)
  : {l : list dcstr & forall ν, df_sem A ν <-> hexists (fun φ => dcs_sem l φ ν)}.
Proof.
  destruct (df_rep A) as [l [r [_ spec]]].
  exact (dc_cst r 0 :: l; spec).
Defined. (* data: the list is read off *)

Theorem drel_elem {R : (nat -> nat) -> Type} (h : Drel R)
  : {l : list dcstr & forall ν, R ν <-> hexists (fun φ => dcs_sem l φ ν)}.
Proof.
  destruct h as [A hA]. exists (df_elem A).1. intro ν.
  exact (iff_compose (iff_inverse (hA ν)) ((df_elem A).2 ν)).
Defined. (* data: the list is read off *)

Example df_elem_bound : dcs_bound (df_elem (df_eq 0 1)).1 = 6 := idpath.
