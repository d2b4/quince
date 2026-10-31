(** Elementary Diophantine constraints. A constraint ([dcstr]) is one
    of [u = n], [u = v], [u = xᵢ], [u = v + w] and [u = v × w], with
    [u], [v], [w] existential variables, read in a valuation [φ], and
    [xᵢ] a parameter, read in [ν] ([dc_sem]); a list holds when all its
    constraints do ([dcs_sem]). Variables are renamed ([dc_ren]); under
    an existential the parameter [x₀] becomes the variable [0] and the
    others move ([dc_open]); two lists go to the odd and the positive
    even variables ([dc_merge]), whose valuations interleave ([il]).
    A list reads [φ] only below [dcs_bound] ([dcs_sem_bound]).
    [DioElemNormal] reduces every formula of Diophantine logic to such
    a list (Theorem 3.1).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 3, the constraints and their semantics before
    Theorem 3.1, p. 35:11. The source places the variables of two lists
    in consecutive intervals; the odd and even variables here need no
    interval arithmetic.

    Contents:
    1. Constraints and their semantics
    2. Renaming variables
    3. The variables a list reads

    Layer: Logic.
    Dependencies: Logic DioLogic; Hierarchy List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import DioLogic.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Constraints and their semantics *)

Inductive dcstr : Type :=
| dc_cst : nat -> nat -> dcstr
| dc_eq : nat -> nat -> dcstr
| dc_par : nat -> nat -> dcstr
| dc_add : nat -> nat -> nat -> dcstr
| dc_mul : nat -> nat -> nat -> dcstr.

(** [φ] values the existential variables, [ν] the parameters. *)
Definition dc_sem (c : dcstr) (φ ν : nat -> nat) : Type
  := match c with
     | dc_cst u n => φ u = n
     | dc_eq u v => φ u = φ v
     | dc_par u i => φ u = ν i
     | dc_add u v w => φ u = φ v + φ w
     | dc_mul u v w => φ u = φ v * φ w
     end.

Example dc_sem_par : dc_sem (dc_par 0 1) (fun _ => 3) (fun i => i + 2) := idpath.

Fixpoint dcs_sem (l : list dcstr) (φ ν : nat -> nat) : Type
  := match l with
     | nil => Unit
     | c :: l => dc_sem c φ ν * dcs_sem l φ ν
     end.

(** [u₀ = u₁ + u₁], [u₁ = x₀] at [φ = (4, 2)], [ν = (2)]. *)
Example dcs_sem_example
  : dcs_sem [dc_add 0 1 1, dc_par 1 0] (vcons 4 (vcons 2 (fun _ => 0))) (fun _ => 2)
  := (idpath, (idpath, tt)).

Lemma dcs_sem_app (l l' : list dcstr) (φ ν : nat -> nat)
  : dcs_sem (l ++ l') φ ν <-> dcs_sem l φ ν * dcs_sem l' φ ν.
Proof.
  induction l as [|c l IH]; cbn.
  - exact (fun h => (tt, h), snd).
  - split.
    + intros [hc h]. exact ((hc, fst (fst IH h)), snd (fst IH h)).
    + intros [[hc h] h']. exact (hc, snd IH (h, h')).
Qed.

(** * 2. Renaming variables *)

Definition dc_ren (f : nat -> nat) (c : dcstr) : dcstr
  := match c with
     | dc_cst u n => dc_cst (f u) n
     | dc_eq u v => dc_eq (f u) (f v)
     | dc_par u i => dc_par (f u) i
     | dc_add u v w => dc_add (f u) (f v) (f w)
     | dc_mul u v w => dc_mul (f u) (f v) (f w)
     end.

Example dc_ren_example : dc_ren S (dc_add 0 1 2) = dc_add 1 2 3 := idpath.

Lemma dcs_sem_ren (f : nat -> nat) (l : list dcstr) (φ ν : nat -> nat)
  : dcs_sem (list_map (dc_ren f) l) φ ν = dcs_sem l (φ o f) ν.
Proof.
  induction l as [|c l IH]; cbn.
  - reflexivity.
  - rewrite IH. destruct c; reflexivity.
Qed.

(** Under [∃]: the variables move up by one, [x₀] becomes the variable
    [0] and [x₁₊ᵢ] becomes [xᵢ]. *)
Definition dc_open (c : dcstr) : dcstr
  := match c with
     | dc_cst u n => dc_cst (S u) n
     | dc_eq u v => dc_eq (S u) (S v)
     | dc_par u O => dc_eq (S u) O
     | dc_par u (S i) => dc_par (S u) i
     | dc_add u v w => dc_add (S u) (S v) (S w)
     | dc_mul u v w => dc_mul (S u) (S v) (S w)
     end.

Example dc_open_example : (dc_open (dc_par 2 0), dc_open (dc_par 2 3)) = (dc_eq 3 0, dc_par 3 2)
  := idpath.

Lemma dcs_sem_open (l : list dcstr) (φ ν : nat -> nat)
  : dcs_sem (list_map dc_open l) φ ν = dcs_sem l (fun x => φ (S x)) (vcons (φ 0) ν).
Proof.
  induction l as [|c l IH]; cbn.
  - reflexivity.
  - rewrite IH. destruct c as [u n|u v|u [|i]|u v w|u v w]; reflexivity.
Qed.

(** The valuations [f] and [g] interleaved: [f] at the even numbers,
    [g] at the odd ones. *)
Fixpoint il (f g : nat -> nat) (n : nat) : nat
  := match n with O => f O | S n => il g (fun i => f (S i)) n end.

Example il_example : (il (fun i => i) (fun i => 10 + i) 4, il (fun i => i) (fun i => 10 + i) 5)
  = (2, 12) := idpath.

Lemma il_even (x : nat) : forall (f g : nat -> nat), il f g (x + x) = f x.
Proof.
  induction x as [|x IH]; intros f g.
  - reflexivity.
  - change (S x + S x) with (S (x + S x)). rewrite nat_add_succ_r. exact (IH _ _).
Qed.

Lemma il_odd (f g : nat -> nat) (x : nat) : il f g (S (x + x)) = g x.
Proof. exact (il_even x g (fun i => f (S i))). Qed.

(** The two halves of a conjunction: odd and positive even variables. *)
Definition dshift_l (x : nat) : nat := S (x + x).
Definition dshift_r (x : nat) : nat := S (S (x + x)).

Example dshift_example : (dshift_l 2, dshift_r 2) = (5, 6) := idpath.

Lemma dcs_sem_ext (l : list dcstr) (φ φ' ν : nat -> nat) (h : forall x, φ x = φ' x)
  : dcs_sem l φ ν -> dcs_sem l φ' ν.
Proof.
  induction l as [|c l IH]; cbn.
  - exact idmap.
  - intros [hc hl]. refine (_, IH hl).
    destruct c; cbn in *; rewrite <- ?h; exact hc.
Qed.

Definition dc_merge (l l' : list dcstr) : list dcstr
  := list_map (dc_ren dshift_l) l ++ list_map (dc_ren dshift_r) l'.

Lemma dcs_sem_merge (l l' : list dcstr) (φ φ' ν : nat -> nat) (v : nat)
  (h : dcs_sem l φ ν) (h' : dcs_sem l' φ' ν)
  : dcs_sem (dc_merge l l') (vcons v (il φ φ')) ν.
Proof.
  apply (snd (dcs_sem_app _ _ _ _)). rewrite !dcs_sem_ren. split.
  - refine (dcs_sem_ext l φ _ ν _ h). intro x. exact (il_even x φ φ')^.
  - refine (dcs_sem_ext l' φ' _ ν _ h'). intro x. exact (il_odd φ φ' x)^.
Qed.

Lemma dcs_sem_unmerge (l l' : list dcstr) (Φ ν : nat -> nat)
  (h : dcs_sem (dc_merge l l') Φ ν)
  : dcs_sem l (Φ o dshift_l) ν * dcs_sem l' (Φ o dshift_r) ν.
Proof.
  pose proof (fst (dcs_sem_app _ _ _ _) h) as [a b].
  rewrite !dcs_sem_ren in a, b. exact (a, b).
Qed.

(** * 3. The variables a list reads *)

Definition dc_bound (c : dcstr) : nat
  := match c with
     | dc_cst u _ | dc_par u _ => S u
     | dc_eq u v => S (nat_max u v)
     | dc_add u v w | dc_mul u v w => S (nat_max u (nat_max v w))
     end.

Fixpoint dcs_bound (l : list dcstr) : nat
  := match l with nil => 0 | c :: l => nat_max (dc_bound c) (dcs_bound l) end.

Example dcs_bound_example : dcs_bound [dc_add 3 0 1, dc_par 5 1] = 6 := idpath.

Lemma dc_sem_bound (c : dcstr) (φ φ' ν : nat -> nat)
  (h : forall x, x < dc_bound c -> φ x = φ' x)
  : dc_sem c φ ν -> dc_sem c φ' ν.
Proof.
  assert (l1 : forall u v w : nat, u < S (nat_max u (nat_max v w)))
    by (intros; exact (leq_succ (leq_nat_max_l _ _))).
  assert (l2 : forall u v w : nat, v < S (nat_max u (nat_max v w)))
    by (intros; exact (leq_succ (leq_trans (leq_nat_max_l v w) (leq_nat_max_r _ _)))).
  assert (l3 : forall u v w : nat, w < S (nat_max u (nat_max v w)))
    by (intros; exact (leq_succ (leq_trans (leq_nat_max_r v w) (leq_nat_max_r _ _)))).
  destruct c as [u n|u v|u i|u v w|u v w]; cbn in *; intro e.
  - rewrite <- (h u (leq_refl _)). exact e.
  - rewrite <- (h u (leq_succ (leq_nat_max_l _ _))), <- (h v (leq_succ (leq_nat_max_r _ _))).
    exact e.
  - rewrite <- (h u (leq_refl _)). exact e.
  - rewrite <- (h u (l1 u v w)), <- (h v (l2 u v w)), <- (h w (l3 u v w)). exact e.
  - rewrite <- (h u (l1 u v w)), <- (h v (l2 u v w)), <- (h w (l3 u v w)). exact e.
Qed.

(** A list reads [φ] only below [dcs_bound]. *)
Theorem dcs_sem_bound (l : list dcstr) (φ φ' ν : nat -> nat)
  (h : forall x, x < dcs_bound l -> φ x = φ' x)
  : dcs_sem l φ ν -> dcs_sem l φ' ν.
Proof.
  induction l as [|c l IH]; cbn in *.
  - exact idmap.
  - intros [hc hl]. split.
    + refine (dc_sem_bound c φ φ' ν _ hc). intros x hx.
      exact (h x (lt_lt_leq_trans hx (leq_nat_max_l _ _))).
    + refine (IH _ hl). intros x hx.
      exact (h x (lt_lt_leq_trans hx (leq_nat_max_r _ _))).
Qed.
