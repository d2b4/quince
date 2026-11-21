(** Lists of elementary constraints reduced to one equation, by the
    source's route. Proposition 4.1 for any list of pairs: [Σ 2pᵢqᵢ =
    Σ (pᵢ² + qᵢ²)] exactly when every [pᵢ = qᵢ] ([nat_sq_list]).
    Polynomials over unknowns and parameters both indexed by ℕ
    ([npoly]) give single equations ([nsingle]), and a list of
    elementary constraints of [DioElem] becomes one ([dcs_single]),
    equivalent to it at every valuation (Theorem 4.3,
    [dcs_single_spec]), each side of size at most [12 · length + 1]
    ([dcs_single_size]). With Theorem 3.1 ([drel_elem]) every
    Diophantine relation is the solvability of one such equation in
    [φ : ℕ -> ℕ] (Corollary 4.4, [drel_nsingle]), and the unknowns
    that occur are renamed into [Fin n] (Proposition 4.5,
    [ns_fin_spec]), giving [DioSingle]'s finite form
    ([drel_single_elem]).

    Original, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 4, Proposition 4.1, Definition 4.2, Theorem
    4.3, Corollary 4.4 and Proposition 4.5, pp. 35:12-35:13. The
    source's polynomials take the types of unknowns and parameters as
    arguments; here [npoly] fixes both to ℕ and [DioSingle]'s [upoly n]
    has unknowns [Fin n], the two instances the results use.
    Proposition 4.5 keeps the parameters ℕ, where the source allows
    any type. The source's proof of Proposition 4.1 (its Appendix D)
    is not followed: each pair's [p² + q²] is written as [2pq] plus a
    square ([DioConvex]). The size of [E] linear in the length of the
    list, which the proof of Theorem 4.3 mentions, is a bound on each
    side ([dcs_single_size]); the degree bound mentioned there, the size
    bound of Corollary 4.4 and the size kept by Proposition 4.5 are not
    proved.

    Contents:
    1. Proposition 4.1 for a list of pairs
    2. Polynomials over ℕ-indexed unknowns (Definition 4.2)
    3. Constraints to one equation (Theorem 4.3)
    4. Diophantine relations (Corollary 4.4)
    5. Unknowns cut down to [Fin n] (Proposition 4.5)

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Fin FinNat.
From Quince.Combinatorics Require Import NatNormalize.
From Quince.Logic Require Import DioConvex DioLogic DioElem DioElemNormal DioSingle DioFinite.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Proposition 4.1 for a list of pairs *)

(** [Σ 2pᵢqᵢ], with [2pq] written [pq + pq]. *)
Fixpoint sum_dbl (l : list (nat * nat)) : nat
  := match l with
     | nil => 0
     | e :: l => (fst e * snd e + fst e * snd e) + sum_dbl l
     end.

(** [Σ (pᵢ² + qᵢ²)]. *)
Fixpoint sum_sq (l : list (nat * nat)) : nat
  := match l with
     | nil => 0
     | e :: l => (fst e * fst e + snd e * snd e) + sum_sq l
     end.

Definition pairs_eq (l : list (nat * nat)) : Type := for_all (fun e => fst e = snd e) l.

Example sum_dbl_sq_example : (sum_dbl [(1, 2), (3, 3)], sum_sq [(1, 2), (3, 3)]) = (22, 23)
  := idpath.

Example pairs_eq_example : pairs_eq [(2, 2), (0, 0)] := (idpath, (idpath, tt)).

(** [Σ (pᵢ² + qᵢ²)] exceeds [Σ 2pᵢqᵢ] by a sum of squares, which is
    [0] only when every [pᵢ = qᵢ]. *)
Lemma sum_sq_gap (l : list (nat * nat))
  : {d : nat & prod (sum_sq l = sum_dbl l + d) (d = 0 -> pairs_eq l)}.
Proof.
  induction l as [|[p q] l [D [hD hz]]].
  - exists 0. exact (idpath, fun _ => tt).
  - destruct (nat_sq_split p q) as [e [he hp]].
    exists (e * e + D). split.
    + change ((p * p + q * q) + sum_sq l = ((p * q + p * q) + sum_dbl l) + (e * e + D)).
      rewrite he, hD. nat_norm.
    + intro z. destruct (nat_add_eq_zero z) as [z1 z2]. split.
      * apply hp. destruct (nat_mul_eq_zero z1) as [a | a]; exact a.
      * exact (hz z2).
Qed.

(** Proposition 4.1. *)
Theorem nat_sq_list (l : list (nat * nat)) : sum_dbl l = sum_sq l <-> pairs_eq l.
Proof.
  split.
  - destruct (sum_sq_gap l) as [d [hd hz]]. intro h. apply hz.
    apply (isinj_nat_add_l (sum_dbl l)). exact ((h @ hd)^ @ (nat_add_zero_r _)^).
  - induction l as [|[p q] l IH].
    + intros _. reflexivity.
    + intros [e hl]. cbn in e. destruct e.
      change ((p * p + p * p) + sum_dbl l = (p * p + p * p) + sum_sq l).
      exact (ap (nat_add _) (IH hl)).
Qed.

(** * 2. Polynomials over ℕ-indexed unknowns (Definition 4.2) *)

(** [Dpoly(ℕ, ℕ)]: unknowns [np_unk u], read in [φ], and parameters
    [np_par j], read in [ν]. *)
Inductive npoly : Type :=
| np_cst : nat -> npoly
| np_unk : nat -> npoly
| np_par : nat -> npoly
| np_add : npoly -> npoly -> npoly
| np_mul : npoly -> npoly -> npoly.

Fixpoint np_eval (p : npoly) (φ ν : nat -> nat) : nat
  := match p with
     | np_cst k => k
     | np_unk u => φ u
     | np_par j => ν j
     | np_add p q => np_eval p φ ν + np_eval q φ ν
     | np_mul p q => np_eval p φ ν * np_eval q φ ν
     end.

Example np_eval_example
  : np_eval (np_add (np_unk 0) (np_mul (np_par 1) (np_cst 3))) (fun _ => 2) (fun j => j) = 5
  := idpath.

Fixpoint npoly_size (p : npoly) : nat
  := match p with
     | np_cst _ | np_unk _ | np_par _ => 1
     | np_add p q | np_mul p q => S (npoly_size p + npoly_size q)
     end.

Example np_size_example : npoly_size (np_add (np_unk 0) (np_mul (np_par 1) (np_cst 3))) = 5
  := idpath.

(** [Dsingle(ℕ, ℕ)]: a pair of polynomials, holding at [φ] and [ν]
    when its sides agree there. *)
Definition nsingle : Type := npoly * npoly.

Definition ns_sem (E : nsingle) (φ ν : nat -> nat) : Type
  := np_eval (fst E) φ ν = np_eval (snd E) φ ν.

Example ns_sem_example : ns_sem (np_unk 0, np_par 0) (fun _ => 4) (fun _ => 4) := idpath.

(** * 3. Constraints to one equation (Theorem 4.3) *)

(** Each constraint as an equation between polynomials. *)
Definition dc_pair (c : dcstr) : nsingle
  := match c with
     | dc_cst u n => (np_unk u, np_cst n)
     | dc_eq u v => (np_unk u, np_unk v)
     | dc_par u i => (np_unk u, np_par i)
     | dc_add u v w => (np_unk u, np_add (np_unk v) (np_unk w))
     | dc_mul u v w => (np_unk u, np_mul (np_unk v) (np_unk w))
     end.

Example dc_pair_example : dc_pair (dc_add 0 1 2) = (np_unk 0, np_add (np_unk 1) (np_unk 2))
  := idpath.

Lemma dc_pair_iff (c : dcstr) (φ ν : nat -> nat) : dc_sem c φ ν <-> ns_sem (dc_pair c) φ ν.
Proof. destruct c; exact (idmap, idmap). Qed.

(** The two sides of Proposition 4.1 as polynomials. *)
Fixpoint np_dbl (l : list nsingle) : npoly
  := match l with
     | nil => np_cst 0
     | e :: l => np_add (np_add (np_mul (fst e) (snd e)) (np_mul (fst e) (snd e))) (np_dbl l)
     end.

Fixpoint np_sq (l : list nsingle) : npoly
  := match l with
     | nil => np_cst 0
     | e :: l => np_add (np_add (np_mul (fst e) (fst e)) (np_mul (snd e) (snd e))) (np_sq l)
     end.

Definition dcs_single (l : list dcstr) : nsingle
  := (np_dbl (list_map dc_pair l), np_sq (list_map dc_pair l)).

Example dcs_single_example
  : dcs_single [dc_par 0 1]
    = (np_add (np_add (np_mul (np_unk 0) (np_par 1)) (np_mul (np_unk 0) (np_par 1))) (np_cst 0),
       np_add (np_add (np_mul (np_unk 0) (np_unk 0)) (np_mul (np_par 1) (np_par 1))) (np_cst 0))
  := idpath.

(** The values of the two sides of each equation. *)
Definition ns_vals (l : list nsingle) (φ ν : nat -> nat) : list (nat * nat)
  := list_map (fun e => (np_eval (fst e) φ ν, np_eval (snd e) φ ν)) l.

Lemma np_eval_dbl (l : list nsingle) (φ ν : nat -> nat)
  : np_eval (np_dbl l) φ ν = sum_dbl (ns_vals l φ ν).
Proof.
  induction l as [|e l IH]; [reflexivity |]. exact (ap (nat_add _) IH).
Qed.

Lemma np_eval_sq (l : list nsingle) (φ ν : nat -> nat)
  : np_eval (np_sq l) φ ν = sum_sq (ns_vals l φ ν).
Proof.
  induction l as [|e l IH]; [reflexivity |]. exact (ap (nat_add _) IH).
Qed.

Lemma pairs_eq_dcs (l : list dcstr) (φ ν : nat -> nat)
  : pairs_eq (ns_vals (list_map dc_pair l) φ ν) <-> dcs_sem l φ ν.
Proof.
  induction l as [|c l IH]; [exact (idmap, idmap) |].
  split; intros [a b].
  - exact (snd (dc_pair_iff c φ ν) a, fst IH b).
  - exact (fst (dc_pair_iff c φ ν) a, snd IH b).
Qed.

(** Theorem 4.3. *)
Theorem dcs_single_spec (l : list dcstr) (φ ν : nat -> nat)
  : ns_sem (dcs_single l) φ ν <-> dcs_sem l φ ν.
Proof.
  unfold ns_sem, dcs_single; cbn. rewrite np_eval_dbl, np_eval_sq.
  exact (iff_compose (nat_sq_list _) (pairs_eq_dcs l φ ν)).
Qed.

(** Each constraint adds at most [12] to either side: the size is
    linear in the length of the list, as the proof of Theorem 4.3
    says. *)
Theorem dcs_single_size (l : list dcstr)
  : (npoly_size (fst (dcs_single l)) <= length l * 12 + 1)
    * (npoly_size (snd (dcs_single l)) <= length l * 12 + 1).
Proof.
  assert (st : forall k r R, k <= 11 -> r <= R -> (k + r).+1 <= 12 + R)
    by (intros k r R hk h; exact (nat_add_monotone (n := k.+1) (leq_succ hk) h)).
  unfold dcs_single; cbn [fst snd].
  induction l as [|c l [IH1 IH2]]; [exact (leq_refl _, leq_refl _) |].
  change (length (c :: l) * 12 + 1) with (12 + (length l * 12 + 1)).
  destruct c; cbn [list_map np_dbl np_sq dc_pair fst snd npoly_size]; split;
    (apply st; [cbn; repeat apply leq_succ; exact (leq_zero_l _) | first [exact IH1 | exact IH2]]).
Qed.

(** * 4. Diophantine relations (Corollary 4.4) *)

(** Corollary 4.4. *)
Theorem drel_nsingle {R : (nat -> nat) -> Type} (h : Drel R)
  : {E : nsingle & forall ν, R ν <-> hexists (fun φ => ns_sem E φ ν)}.
Proof.
  destruct (drel_elem h) as [l hl]. exists (dcs_single l). intro ν.
  refine (iff_compose (hl ν) _). split; apply Trunc_functor; intros [φ x];
    exists φ; [exact (snd (dcs_single_spec l φ ν) x) | exact (fst (dcs_single_spec l φ ν) x)].
Defined. (* data: the equation is read off *)

(** * 5. Unknowns cut down to [Fin n] (Proposition 4.5) *)

(** One more than the largest unknown that occurs. *)
Fixpoint np_ubound (p : npoly) : nat
  := match p with
     | np_cst _ | np_par _ => 0
     | np_unk u => S u
     | np_add p q | np_mul p q => nat_max (np_ubound p) (np_ubound q)
     end.

Example np_ubound_example : np_ubound (np_add (np_unk 3) (np_mul (np_unk 1) (np_par 7))) = 4
  := idpath.

Lemma np_eval_bound (p : npoly) (φ φ' ν : nat -> nat)
  (h : forall x, x < np_ubound p -> φ x = φ' x)
  : np_eval p φ ν = np_eval p φ' ν.
Proof.
  induction p as [k | u | j | p IHp q IHq | p IHp q IHq]; cbn in *.
  1, 3: reflexivity.
  1: exact (h u (leq_refl _)).
  all: refine (ap011 _ (IHp _) (IHq _)); intros x hx; apply h;
    [exact (lt_lt_leq_trans hx (leq_nat_max_l _ _))
    | exact (lt_lt_leq_trans hx (leq_nat_max_r _ _))].
Qed.

(** Unknowns below [n] go to [Fin n], the others to [0]. *)
Fixpoint np_fin (n : nat) (p : npoly) : upoly n
  := match p with
     | np_cst k => up_cst k
     | np_unk u => match fin_of_nat_opt n u with inl i => up_unk i | inr _ => up_cst 0 end
     | np_par j => up_par j
     | np_add p q => up_add (np_fin n p) (np_fin n q)
     | np_mul p q => up_mul (np_fin n p) (np_fin n q)
     end.

Example np_fin_example : np_fin 1 (np_add (np_unk 0) (np_unk 1))
  = up_add (up_unk (inr tt : Fin 1)) (up_cst 0) := idpath.

Lemma up_eval_np_fin (n : nat) (p : npoly) (w : Fin n -> nat) (ν : nat -> nat)
  : up_eval (np_fin n p) w ν = np_eval p (vext w) ν.
Proof.
  induction p as [k | u | j | p IHp q IHq | p IHp q IHq]; cbn.
  - reflexivity.
  - unfold vext. destruct (fin_of_nat_opt n u); reflexivity.
  - reflexivity.
  - exact (ap011 nat_add IHp IHq).
  - exact (ap011 nat_mul IHp IHq).
Qed.

(** Below [n], [vext] of a valuation read on [Fin n] gives it back. *)
Lemma vext_below (n : nat) (φ : nat -> nat) (x : nat) (hx : x < n)
  : vext (fun i : Fin n => φ (fin_to_nat i)) x = φ x.
Proof.
  assert (e : fin_to_nat (finnat_to_fin (x; hx)) = x)
    by exact (ap pr1 (path_finnat_to_fin_to_finnat (x; hx))).
  exact (ap (vext _) e^ @ vext_fin _ _ @ ap φ e).
Qed.

Definition ns_fin (E : nsingle) : dsingle
  := let n := nat_max (np_ubound (fst E)) (np_ubound (snd E)) in
     (n; (np_fin n (fst E), np_fin n (snd E))).

Example ns_fin_example : (ns_fin (np_unk 2, np_par 0)).1 = 3 := idpath.

(** Proposition 4.5. *)
Theorem ns_fin_spec (E : nsingle) (ν : nat -> nat)
  : hexists (fun φ => ns_sem E φ ν) <-> ds_sem (ns_fin E) ν.
Proof.
  destruct E as [p q]. unfold ns_fin, ds_sem, ns_sem; cbn.
  set (n := nat_max (np_ubound p) (np_ubound q)).
  split; apply Trunc_functor.
  - intros [φ e]. exists (fun i => φ (fin_to_nat i)). rewrite !up_eval_np_fin.
    refine (_ @ e @ _); apply np_eval_bound; intros x hx; [|symmetry]; apply vext_below.
    + exact (lt_lt_leq_trans hx (leq_nat_max_l _ _)).
    + exact (lt_lt_leq_trans hx (leq_nat_max_r _ _)).
  - intros [w e]. exists (vext w). rewrite !up_eval_np_fin in e. exact e.
Qed.

(** Corollary 4.4 and Proposition 4.5 together: [DioSingle]'s
    [drel_single], by the source's route through elementary
    constraints. *)
Theorem drel_single_elem {R : (nat -> nat) -> Type} (h : Drel R)
  : {E : dsingle & forall ν, R ν <-> ds_sem E ν}.
Proof.
  destruct (drel_nsingle h) as [E hE]. exists (ns_fin E). intro ν.
  exact (iff_compose (hE ν) (ns_fin_spec E ν)).
Defined. (* data: the equation is read off *)
