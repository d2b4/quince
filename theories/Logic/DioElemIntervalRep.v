(** Lemma 3.3: for any [a] and any Diophantine formula [A], some
    [n ≤ 8|A|] and an elementary representation of [A] in [[a, a + n[]
    ([df_rep_in]), with [|A|] the number of nodes of [A] ([df_size]).
    Theorem 3.1 follows with every variable below [8|A|]
    ([df_elem_in]).

    For [∃B], the parameter [x₀] of [B]'s list becomes the variable
    [a + n_B] and [x₁₊ᵢ] becomes [xᵢ] ([dc_subst], the source's
    substitution [σ]). The atoms come from [DioElemInterval] and the
    connectives from [DioElemIntervalJoin]. Satisfiability is the
    truncated [hexists], as in [DioElemNormal].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 3, Definition 3.2 and Lemma 3.3 with its
    proof, pp. 35:11-35:12.

    Contents:
    5. The existential
    6. Lemma 3.3

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import DioLogic DioElem DioElemInterval DioElemIntervalJoin.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 5. The existential *)

(** The parameter [x₀] becomes the variable [v], and [x₁₊ᵢ] becomes
    [xᵢ]: the source's substitution [σ]. *)
Definition dc_subst (v : nat) (c : dcstr) : dcstr
  := match c with
     | dc_par u O => dc_eq u v
     | dc_par u (S i) => dc_par u i
     | c => c
     end.

Example dc_subst_example : (dc_subst 9 (dc_par 2 0), dc_subst 9 (dc_par 2 3)) = (dc_eq 2 9, dc_par 2 2)
  := idpath.

Lemma dcs_sem_subst (v : nat) (l : list dcstr) (φ ν : nat -> nat)
  : dcs_sem (list_map (dc_subst v) l) φ ν = dcs_sem l φ (vcons (φ v) ν).
Proof.
  induction l as [|c l IH]; [reflexivity|]. cbn. rewrite IH.
  destruct c as [| | u [|i] | |]; reflexivity.
Qed.

Lemma dcs_vars_subst {P : nat -> Type} (v : nat) (hv : P v) (l : list dcstr)
  (h : dcs_vars P l) : dcs_vars P (list_map (dc_subst v) l).
Proof.
  induction l as [|c l IH]; [exact tt|].
  destruct h as [hc hl]. refine (_, IH hl).
  destruct c as [| | u [|i] | |]; first [exact (hc, hv) | exact hc].
Qed.

Lemma iv_succ (a m x : nat) (h : iv a m x) : iv a (S m) x.
Proof.
  refine (fst h, _). rewrite nat_add_succ_r. exact (leq_succ_r (snd h)).
Qed.

Lemma iv_last (a m : nat) : iv a (S m) (a + m).
Proof.
  refine (leq_add_r _ _, _). rewrite nat_add_succ_r. exact (leq_refl _).
Qed.

Lemma drep_in_ex {a m : nat} {T : (nat -> nat) -> Type} (h : drep_in a m T)
  : drep_in a (S m) (fun ν => hexists (fun y => T (vcons y ν))).
Proof.
  destruct h as [l [r [[hr hl] [sat spec]]]].
  exists (list_map (dc_subst (a + m)) l). exists r.
  refine ((iv_succ a m r hr,
           dcs_vars_subst _ (iv_last a m) l (dcs_vars_mono (iv_succ a m) l hl)), _).
  assert (agree : forall (φ : nat -> nat) y x, iv a m x -> φ x = vmerge (a + m) φ (fun _ => y) x)
    by (intros φ y x hx; exact (vmerge_lt _ _ (snd hx))^).
  assert (top : forall (φ : nat -> nat) y, vmerge (a + m) φ (fun _ => y) (a + m) = y)
    by (intros φ y; exact (vmerge_ge _ _ (leq_refl _))).
  split.
  - intro ν. destruct (sat (vcons 0 ν)) as [φ hφ].
    exists (vmerge (a + m) φ (fun _ => 0)). rewrite dcs_sem_subst, top.
    exact (dcs_sem_agree l φ _ _ hl (agree φ 0) hφ).
  - intro ν. split.
    + intro w. strip_truncations. destruct w as [y x].
      pose proof (fst (spec (vcons y ν)) x) as w. strip_truncations. destruct w as [φ [z hφ]].
      apply tr. exists (vmerge (a + m) φ (fun _ => y)). rewrite dcs_sem_subst, top.
      exact ((agree φ y r hr)^ @ z, dcs_sem_agree l φ _ _ hl (agree φ y) hφ).
    + intro w. strip_truncations. destruct w as [Φ [z hΦ]].
      rewrite dcs_sem_subst in hΦ. apply tr. exists (Φ (a + m)).
      exact (snd (spec _) (tr (Φ; (z, hΦ)))).
Defined. (* data: the list and the reference are read off *)

(** * 6. Lemma 3.3 *)

(** [|A|], the number of nodes of [A]. *)
Fixpoint df_size (A : dform) : nat
  := match A with
     | df_cst _ _ | df_eq _ _ | df_add _ _ _ | df_mul _ _ _ => 1
     | df_and A B | df_or A B => S (df_size A + df_size B)
     | df_ex A => S (df_size A)
     end.

Example df_size_example : df_size (df_ex (df_and (df_eq 0 1) (df_cst 0 2))) = 4 := idpath.

Lemma size_bound_two {m k s t : nat} (hm : m <= 8 * s) (hk : k <= 8 * t)
  : S (m + k) <= 8 * S (s + t).
Proof.
  rewrite nat_mul_succ_r, nat_dist_l.
  refine (transport (fun x => x <= _) (nat_add_succ_r (m + k) 0 @ ap S (nat_add_zero_r _)) _).
  exact (nat_add_monotone (nat_add_monotone hm hk) (leq_succ_r (leq_succ_r (leq_succ_r
           (leq_succ_r (leq_succ_r (leq_succ_r (leq_succ_r (leq_refl 1))))))))).
Qed.

Lemma size_bound_one {m s : nat} (hm : m <= 8 * s) : S m <= 8 * S s.
Proof.
  rewrite nat_mul_succ_r.
  refine (transport (fun x => x <= _) (nat_add_succ_r m 0 @ ap S (nat_add_zero_r _)) _).
  exact (nat_add_monotone hm (leq_succ_r (leq_succ_r (leq_succ_r
           (leq_succ_r (leq_succ_r (leq_succ_r (leq_succ_r (leq_refl 1))))))))).
Qed.

(** Lemma 3.3: for any [a] and [A], some [n ≤ 8|A|] and a
    representation of [A] in [[a, a + n[]. *)
Fixpoint df_rep_in (A : dform) (a : nat)
  : {n : nat & ((n <= 8 * df_size A) * drep_in a n (df_sem A))%type}
  := match A with
     | df_cst i n => (8; (leq_refl 8, drep_in_cst a i n))
     | df_eq i j => (8; (leq_refl 8, drep_in_eqv a i j))
     | df_add i j k => (8; (leq_refl 8, drep_in_add a i j k))
     | df_mul i j k => (8; (leq_refl 8, drep_in_mul a i j k))
     | df_and B C =>
         let hB := df_rep_in B a in
         let hC := df_rep_in C (a + hB.1) in
         (S (hB.1 + hC.1); (size_bound_two (fst hB.2) (fst hC.2),
                            drep_in_and (snd hB.2) (snd hC.2)))
     | df_or B C =>
         let hB := df_rep_in B a in
         let hC := df_rep_in C (a + hB.1) in
         (S (hB.1 + hC.1); (size_bound_two (fst hB.2) (fst hC.2),
                            drep_in_or (snd hB.2) (snd hC.2)))
     | df_ex B =>
         let hB := df_rep_in B a in
         (S hB.1; (size_bound_one (fst hB.2), drep_in_ex (snd hB.2)))
     end.

(** [x₀ = x₁ ∧ x₀ = 2] from [5]: the conjunction's reference is [5 + 8 +
    8 = 21], over [21 = 8 + 16] where [8] and [16] are the two sides'. *)
Example df_rep_in_example
  : let h := df_rep_in (df_and (df_eq 0 1) (df_cst 0 2)) 5 in
    (h.1, (snd h.2).2.1, match (snd h.2).1 with c :: _ => c | nil => dc_cst 0 0 end) = (17, 21, dc_add 21 8 16)
  := idpath.

(** Theorem 3.1 again, with every variable of the list below [8|A|]. *)
Theorem df_elem_in (A : dform)
  : {l : list dcstr & (dcs_vars (fun x => x < 8 * df_size A) l
                       * forall ν, df_sem A ν <-> hexists (fun φ => dcs_sem l φ ν))%type}.
Proof.
  destruct (df_rep_in A 0) as [n [hn [l [r [[hr hl] [_ spec]]]]]].
  exists (dc_cst r 0 :: l). refine (_, spec).
  exact (dcs_vars_mono (fun x hx => lt_lt_leq_trans (snd hx) hn) (dc_cst r 0 :: l) (hr, hl)).
Defined. (* data: the list is read off *)
