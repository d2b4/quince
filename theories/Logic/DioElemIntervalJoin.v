(** Conjunction and disjunction of elementary representations in
    adjacent intervals, the inductive steps of Lemma 3.3 for [B ∧ C] and
    [B ∨ C] ([drep_in_and], [drep_in_or]).

    [B] is represented in [[a, a + m[], [C] in [[a + m, a + m + k[],
    and the new reference is [a + m + k], set to the sum of the two
    references for [∧] and to their product for [∨] ([dc_join]). A
    valuation for the whole is glued from the two sides below and
    above [a + m] ([vglue]); as the source's footnote 12 says, the
    disjoint intervals need no renaming.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 3, Definition 3.2 and Lemma 3.3 with its
    proof, pp. 35:11-35:12.

    Contents:
    4. Conjunction and disjunction

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import DioElem DioElemNormal DioElemInterval.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 4. Conjunction and disjunction *)

Lemma iv_left (a m k x : nat) (h : iv a m x) : iv a (S (m + k)) x.
Proof.
  refine (fst h, lt_lt_leq_trans (snd h) _).
  rewrite nat_add_succ_r. apply leq_succ_r.
  rewrite nat_add_assoc. exact (leq_add_r _ _).
Qed.

Lemma iv_right (a m k x : nat) (h : iv (a + m) k x) : iv a (S (m + k)) x.
Proof.
  refine (leq_trans (leq_add_r a m) (fst h), _).
  rewrite nat_add_succ_r, nat_add_assoc. exact (leq_succ_r (snd h)).
Qed.

Lemma iv_top (a m k : nat) : iv a (S (m + k)) (a + m + k).
Proof.
  rewrite <- nat_add_assoc. refine (leq_add_r _ _, _).
  rewrite nat_add_succ_r. exact (leq_refl _).
Qed.

(** Both sides' valuations, glued at [a + m], with [v] at the new
    reference [a + m + k]. *)
Definition vglue (a m k v : nat) (φ φ' : nat -> nat) : nat -> nat
  := vmerge (a + m + k) (vmerge (a + m) φ φ') (fun _ => v).

Example vglue_example
  : (vglue 0 2 3 9 (fun _ => 1) (fun _ => 2) 1, vglue 0 2 3 9 (fun _ => 1) (fun _ => 2) 4,
     vglue 0 2 3 9 (fun _ => 1) (fun _ => 2) 5) = (1, 2, 9)
  := idpath.

Lemma vglue_left {a m k v : nat} (φ φ' : nat -> nat) {x : nat} (h : iv a m x)
  : vglue a m k v φ φ' x = φ x.
Proof.
  unfold vglue. rewrite (vmerge_lt _ _ (lt_lt_leq_trans (snd h) (leq_add_r _ k))).
  exact (vmerge_lt _ _ (snd h)).
Qed.

Lemma vglue_right {a m k v : nat} (φ φ' : nat -> nat) {x : nat} (h : iv (a + m) k x)
  : vglue a m k v φ φ' x = φ' x.
Proof.
  unfold vglue. rewrite (vmerge_lt _ _ (snd h)). exact (vmerge_ge _ _ (fst h)).
Qed.

Lemma vglue_top (a m k v : nat) (φ φ' : nat -> nat) : vglue a m k v φ φ' (a + m + k) = v.
Proof.
  exact (vmerge_ge _ _ (leq_refl _)).
Qed.

(** The two sides with the reference [a + m + k] set to [op] of theirs:
    [+] for [∧], [×] for [∨]. *)
Definition dc_join (op : nat -> nat -> nat -> dcstr) (a m k r r' : nat) (l l' : list dcstr)
  : list dcstr
  := op (a + m + k) r r' :: l ++ l'.

Example dc_join_example
  : dc_join dc_add 0 2 3 1 4 [dc_cst 0 1] [dc_cst 2 5] = [dc_add 5 1 4, dc_cst 0 1, dc_cst 2 5]
  := idpath.

Lemma dc_join_vars (op : nat -> nat -> nat -> dcstr) (hop : forall P u v w, dc_vars P (op u v w) = (P u * (P v * P w))%type)
  {a m k r r' : nat} {l l' : list dcstr}
  (hr : iv a m r) (hl : dcs_vars (iv a m) l) (hr' : iv (a + m) k r') (hl' : dcs_vars (iv (a + m) k) l')
  : dcs_vars (iv a (S (m + k))) (dc_join op a m k r r' l l').
Proof.
  refine (_, dcs_vars_app _ _ (dcs_vars_mono (iv_left a m k) l hl)
                (dcs_vars_mono (iv_right a m k) l' hl')).
  rewrite hop. exact (iv_top a m k, (iv_left a m k r hr, iv_right a m k r' hr')).
Qed.

(** Both sides satisfied by the glued valuation. *)
Lemma dcs_sem_glue {a m k v : nat} {l l' : list dcstr} {φ φ' ν : nat -> nat}
  (hl : dcs_vars (iv a m) l) (hl' : dcs_vars (iv (a + m) k) l')
  (s : dcs_sem l φ ν) (s' : dcs_sem l' φ' ν)
  : dcs_sem (l ++ l') (vglue a m k v φ φ') ν.
Proof.
  apply dcs_sem_app. split.
  - exact (dcs_sem_agree l φ _ ν hl (fun x h => (vglue_left φ φ' h)^) s).
  - exact (dcs_sem_agree l' φ' _ ν hl' (fun x h => (vglue_right φ φ' h)^) s').
Qed.

Lemma drep_in_and {a m k : nat} {R Q : (nat -> nat) -> Type}
  (hR : drep_in a m R) (hS : drep_in (a + m) k Q)
  : drep_in a (S (m + k)) (fun ν => (R ν * Q ν)%type).
Proof.
  destruct hR as [l [r [[hr hl] [sat spec]]]], hS as [l' [r' [[hr' hl'] [sat' spec']]]].
  exists (dc_join dc_add a m k r r' l l'). exists (a + m + k).
  refine ((iv_top a m k, dc_join_vars dc_add (fun _ _ _ _ => idpath) hr hl hr' hl'), _).
  split.
  - intro ν. destruct (sat ν) as [φ hφ], (sat' ν) as [φ' hφ'].
    exists (vglue a m k (φ r + φ' r') φ φ'). refine (_, dcs_sem_glue hl hl' hφ hφ').
    cbn. rewrite vglue_top, (vglue_left φ φ' hr), (vglue_right φ φ' hr'). reflexivity.
  - intro ν. split.
    + intros [x y]. pose proof (fst (spec ν) x) as m1. pose proof (fst (spec' ν) y) as m2.
      strip_truncations. destruct m1 as [φ [z h]], m2 as [φ' [z' h']]. apply tr.
      exists (vglue a m k 0 φ φ'). refine (vglue_top _ _ _ _ _ _, (_, dcs_sem_glue hl hl' h h')).
      cbn. rewrite vglue_top, (vglue_left φ φ' hr), (vglue_right φ φ' hr'), z, z'. reflexivity.
    + intro w. split; [apply (snd (spec ν)) | apply (snd (spec' ν))];
        refine (Trunc_functor (-1) _ w); intros [Φ [z [e h]]];
        destruct (fst (dcs_sem_app _ _ _ _) h) as [a1 b1];
        destruct (nat_add_eq_zero (e^ @ z)) as [z0 z1].
      * exact (Φ; (z0, a1)).
      * exact (Φ; (z1, b1)).
Defined. (* data: the list and the reference are read off *)

Lemma drep_in_or {a m k : nat} {R Q : (nat -> nat) -> Type}
  (hR : drep_in a m R) (hS : drep_in (a + m) k Q)
  : drep_in a (S (m + k)) (fun ν => hor (R ν) (Q ν)).
Proof.
  destruct hR as [l [r [[hr hl] [sat spec]]]], hS as [l' [r' [[hr' hl'] [sat' spec']]]].
  exists (dc_join dc_mul a m k r r' l l'). exists (a + m + k).
  refine ((iv_top a m k, dc_join_vars dc_mul (fun _ _ _ _ => idpath) hr hl hr' hl'), _).
  split.
  - intro ν. destruct (sat ν) as [φ hφ], (sat' ν) as [φ' hφ'].
    exists (vglue a m k (φ r * φ' r') φ φ'). refine (_, dcs_sem_glue hl hl' hφ hφ').
    cbn. rewrite vglue_top, (vglue_left φ φ' hr), (vglue_right φ φ' hr'). reflexivity.
  - intro ν. split.
    + intro hxy. strip_truncations. destruct hxy as [x|y].
      * pose proof (fst (spec ν) x) as m1. strip_truncations. destruct m1 as [φ [z h]].
        destruct (sat' ν) as [φ' h']. apply tr.
        exists (vglue a m k 0 φ φ'). refine (vglue_top _ _ _ _ _ _, (_, dcs_sem_glue hl hl' h h')).
        cbn. rewrite vglue_top, (vglue_left φ φ' hr), (vglue_right φ φ' hr'), z. reflexivity.
      * pose proof (fst (spec' ν) y) as m2. strip_truncations. destruct m2 as [φ' [z' h']].
        destruct (sat ν) as [φ h]. apply tr.
        exists (vglue a m k 0 φ φ'). refine (vglue_top _ _ _ _ _ _, (_, dcs_sem_glue hl hl' h h')).
        cbn. rewrite vglue_top, (vglue_left φ φ' hr), (vglue_right φ φ' hr'), z'.
        exact (nat_mul_zero_r _)^.
    + intro w. strip_truncations. destruct w as [Φ [z [e h]]].
      destruct (fst (dcs_sem_app _ _ _ _) h) as [a1 b1]. apply tr.
      destruct (nat_mul_eq_zero (e^ @ z)) as [z0|z1].
      * exact (inl (snd (spec ν) (tr (Φ; (z0, a1))))).
      * exact (inr (snd (spec' ν) (tr (Φ; (z1, b1))))).
Defined. (* data: the list and the reference are read off *)
