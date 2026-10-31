(** Removing self loops from a Minsky machine (Theorem 6.1): from
    [(1, P)] with [k] instructions, [nsl P] adds register [0], kept at
    [0], shifts every other register up by one ([nsl_instr]), sends
    each self loop [i : DEC α i] to the two-instruction cycle
    [k + 2 : DEC 0 (k + 3); k + 3 : DEC 0 (k + 2)] and each jump out of
    the code to [0], and puts [k + 1 : DEC 0 0] before that cycle
    ([nsl_tail]). It has no self loops ([nsl_no_self_loops]), uses one
    register more ([nsl_regs]), and halts from [(1, 0 · v)] exactly when
    [(1, P)] halts from [(1, v)] ([nsl_halts_iff]). Forwards, each step
    of [P] is one step of [nsl P], or none for a self loop that runs
    from register [0]; backwards, each step of [nsl P] inside [P]'s
    code is one step of [P], and from the cycle [nsl P] never halts.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 6.1, Theorem 6.1 and its proof, pp.
    35:17-35:18. A jump [i : DEC α j] goes inside the code when [P] has
    an instruction with label [j], the paper's [1 ≤ j ≤ k]
    ([mm_out_iff]).

    Contents:
    1. The machine without self loops
    2. Its labels
    3. Forward simulation
    4. Backward simulation
    5. Theorem 6.1

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update; Combinatorics
    GraphPaths; Logic DioLogic, Minsky; HoTT Basics, Types,
    Types.Option, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Types.Option Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import DioLogic Minsky.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The machine without self loops *)

(** Where [i : DEC α j] of [P] jumps in [nsl P]: to the cycle for a
    self loop, to [j] inside the code and to [0] outside it. *)
Definition nsl_target (P : list mm_instr) (i j : nat) : nat
  := match dec_paths j i with
     | inl _ => S (S (length P))
     | inr _ => match mm_at 1 P j with Some _ => j | None => 0 end
     end.

(** In a one-instruction machine, the self loop [1 : DEC α 1] jumps to
    the cycle at [3]. *)
Example nsl_target_example : nsl_target (mm_dec 0 1 :: nil) 1 1 = 3 := idpath.

Definition nsl_instr (P : list mm_instr) (i : nat) (ι : mm_instr) : mm_instr
  := match ι with
     | mm_inc α => mm_inc (S α)
     | mm_dec α j => mm_dec (S α) (nsl_target P i j)
     end.

Example nsl_instr_example : nsl_instr nil 1 (mm_inc 2) = mm_inc 3 := idpath.

(** [nsl_instr] on the instructions of [L], labelled from [s]. *)
Fixpoint nsl_code (P : list mm_instr) (s : nat) (L : list mm_instr) : list mm_instr
  := match L with
     | nil => nil
     | ι :: L => nsl_instr P s ι :: nsl_code P (S s) L
     end.

Example nsl_code_example : nsl_code nil 1 (mm_dec 0 5 :: nil) = mm_dec 1 0 :: nil
  := idpath.

(** The jump to [0] and the cycle, at labels [k + 1] to [k + 3]. *)
Definition nsl_tail (P : list mm_instr) : list mm_instr
  := [mm_dec 0 0, mm_dec 0 (S (S (S (length P)))), mm_dec 0 (S (S (length P)))].

Example nsl_tail_example : nsl_tail nil = [mm_dec 0 0, mm_dec 0 3, mm_dec 0 2]
  := idpath.

Definition nsl (P : list mm_instr) : list mm_instr
  := nsl_code P 1 P ++ nsl_tail P.

(** [1 : DEC 0 1; 2 : DEC 0 0] becomes [1 : DEC 1 4; 2 : DEC 1 0],
    then the tail. *)
Example nsl_example
  : nsl (mm_dec 0 1 :: mm_dec 0 0 :: nil)
    = [mm_dec 1 4, mm_dec 1 0, mm_dec 0 0, mm_dec 0 5, mm_dec 0 4]
  := idpath.

(** The two labels of the cycle. *)
Definition nsl_cycle (P : list mm_instr) (i : nat) : Type
  := (i = S (S (length P))) + (i = S (S (S (length P)))).

Example nsl_cycle_example : nsl_cycle nil 3 := inr idpath.

Lemma nsl_cycle_leq (P : list mm_instr) (i : nat) (h : i <= S (length P))
  : ~ nsl_cycle P i.
Proof.
  intros [c | c]; destruct c^.
  - exact (lt_irrefl _ h).
  - exact (lt_irrefl _ (leq_trans (leq_succ_r (leq_refl _)) h)).
Qed.

(** * 2. Its labels *)

Lemma nsl_code_at (P : list mm_instr) (s : nat) (L : list mm_instr) (i : nat)
  : mm_at s (nsl_code P s L) i
    = match mm_at s L i with Some ι => Some (nsl_instr P i ι) | None => None end.
Proof.
  revert s; induction L as [| ι L IH]; intro s; [reflexivity |].
  cbn. destruct (dec_paths s i) as [e | _]; [destruct e; reflexivity | exact (IH (S s))].
Qed.

Lemma length_nsl_code (P : list mm_instr) (s : nat) (L : list mm_instr)
  : length (nsl_code P s L) = length L.
Proof.
  revert s; induction L as [| ι L IH]; intro s; [reflexivity |].
  exact (ap S (IH (S s))).
Qed.

(** [nsl P] runs [nsl_instr] where [P] has an instruction, and its
    tail after. *)
Lemma nsl_at (P : list mm_instr) (i : nat)
  : mm_at 1 (nsl P) i
    = match mm_at 1 P i with
      | Some ι => Some (nsl_instr P i ι)
      | None => mm_at (S (length P)) (nsl_tail P) i
      end.
Proof.
  unfold nsl. rewrite mm_at_app, nsl_code_at, length_nsl_code.
  destruct (mm_at 1 P i); reflexivity.
Qed.

Lemma nsl_tail_at1 (P : list mm_instr)
  : mm_at (S (length P)) (nsl_tail P) (S (length P)) = Some (mm_dec 0 0).
Proof.
  exact (mm_at_head _ _ _).
Qed.

Lemma nsl_tail_at2 (P : list mm_instr)
  : mm_at (S (length P)) (nsl_tail P) (S (S (length P)))
    = Some (mm_dec 0 (S (S (S (length P))))).
Proof.
  unfold nsl_tail. rewrite mm_at_tail; [exact (mm_at_head _ _ _) | exact (neq_nat_succ' _)].
Qed.

Lemma nsl_tail_at3 (P : list mm_instr)
  : mm_at (S (length P)) (nsl_tail P) (S (S (S (length P))))
    = Some (mm_dec 0 (S (S (length P)))).
Proof.
  unfold nsl_tail. rewrite (mm_at_tail (S (length P))), (mm_at_tail (S (S (length P)))).
  - exact (mm_at_head _ _ _).
  - exact (neq_nat_succ' _).
  - intro e.
    exact (lt_irrefl _ (transport (fun m => S (S (length P)) <= m) e^ (leq_succ_r (leq_refl _)))).
Qed.

(** Outside [P]'s code, [nsl P] has an instruction only at [k + 1] and
    on the cycle. *)
Lemma nsl_tail_out (P : list mm_instr) (i : nat) (n : S (length P) <> i)
  (c : ~ nsl_cycle P i)
  : mm_at (S (length P)) (nsl_tail P) i = None.
Proof.
  unfold nsl_tail. rewrite !mm_at_tail; [reflexivity | ..].
  - intro e. exact (c (inr e^)).
  - intro e. exact (c (inl e^)).
  - exact n.
Qed.

(** The tail's three instructions. *)
Lemma nsl_tail_cases (P : list mm_instr) (i : nat) (ι : mm_instr)
  (h : mm_at (S (length P)) (nsl_tail P) i = Some ι)
  : ((i = S (length P)) * (ι = mm_dec 0 0))
    + ((i = S (S (length P))) * (ι = mm_dec 0 (S (S (S (length P))))))
    + ((i = S (S (S (length P)))) * (ι = mm_dec 0 (S (S (length P))))).
Proof.
  unfold nsl_tail in h.
  destruct (dec_paths (S (length P)) i) as [d | d].
  { destruct d. rewrite mm_at_head in h. exact (inl (inl (idpath, (isinj_some h)^))). }
  rewrite (mm_at_tail _ _ _ _ d) in h.
  destruct (dec_paths (S (S (length P))) i) as [d' | d'].
  { destruct d'. rewrite mm_at_head in h. exact (inl (inr (idpath, (isinj_some h)^))). }
  rewrite (mm_at_tail _ _ _ _ d') in h.
  destruct (dec_paths (S (S (S (length P)))) i) as [d'' | d''].
  { destruct d''. rewrite mm_at_head in h. exact (inr (idpath, (isinj_some h)^)). }
  rewrite (mm_at_tail _ _ _ _ d'') in h. destruct (mm_some_none h^).
Qed.

(** * 3. Forward simulation *)

(** [nsl P] at [i'] stands for [P] at [i]: at the same label off the
    cycle, or at [0] when [i] is outside [P]'s code. *)
Definition nsl_rel (P : list mm_instr) (i' i : nat) : Type
  := ((i' = i) * ~ nsl_cycle P i) + ((i' = 0) * mm_out 1 P i).

Example nsl_rel_example : nsl_rel nil 0 7 := inr (idpath, idpath).

Lemma mm_nat_cases (n : nat) : (n = 0) + {x : nat & n = S x}.
Proof.
  destruct n as [| x]; [exact (inl idpath) | exact (inr (x; idpath))].
Defined. (* data: the predecessor *)

Section Simulation.

  Context `{Funext}.

  Lemma update_vcons (v : nat -> nat) (α x : nat)
    : update (vcons 0 v) (S α) x = vcons 0 (update v α x).
  Proof.
    apply path_forall. intros [| j]; unfold vcons at 2; rewrite !update_const.
    - destruct (dec_paths (S α) 0) as [e | _]; [elim (neq_nat_zero_succ _ e^) | reflexivity].
    - destruct (dec_paths (S α) (S j)) as [e | n], (dec_paths α j) as [e' | n']; try reflexivity.
      + elim (n' (path_nat_succ _ _ e)).
      + elim (n (ap S e')).
  Qed.

  (** From a label outside [P]'s code and off the cycle, [nsl P]
      halts. *)
  Lemma nsl_halts_out (P : list mm_instr) (i : nat) (w : nat -> nat)
    (h : mm_out 1 P i) (c : ~ nsl_cycle P i)
    : mm_halts 1 (nsl P) (i, vcons 0 w).
  Proof.
    destruct (dec_paths (S (length P)) i) as [e | n].
    - destruct e. refine (mm_halts_at _ _ _ _ (mm_dec 0 0) _ _).
      + rewrite nsl_at, h. exact (nsl_tail_at1 P).
      + exact (mm_halts_out _ _ (0, _) (mm_at_below 1 0 _ _)).
    - apply mm_halts_out. unfold mm_out; cbn [fst]. rewrite nsl_at, h. exact (nsl_tail_out P i n c).
  Qed.

  Lemma nsl_forward (P : list mm_instr) (x y : mm_state)
    (p : gpaths (mm_step 1 P) x y) (ho : mm_out 1 P (fst y))
    (i' : nat) (r : nsl_rel P i' (fst x))
    : mm_halts 1 (nsl P) (i', vcons 0 (snd x)).
  Proof.
    revert i' r.
    refine (gfoldr (B := fun x => forall i', nsl_rel P i' (fst x)
                                    -> mm_halts 1 (nsl P) (i', vcons 0 (snd x))) _ _ p).
    - intros [i w] v e IH i' r. unfold mm_step in e; cbn [fst snd] in e |- *.
      destruct (mm_at_cases 1 P i) as [hP | [ι hP]]; rewrite hP in e; [destruct e |].
      destruct r as [[r _] | [_ ho']]; [destruct r^ | destruct (mm_some_none (hP^ @ ho'))].
      pose proof (mm_at_lt 1 i P ι hP) as l.
      assert (hQ : mm_at 1 (nsl P) i = Some (nsl_instr P i ι)) by (rewrite nsl_at, hP; reflexivity).
      destruct ι as [α | α j]; cbn in e.
      + refine (mm_halts_at _ _ _ _ _ hQ _). cbn. destruct e. rewrite update_vcons.
        apply IH. left. exact (idpath, nsl_cycle_leq P _ l).
      + destruct (mm_nat_cases (w α)) as [z | [a z]]; rewrite z in e.
        * destruct (dec_paths j i) as [d | d].
          -- destruct d, e. apply IH. left. exact (idpath, nsl_cycle_leq P _ (leq_lt l)).
          -- refine (mm_halts_at _ _ _ _ _ hQ _). cbn. rewrite z. destruct e.
             unfold nsl_target. destruct (dec_paths j i) as [d' | _]; [elim (d d') |].
             apply IH. destruct (mm_at_cases 1 P j) as [hj | [ι' hj]]; rewrite hj.
             ++ right. exact (idpath, hj).
             ++ left. exact (idpath, nsl_cycle_leq P _ (leq_lt (mm_at_lt 1 j P ι' hj))).
        * refine (mm_halts_at _ _ _ _ _ hQ _). cbn. rewrite z. destruct e. rewrite update_vcons.
          apply IH. left. exact (idpath, nsl_cycle_leq P _ l).
    - intros i' [[e c] | [e _]]; destruct e^.
      + exact (nsl_halts_out P _ _ ho c).
      + exact (mm_halts_out _ _ (0, _) (mm_at_below 1 0 _ _)).
  Qed.

  (** * 4. Backward simulation *)

  Lemma nsl_backward (P : list mm_instr) (x y : mm_state)
    (p : gpaths (mm_step 1 (nsl P)) x y) (ho : mm_out 1 (nsl P) (fst y))
    (v : nat -> nat) (e : snd x = vcons 0 v)
    : (~ nsl_cycle P (fst x)) * mm_halts 1 P (fst x, v).
  Proof.
    revert v e.
    refine (gfoldr (B := fun x => forall v, snd x = vcons 0 v
                                    -> (~ nsl_cycle P (fst x)) * mm_halts 1 P (fst x, v)) _ _ p).
    - intros [i w] y' e IH v ew. cbn in ew |- *. destruct ew^.
      unfold mm_step in e; cbn [fst snd] in e. rewrite nsl_at in e.
      destruct (mm_at_cases 1 P i) as [hP | [ι hP]]; rewrite hP in e.
      + refine (_, mm_halts_out _ _ (i, v) hP).
        intros [c | c]; destruct c^.
        * rewrite nsl_tail_at2 in e. cbn in e. destruct e.
          exact (fst (IH v idpath) (inr idpath)).
        * rewrite nsl_tail_at3 in e. cbn in e. destruct e.
          exact (fst (IH v idpath) (inl idpath)).
      + pose proof (mm_at_lt 1 i P ι hP) as l.
        refine (nsl_cycle_leq P _ (leq_lt l), _).
        destruct ι as [α | α j]; cbn in e.
        * destruct e. refine (mm_halts_at _ _ _ _ _ hP _). cbn.
          exact (snd (IH _ (update_vcons _ _ _))).
        * destruct (mm_nat_cases (v α)) as [z | [a z]]; rewrite z in e.
          -- destruct e. unfold nsl_target in IH. cbn in IH.
             destruct (dec_paths j i) as [d | d].
             ++ elim (fst (IH v idpath) (inl idpath)).
             ++ refine (mm_halts_at _ _ _ _ _ hP _). cbn. rewrite z.
                destruct (mm_at_cases 1 P j) as [hj | [ι' hj]]; rewrite hj in IH.
                ** exact (mm_halts_out _ _ (j, v) hj).
                ** exact (snd (IH v idpath)).
          -- destruct e. refine (mm_halts_at _ _ _ _ _ hP _). cbn. rewrite z.
             exact (snd (IH _ (update_vcons _ _ _))).
    - intros v _. destruct y as [i w]. unfold mm_out in ho; cbn [fst] in ho |- *. rewrite nsl_at in ho.
      destruct (mm_at_cases 1 P i) as [hP | [ι hP]]; rewrite hP in ho;
        [| destruct (mm_some_none ho)].
      refine (_, mm_halts_out _ _ (i, v) hP).
      intros [c | c]; destruct c^; [rewrite nsl_tail_at2 in ho | rewrite nsl_tail_at3 in ho];
        exact (mm_some_none ho).
  Qed.

End Simulation.

(** * 5. Theorem 6.1 *)

Lemma nsl_no_self_loops (P : list mm_instr) : mm_no_self_loops 1 (nsl P).
Proof.
  intros i α h. rewrite nsl_at in h.
  pose (tgt := fun ι => match ι with mm_dec _ p => p | mm_inc _ => 0 end).
  destruct (mm_at_cases 1 P i) as [hP | [ι hP]]; rewrite hP in h.
  - destruct (nsl_tail_cases P i _ h) as [[[d t] | [d t]] | [d t]];
      pose proof (ap tgt t) as t'; cbn in t'.
    + exact (neq_nat_zero_succ _ (t'^ @ d)).
    + exact (neq_nat_succ' _ (d^ @ t')).
    + exact (neq_nat_succ' _ (t'^ @ d)).
  - pose proof (mm_at_lt 1 i P ι hP) as l.
    destruct ι as [β | β j]; cbn in h.
    + exact (transport (fun ι => match ι with mm_inc _ => Unit | mm_dec _ _ => Empty end)
               (isinj_some h) tt).
    + pose proof (ap tgt (isinj_some h)) as t; cbn in t. unfold nsl_target in t.
      destruct (dec_paths j i) as [d | d].
      * exact (nsl_cycle_leq P i (leq_lt l) (inl t^)).
      * destruct (mm_at_cases 1 P j) as [hj | [ι' hj]]; rewrite hj in t.
        -- destruct t. exact (mm_some_none (hP^ @ mm_at_below 1 0 P _)).
        -- exact (d t).
Qed.

Lemma nsl_regs (n : nat) (P : list mm_instr) (h : mm_regs n 1 P) : mm_regs (S n) 1 (nsl P).
Proof.
  intros i ι' e. rewrite nsl_at in e.
  destruct (mm_at_cases 1 P i) as [hP | [ι hP]]; rewrite hP in e.
  - destruct (nsl_tail_cases P i _ e) as [[[_ t] | [_ t]] | [_ t]]; destruct t^; exact _.
  - destruct (isinj_some e). apply leq_succ. specialize (h i ι hP).
    destruct ι; exact h.
Qed.

(** [nsl P] halts from [(1, 0 · v)] exactly when [P] halts from
    [(1, v)]. *)
Theorem nsl_halts_iff `{Funext} (P : list mm_instr) (v : nat -> nat)
  : mm_halts 1 P (1, v) <-> mm_halts 1 (nsl P) (1, vcons 0 v).
Proof.
  split; intro h; strip_truncations; destruct h as [y [p ho]]; strip_truncations.
  - exact (nsl_forward P (1, v) y p ho 1 (inl (idpath, nsl_cycle_leq P 1 _))).
  - exact (snd (nsl_backward P (1, vcons 0 v) y p ho v idpath)).
Qed.

(** Theorem 6.1: a machine with [n] registers has one with [1 + n]
    registers and no self loops that halts from [(1, 0 · v)] exactly
    when the first halts from [(1, v)]. *)
Theorem mm_remove_self_loops `{Funext} (n : nat) (P : list mm_instr) (h : mm_regs n 1 P)
  : {Q : list mm_instr & prod (prod (mm_regs (S n) 1 Q) (mm_no_self_loops 1 Q))
                          (forall v, mm_halts 1 P (1, v) <-> mm_halts 1 Q (1, vcons 0 v))}.
Proof.
  exact (nsl P; ((nsl_regs n P h, nsl_no_self_loops P), nsl_halts_iff P)).
Defined. (* data: the machine [nsl P] *)
