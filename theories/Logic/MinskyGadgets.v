(** Minsky machine gadgets: short programs placed at a label [i],
    each with its run from [(i, ρ)] to the label just past its code,
    where it ends with the registers an [update] of [ρ]. They need a
    register [z] that holds [0], through which [DEC z p] jumps to [p]
    ([mm_jump]); clearing a register [α] is a loop that takes one from
    it until it is [0] ([mm_clear]); [n] increments add [n]
    ([mm_incs]); moving [α] into [β], or into both [β] and [γ], adds it
    there and leaves [α] at [0] ([mm_move], [mm_move2]); and copying [α] into [β] moves it into [β] and a
    spare register [t] that holds [0], then moves [t] back into [α]
    ([mm_copy]). Every register a gadget does not write keeps its
    value, as the invariant of the compiler of µ-recursive algorithms
    asks. Placed inside a larger program, a gadget's run does not
    change whether that program halts ([mm_sub_run_halts]), and runs
    of two programs one after the other are a run of the two together
    ([mm_app_run]).

    Original, following the invariant of Larchey-Wendling and Forster,
    "Hilbert's tenth problem in Coq (extended version)", LMCS 18:1
    (2022), arXiv 2003.04604v5, section 10.2, Definition 10.3, p.
    35:26, whose runs end in [ρ{o ← x}] with every other register
    returned; the paper defers the gadgets to Forster and
    Larchey-Wendling, CPP 2019, as it cites them, which was not read,
    so the gadgets and their proofs are written here.

    Contents:
    1. Steps, labels and runs
    2. Jump, clear and increments
    3. Move
    4. Copy

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update; Combinatorics
    GraphPaths; Logic Minsky, MinskySubcode; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky MinskySubcode.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Steps, labels and runs *)

(** The step that runs the instruction at a label. *)
Lemma mm_step_at {s : nat} {P : list mm_instr} {i : nat} {ι : mm_instr} (v : nat -> nat)
  (h : mm_at s P i = Some ι)
  : mm_step s P (i, v) (mm_exec ι i v).
Proof.
  unfold mm_step; cbn [fst snd]. rewrite h. reflexivity.
Qed.

(** An instruction past the head keeps its label. *)
Lemma mm_at_cons {s j : nat} {ι κ : mm_instr} {P : list mm_instr}
  (h : mm_at (S s) P j = Some κ)
  : mm_at s (ι :: P) j = Some κ.
Proof.
  rewrite mm_at_tail; [exact h |]. intro e. destruct e.
  rewrite (mm_at_below (S s) s P _) in h. exact (mm_some_none h^).
Qed.

(** One step, then a run. *)
Definition mm_run_step {s : nat} {P : list mm_instr} {i : nat} {ι : mm_instr}
  {v : nat -> nat} {y z : mm_state}
  (h : mm_at s P i = Some ι) (e : mm_exec ι i v = y) (p : gpaths (mm_step s P) y z)
  : gpaths (mm_step s P) (i, v) z
  := gcons (transport (mm_step s P (i, v)) e (mm_step_at v h)) p.

(** Halting carries back along a run. *)
Lemma mm_halts_back {s : nat} {P : list mm_instr} {x y : mm_state}
  (p : gpaths (mm_step s P) x y) (h : mm_halts s P y)
  : mm_halts s P x.
Proof.
  refine (gpaths_ind (fun x _ => mm_halts s P x) h _ p).
  intros u w e _ hw. exact (mm_halts_step s P u w e hw).
Qed.

(** Along a run of a piece, the larger program halts from the start
    exactly when it halts from the end. *)
Lemma mm_sub_run_halts {i s : nat} {P Q : list mm_instr} (h : mm_sub i P s Q)
  {x y : mm_state} (p : gpaths (mm_step i P) x y)
  : mm_halts s Q x <-> mm_halts s Q y.
Proof.
  split.
  - exact (mm_halts_forward s Q x y (mm_sub_steps h x y p)).
  - exact (mm_halts_back (mm_sub_steps h x y p)).
Qed.

(** A run of [P] from its first label to its end, then a run of [Q]
    from there to its end, is a run of [P ++ Q]. *)
Lemma mm_app_run {i : nat} {P Q : list mm_instr} {v w u : nat -> nat}
  (hp : gpaths (mm_step i P) (i, v) (length P + i, w))
  (hq : gpaths (mm_step (length P + i) Q) (length P + i, w) (length Q + (length P + i), u))
  : gpaths (mm_step i (P ++ Q)) (i, v) (length (P ++ Q) + i, u).
Proof.
  assert (e : length Q + (length P + i) = length (P ++ Q) + i).
  { rewrite length_app, nat_add_assoc, (nat_add_comm (length Q)). reflexivity. }
  rewrite <- e.
  exact (gconcat (mm_sub_steps (mm_sub_app_r i P Q) _ _ hp)
    (mm_sub_steps (transport (fun l => mm_sub l Q i (P ++ Q)) (nat_add_comm i (length P))
      (mm_sub_app_l i P Q)) _ _ hq)).
Qed.

(** A path of valuations built from updates, checked at each register
    by the cases of each update; a case that makes two distinct
    registers equal is dropped. *)
Local Ltac mm_upd := apply path_forall; let j := fresh "j" in intro j; rewrite ?update_const;
  repeat (match goal with |- context [dec_paths ?a ?b] =>
    let p := fresh "p" in destruct (dec_paths a b) as [p | p]; [destruct p |] end);
  try (match goal with n : ?a <> ?a |- _ => elim (n idpath) end).

(** * 2. Jump, clear and increments *)

(** [DEC z p] jumps to [p] when [z] holds [0]. *)
Definition mm_jump (z p : nat) : list mm_instr := mm_dec z p :: nil.

Example mm_jump_example : mm_step 5 (mm_jump 0 9) (5, fun _ => 0) (9, fun _ => 0) := idpath.

Lemma mm_jump_run (i z p : nat) (v : nat -> nat) (hz : v z = 0)
  : gpaths (mm_step i (mm_jump z p)) (i, v) (p, v).
Proof.
  refine (mm_run_step (mm_at_head _ _ _) _ (gnil _)). cbn. rewrite hz. reflexivity.
Qed.

(** At [i], take one from [α] until it is [0], jumping back through
    [z]; leave at [2 + i]. *)
Definition mm_clear (i α z : nat) : list mm_instr := mm_dec α (2 + i) :: mm_dec z i :: nil.

Example mm_clear_example : mm_at 1 (mm_clear 1 0 2) 2 = Some (mm_dec 2 1) := idpath.

Lemma mm_clear_run `{Funext} (i α z : nat) (n : z <> α) (v : nat -> nat) (hz : v z = 0)
  : gpaths (mm_step i (mm_clear i α z)) (i, v) (2 + i, update v α 0).
Proof.
  assert (h0 : mm_at i (mm_clear i α z) i = Some (mm_dec α (2 + i))) by apply mm_at_head.
  assert (h1 : mm_at i (mm_clear i α z) (1 + i) = Some (mm_dec z i))
    by exact (mm_at_cons (mm_at_head _ _ _)).
  set (k := v α). assert (e : v α = k) by reflexivity. clearbody k. revert v e hz.
  induction k as [| k IH]; intros v e hz.
  - refine (mm_run_step h0 _ (gnil _)). cbn. rewrite e.
    apply ap. rewrite <- e. exact (update_self _ v α)^.
  - rewrite <- (update_update _ v α k 0).
    refine (mm_run_step h0 _ (mm_run_step h1 _ (IH (update v α k) _ _))).
    + cbn. rewrite e. reflexivity.
    + cbn. rewrite (update_other _ v α z k (fun p => n p^)), hz. reflexivity.
    + exact (update_same _ v α k).
    + rewrite (update_other _ v α z k (fun p => n p^)). exact hz.
Qed.

(** [n] times [INC α]. *)
Fixpoint mm_incs (α n : nat) : list mm_instr
  := match n with 0 => nil | S n => mm_inc α :: mm_incs α n end.

Example mm_incs_example : mm_incs 2 2 = mm_inc 2 :: mm_inc 2 :: nil := idpath.

Lemma mm_incs_run `{Funext} (i α n : nat) (v : nat -> nat)
  : gpaths (mm_step i (mm_incs α n)) (i, v) (length (mm_incs α n) + i, update v α (n + v α)).
Proof.
  revert i v; induction n as [| n IH]; intros i v.
  - cbn. rewrite (update_self _ v α). exact (gnil _).
  - refine (transport (fun u => gpaths _ (i, v) (_, u)) _
      (mm_app_run (P := mm_inc α :: nil) (mm_run_step (mm_at_head _ _ _) idpath (gnil _)) (IH (S i) _))).
    rewrite (update_update _ v α), (update_same _ v α), nat_add_succ_r. reflexivity.
Qed.

(** * 3. Move *)

(** At [i], add [α] into [β] one at a time, leaving [α] at [0];
    leave at [3 + i]. *)
Definition mm_move (i α β z : nat) : list mm_instr
  := mm_dec α (3 + i) :: mm_inc β :: mm_dec z i :: nil.

Example mm_move_example : mm_at 4 (mm_move 4 0 1 2) 5 = Some (mm_inc 1) := idpath.

Lemma mm_move_run `{Funext} (i α β z : nat) (nab : α <> β) (nza : z <> α) (nzb : z <> β)
  (v : nat -> nat) (hz : v z = 0)
  : gpaths (mm_step i (mm_move i α β z)) (i, v)
      (3 + i, update (update v α 0) β (v β + v α)).
Proof.
  assert (h0 : mm_at i (mm_move i α β z) i = Some (mm_dec α (3 + i))) by apply mm_at_head.
  assert (h1 : mm_at i (mm_move i α β z) (1 + i) = Some (mm_inc β))
    by exact (mm_at_cons (mm_at_head _ _ _)).
  assert (h2 : mm_at i (mm_move i α β z) (2 + i) = Some (mm_dec z i))
    by exact (mm_at_cons (mm_at_cons (mm_at_head _ _ _))).
  set (k := v α). assert (e : v α = k) by reflexivity. clearbody k. revert v e hz.
  induction k as [| k IH]; intros v e hz.
  - refine (mm_run_step h0 _ (gnil _)). cbn. rewrite e. apply ap.
    mm_upd; rewrite ?nat_add_zero_r; trivial.
  - set (w := update (update v α k) β (S (v β))).
    assert (wa : w α = k).
    { unfold w. rewrite (update_other _ _ β α _ (fun p => nab p^)). exact (update_same _ _ _ _). }
    assert (wb : w β = S (v β)) by exact (update_same _ _ _ _).
    assert (wz : w z = 0).
    { unfold w. rewrite (update_other _ _ β z _ (fun p => nzb p^)),
        (update_other _ _ α z _ (fun p => nza p^)). exact hz. }
    refine (transport (fun u => gpaths _ (i, v) (3 + i, u)) _
      (mm_run_step h0 _ (mm_run_step h1 _ (mm_run_step h2 _ (IH w wa wz))))).
    + rewrite wb. unfold w. mm_upd; rewrite ?nat_add_succ_r; reflexivity.
    + cbn. rewrite e. reflexivity.
    + cbn. rewrite (update_other _ _ α β _ nab). reflexivity.
    + cbn. unfold w in wz |- *. rewrite wz. reflexivity.
Qed.

(** At [i], add [α] into both [β] and [γ], leaving [α] at [0]; leave
    at [4 + i]. *)
Definition mm_move2 (i α β γ z : nat) : list mm_instr
  := mm_dec α (4 + i) :: mm_inc β :: mm_inc γ :: mm_dec z i :: nil.

Example mm_move2_example : mm_at 0 (mm_move2 0 0 1 2 3) 3 = Some (mm_dec 3 0) := idpath.

Lemma mm_move2_run `{Funext} (i α β γ z : nat) (nab : α <> β) (nag : α <> γ) (nbg : β <> γ)
  (nza : z <> α) (nzb : z <> β) (nzg : z <> γ) (v : nat -> nat) (hz : v z = 0)
  : gpaths (mm_step i (mm_move2 i α β γ z)) (i, v)
      (4 + i, update (update (update v α 0) β (v β + v α)) γ (v γ + v α)).
Proof.
  assert (h0 : mm_at i (mm_move2 i α β γ z) i = Some (mm_dec α (4 + i))) by apply mm_at_head.
  assert (h1 : mm_at i (mm_move2 i α β γ z) (1 + i) = Some (mm_inc β))
    by exact (mm_at_cons (mm_at_head _ _ _)).
  assert (h2 : mm_at i (mm_move2 i α β γ z) (2 + i) = Some (mm_inc γ))
    by exact (mm_at_cons (mm_at_cons (mm_at_head _ _ _))).
  assert (h3 : mm_at i (mm_move2 i α β γ z) (3 + i) = Some (mm_dec z i))
    by exact (mm_at_cons (mm_at_cons (mm_at_cons (mm_at_head _ _ _)))).
  set (k := v α). assert (e : v α = k) by reflexivity. clearbody k. revert v e hz.
  induction k as [| k IH]; intros v e hz.
  - refine (mm_run_step h0 _ (gnil _)). cbn. rewrite e. apply ap.
    mm_upd; rewrite ?nat_add_zero_r; trivial.
  - set (w := update (update (update v α k) β (S (v β))) γ (S (v γ))).
    assert (wa : w α = k).
    { unfold w. rewrite (update_other _ _ γ α _ (fun p => nag p^)),
        (update_other _ _ β α _ (fun p => nab p^)). exact (update_same _ _ _ _). }
    assert (wb : w β = S (v β)).
    { unfold w. rewrite (update_other _ _ γ β _ (fun p => nbg p^)). exact (update_same _ _ _ _). }
    assert (wg : w γ = S (v γ)) by exact (update_same _ _ _ _).
    assert (wz : w z = 0).
    { unfold w. rewrite (update_other _ _ γ z _ (fun p => nzg p^)),
        (update_other _ _ β z _ (fun p => nzb p^)), (update_other _ _ α z _ (fun p => nza p^)).
      exact hz. }
    refine (transport (fun u => gpaths _ (i, v) (4 + i, u)) _
      (mm_run_step h0 _ (mm_run_step h1 _ (mm_run_step h2 _ (mm_run_step h3 _ (IH w wa wz)))))).
    + rewrite wb, wg. unfold w. mm_upd; rewrite ?nat_add_succ_r; reflexivity.
    + cbn. rewrite e. reflexivity.
    + cbn. rewrite (update_other _ _ α β _ nab). reflexivity.
    + cbn. rewrite (update_other _ _ β γ _ nbg), (update_other _ _ α γ _ nag). reflexivity.
    + cbn. unfold w in wz |- *. rewrite wz. reflexivity.
Qed.

(** * 4. Copy *)

(** At [i], move [α] into [β] and the spare [t], then [t] back into
    [α]; leave at [7 + i]. *)
Definition mm_copy (i α β t z : nat) : list mm_instr
  := mm_move2 i α β t z ++ mm_move (4 + i) t α z.

Example mm_copy_example : mm_at 1 (mm_copy 1 0 1 2 3) 5 = Some (mm_dec 2 8) := idpath.

Lemma mm_copy_run `{Funext} (i α β t z : nat) (nab : α <> β) (nta : α <> t) (nbt : β <> t)
  (nza : z <> α) (nzb : z <> β) (nzt : z <> t) (v : nat -> nat) (ht : v t = 0) (hz : v z = 0)
  : gpaths (mm_step i (mm_copy i α β t z)) (i, v) (7 + i, update v β (v β + v α)).
Proof.
  set (u := update (update (update v α 0) β (v β + v α)) t (v t + v α)).
  assert (ua : u α = 0).
  { unfold u. rewrite (update_other _ _ t α _ (fun p => nta p^)),
      (update_other _ _ β α _ (fun p => nab p^)). exact (update_same _ _ _ _). }
  assert (ut : u t = v α) by (unfold u; rewrite (update_same _ _ _ _), ht; reflexivity).
  assert (uz : u z = 0).
  { unfold u. rewrite (update_other _ _ t z _ (fun p => nzt p^)),
      (update_other _ _ β z _ (fun p => nzb p^)), (update_other _ _ α z _ (fun p => nza p^)).
    exact hz. }
  refine (transport (fun w => gpaths _ (i, v) (7 + i, w)) _
    (mm_app_run (mm_move2_run i α β t z nab nta nbt nza nzb nzt v hz)
      (mm_move_run (4 + i) t α z (fun p => nta p^) nzt nza u uz))).
  rewrite ua, ut. unfold u. mm_upd; trivial. exact ht^.
Qed.
