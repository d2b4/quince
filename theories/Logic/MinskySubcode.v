(** Minsky machines in pieces: one step is deterministic
    ([mm_step_det]), so halting carries along a run
    ([mm_halts_forward]). A program [(i, P)] sits inside [(s, Q)]
    when [Q] is [L ++ P ++ R] and [i] is [s + |L|] ([mm_sub]); then
    every instruction of [P] is the one of [Q] at its label
    ([mm_sub_at]), every run of [(i, P)] is a run of [(s, Q)]
    ([mm_sub_steps]), and [(s, Q)] halts from a state only if [(i, P)]
    does ([mm_sub_halts]): until it leaves [P], the larger machine
    runs the piece. These are what a compiler that builds machines
    from pieces needs, both to run the pieces (soundness) and to learn
    from the whole machine's halting that each piece halted
    (completeness).

    Original, following the invariant of Larchey-Wendling and Forster,
    "Hilbert's tenth problem in Coq (extended version)", LMCS 18:1
    (2022), arXiv 2003.04604v5, section 10.2, Definition 10.3, p.
    35:26, whose machines are built from pieces "using the
    compositional techniques" of Forster and Larchey-Wendling, CPP
    2019, as that paper cites them; that work was not read, and the
    notion of a piece and the proofs are written here.

    Contents:
    1. Determinism
    2. A program inside a larger one
    3. Runs and halting of the pieces

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength; Combinatorics GraphPaths;
    Logic Minsky; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Determinism *)

(** A state has at most one successor. *)
Lemma mm_step_det (s : nat) (P : list mm_instr) (x y z : mm_state)
  (h : mm_step s P x y) (h' : mm_step s P x z)
  : y = z.
Proof.
  unfold mm_step in h, h'. destruct (mm_at s P (fst x)); [exact (h^ @ h') | destruct h].
Qed.

(** Halting carries along a run: the run is the start of the one
    that halts. *)
Lemma mm_halts_forward (s : nat) (P : list mm_instr) (x y : mm_state)
  (p : gpaths (mm_step s P) x y) (h : mm_halts s P x)
  : mm_halts s P y.
Proof.
  assert (back : forall u v, mm_step s P u v -> mm_halts s P u -> mm_halts s P v).
  { intros u v e. apply Trunc_functor. intros [z [q n]]. exists z. split; [| exact n].
    strip_truncations. apply tr.
    revert v e.
    refine (gpaths_ind (fun u _ => forall v, mm_step s P u v -> gpaths (mm_step s P) v z) _ _ q).
    - intros v e. destruct (mm_step_out s P z v n e).
    - intros u' w e' q' _ v e. destruct (mm_step_det s P u' w v e' e). exact q'. }
  revert h. refine (gpaths_ind (fun x _ => mm_halts s P x -> mm_halts s P y) idmap _ p).
  intros u v e q IH hu. exact (IH (back u v e hu)).
Qed.

(** * 2. A program inside a larger one *)

(** [(i, P)] sits inside [(s, Q)]: [Q] is [L ++ P ++ R], and [P]'s
    first label [i] follows the labels of [L]. *)
Definition mm_sub (i : nat) (P : list mm_instr) (s : nat) (Q : list mm_instr) : Type
  := {L : list mm_instr & {R : list mm_instr & prod (Q = L ++ P ++ R) (i = s + length L)}}.

Example mm_sub_example
  : mm_sub 2 (mm_inc 1 :: nil) 1 (mm_dec 0 1 :: mm_inc 1 :: mm_inc 0 :: nil)
  := (mm_dec 0 1 :: nil; (mm_inc 0 :: nil; (idpath, idpath))).

(** A program sits inside itself. *)
Definition mm_sub_refl (s : nat) (P : list mm_instr) : mm_sub s P s P
  := (nil; (nil; ((app_nil P)^, (nat_add_zero_r s)^))).

(** A program sits at the start of a longer one. *)
Definition mm_sub_app_r (s : nat) (P R : list mm_instr) : mm_sub s P s (P ++ R)
  := (nil; (R; (idpath, (nat_add_zero_r s)^))).

(** A program sits after the code before it. *)
Definition mm_sub_app_l (s : nat) (L P : list mm_instr) : mm_sub (s + length L) P s (L ++ P)
  := (L; (nil; (ap (fun T => L ++ T) (app_nil P)^, idpath))).

(** A piece of a piece is a piece. *)
Definition mm_sub_trans {i j s : nat} {P Q T : list mm_instr}
  (h : mm_sub i P j Q) (h' : mm_sub j Q s T)
  : mm_sub i P s T.
Proof.
  destruct h as [L [R [eQ ei]]], h' as [L' [R' [eT ej]]].
  exists (L' ++ L), (R ++ R'). split.
  - rewrite eT, eQ, <- !app_assoc. reflexivity.
  - rewrite ei, ej, length_app. exact (nat_add_assoc _ _ _)^.
Defined. (* data: the code before and after *)

(** Each instruction of the piece is the larger program's at its
    label. *)
Lemma mm_sub_at {i s : nat} {P Q : list mm_instr} (h : mm_sub i P s Q) (j : nat)
  (ι : mm_instr) (e : mm_at i P j = Some ι)
  : mm_at s Q j = Some ι.
Proof.
  destruct h as [L [R [eQ ei]]]. rewrite eQ, mm_at_app. rewrite ei in e.
  destruct (mm_at_cases s L j) as [n | [κ f]].
  - rewrite n, mm_at_app, e. reflexivity.
  - rewrite (mm_at_below _ _ P (mm_at_lt s j L κ f)) in e. destruct (mm_some_none e^).
Qed.

(** A label outside the larger program is outside the piece. *)
Lemma mm_sub_out {i s : nat} {P Q : list mm_instr} (h : mm_sub i P s Q) (j : nat)
  (n : mm_out s Q j)
  : mm_out i P j.
Proof.
  unfold mm_out in *. destruct (mm_at_cases i P j) as [e | [ι e]]; [exact e |].
  rewrite (mm_sub_at h j ι e) in n. destruct (mm_some_none n).
Qed.

(** * 3. Runs and halting of the pieces *)

(** One step of the piece is one step of the larger program. *)
Lemma mm_sub_step {i s : nat} {P Q : list mm_instr} (h : mm_sub i P s Q) (x y : mm_state)
  (e : mm_step i P x y)
  : mm_step s Q x y.
Proof.
  unfold mm_step in *. destruct (mm_at_cases i P (fst x)) as [n | [ι f]].
  - rewrite n in e. destruct e.
  - rewrite f in e. rewrite (mm_sub_at h _ ι f). exact e.
Qed.

(** A run of the piece is a run of the larger program. *)
Lemma mm_sub_steps {i s : nat} {P Q : list mm_instr} (h : mm_sub i P s Q) (x y : mm_state)
  (p : gpaths (mm_step i P) x y)
  : gpaths (mm_step s Q) x y.
Proof.
  refine (gpaths_ind (fun x _ => gpaths (mm_step s Q) x y) (gnil y) _ p).
  intros u v e _ q. exact (gcons (mm_sub_step h u v e) q).
Defined. (* data: the run *)

(** The larger program halts from a state only if the piece does: it
    runs the piece until it leaves it. *)
Lemma mm_sub_halts {i s : nat} {P Q : list mm_instr} (h : mm_sub i P s Q) (x : mm_state)
  (hx : mm_halts s Q x)
  : mm_halts i P x.
Proof.
  strip_truncations. destruct hx as [z [q n]]. strip_truncations.
  refine (gpaths_ind (fun x _ => mm_halts i P x) (mm_halts_out i P z (mm_sub_out h _ n)) _ q).
  intros u v e _ IH. destruct (mm_at_cases i P (fst u)) as [n' | [ι f]].
  - exact (mm_halts_out i P u n').
  - assert (e' : mm_step i P u (mm_exec ι (fst u) (snd u))).
    { unfold mm_step. rewrite f. reflexivity. }
    destruct (mm_step_det s Q u _ _ (mm_sub_step h _ _ e') e).
    exact (mm_halts_step i P u _ e' IH).
Qed.
