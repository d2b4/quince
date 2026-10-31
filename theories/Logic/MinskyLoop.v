(** A counted loop for Minsky machines: [mm_loop L D z B] at label
    [L] leaves for its end when register [D] holds [0], and otherwise
    takes one from [D], runs the body [B] from [S L] and jumps back to
    [L] through the zero register [z]. [mm_loop_exit] is the run that
    leaves, [mm_loop_dec] the first step of a round, and
    [mm_loop_iter] a whole round, given a run of [B] to its end.

    Original. Written for the compiler of primitive recursion
    ([Logic/MuCompileRec]), after Larchey-Wendling and Forster,
    "Hilbert's tenth problem in Coq (extended version)", LMCS 18:1
    (2022), arXiv 2003.04604v5, section 10.2, p. 35:26, which defers
    the compiler to an unread paper; the loop is written here.

    Contents:
    1. The loop and its pieces
    2. Runs

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update; Combinatorics
    GraphPaths; Logic Minsky, MinskySubcode, MinskyGadgets; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky MinskySubcode MinskyGadgets.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The loop and its pieces *)

(** At [L], leave for the end when [D] holds [0]; otherwise take one
    from [D], run [B] from [S L], and jump back to [L] through [z]. *)
Definition mm_loop (L D z : nat) (B : list mm_instr) : list mm_instr
  := mm_dec D (length B + (2 + L)) :: B ++ mm_jump z L.

Example mm_loop_example
  : mm_loop 0 1 2 (mm_inc 0 :: nil) = mm_dec 1 3 :: mm_inc 0 :: mm_dec 2 0 :: nil
  := idpath.

Lemma mm_loop_end (L D z : nat) (B : list mm_instr)
  : length (mm_loop L D z B) + L = length B + (2 + L).
Proof.
  cbn [mm_loop length]. rewrite length_app. cbn [length mm_jump].
  rewrite !nat_add_succ_r, nat_add_zero_r. reflexivity.
Qed.

(** The body and the jump back sit inside the loop. *)
Definition mm_loop_sub (L D z : nat) (B : list mm_instr)
  : mm_sub (S L) (B ++ mm_jump z L) L (mm_loop L D z B)
  := transport (fun l => mm_sub l _ L _) (nat_add_comm L 1)
       (mm_sub_app_l L (mm_dec D (length B + (2 + L)) :: nil) (B ++ mm_jump z L)).

(** * 2. Runs *)

(** Leaving, when [D] holds [0]. *)
Lemma mm_loop_exit (L D z : nat) (B : list mm_instr) (σ : nat -> nat) (h : σ D = 0)
  : gpaths (mm_step L (mm_loop L D z B)) (L, σ) (length (mm_loop L D z B) + L, σ).
Proof.
  rewrite mm_loop_end. refine (mm_run_step (mm_at_head _ _ _) _ (gnil _)). cbn. rewrite h.
  reflexivity.
Qed.

(** The first step of a round. *)
Lemma mm_loop_dec (L D z : nat) (B : list mm_instr) (σ : nat -> nat) (d : nat) (h : σ D = S d)
  : gpaths (mm_step L (mm_loop L D z B)) (L, σ) (S L, update σ D d).
Proof.
  refine (mm_run_step (mm_at_head _ _ _) _ (gnil _)). cbn. rewrite h. reflexivity.
Qed.

(** A round: one from [D], then a run of [B] to its end. *)
Lemma mm_loop_iter (L D z : nat) (B : list mm_instr) (σ σ' : nat -> nat) (d : nat)
  (h : σ D = S d) (hz : σ' z = 0)
  (run : gpaths (mm_step (S L) B) (S L, update σ D d) (length B + S L, σ'))
  : gpaths (mm_step L (mm_loop L D z B)) (L, σ) (L, σ').
Proof.
  refine (gconcat (mm_loop_dec L D z B σ d h) (mm_sub_steps (mm_loop_sub L D z B) _ _ _)).
  refine (gconcat (mm_sub_steps (mm_sub_app_r (S L) B (mm_jump z L)) _ _ run) _).
  refine (mm_sub_steps (transport (fun l => mm_sub l _ (S L) _) (nat_add_comm (S L) (length B))
    (mm_sub_app_l (S L) B (mm_jump z L))) _ _ (mm_jump_run _ z L σ' hz)).
Qed.
