(** Hilbert's tenth problem undecidable, seeded by µ-recursive
    self-halting. Code [x] halting on input [x] ([mu_self_halt]) is
    the halting of a Minsky machine compiled from the algorithm [x]
    codes ([self_halt_mm]), so of a FRACTRAN program
    ([self_halt_fractran]) and the solvability of one equation
    ([self_halt_h10]). Under [EPF_mu], which makes [mu_Theta] an
    enumeration of partial functions, self-halting is undecidable, so
    no function decides [h10] ([h10_undecidable]), nor MM
    ([mm_undecidable]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5: Corollary 6.4, p. 35:19, Theorem 10.5 and Corollary
    10.6, p. 35:26, and the undecidability of H10 in Theorem 7.4,
    p. 35:20. Differences: the source's Corollary 6.4 reduces Halt,
    the halting of single-tape Turing machines, through PCP, citing
    other works for both links; here the seed problem is µ-recursive
    self-halting, undecidable under the synthetic hypothesis
    [EPF_mu] ([Logic/MuRecursiveEval]) rather than for Turing machines.
    The machine of Corollary 10.6 is [mu_recognisable]'s ([Logic/MuCompiler]).

    Contents:
    1. Self-halting to MM and FRACTRAN (Corollary 6.4)
    2. H10 undecidable

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Fin.
From Quince.Logic Require Import SyntheticComputability Undecidability FormEnum Minsky MuRecursive
  MuRecursiveEval MuRecursiveEnum MuCompiler QPrimeH10 H10Chain.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Self-halting to MM and FRACTRAN (Corollary 6.4) *)

(** Code [x] halts on input [x]. *)
Definition mu_self_halt (x : nat) : HProp := self_halt mu_Theta x.

(** The algorithm code [x] names, or one that never returns. *)
Definition mu_alg_of (x : nat) : mualg 1
  := match muenum 1 x with inl f => f | inr _ => mu_loop end.

(** The code of the successor names it. *)
Example mu_alg_of_succ : mu_alg_of (pair_code 1 11) = mu_succ := idpath.

Section SelfHalt.

  Context `{Funext}.

  (** Self-halting as termination of the algorithm [x] names. *)
  Lemma mu_self_halt_iff (x : nat)
    : mu_self_halt x <-> hexists (fun y => mu_rel (mu_alg_of x) (fun _ => x) y).
  Proof.
    unfold mu_self_halt, self_halt, mu_Theta, mu_alg_of.
    destruct (muenum 1 x) as [f | u].
    - split; apply Trunc_rec; intros [y r].
      + pose proof (fst (mu_theta_returns f x y) r) as h. strip_truncations.
        exact (tr (y; h)).
      + exact (tr (y; snd (mu_theta_returns f x y) (tr r))).
    - split; apply Trunc_rec; intros [y r].
      + strip_truncations. destruct r as [k e]. destruct (none_ne_some e).
      + destruct (mu_loop_returns x y (snd (mu_theta_returns mu_loop x y) (tr r))).
  Qed.

  (** [list_val [x]] is the valuation [x, 0, 0, …]. *)
  Lemma vpad_list_val (x : nat) : vpad 1 (list_val (x :: nil)) = list_val (x :: nil).
  Proof.
    apply path_forall. intros [|[|j]]; reflexivity.
  Qed.

  (** Corollary 10.6 at the self-halting instances. *)
  Theorem self_halt_mm : {r : nat -> mm_inst & reduction mu_self_halt mm_problem r}.
  Proof.
    exists (fun x => ((mu_recognisable (mu_alg_of x)).1, x :: nil)).
    intro x. refine (iff_compose (mu_self_halt_iff x) _).
    unfold mm_problem; cbn. rewrite <- (vpad_list_val x).
    refine (iff_compose _ ((mu_recognisable (mu_alg_of x)).2 (list_val (x :: nil)))).
    assert (e : (fun q : Fin 1 => list_val (x :: nil) (fin_to_nat q)) = (fun _ => x)).
    { apply path_forall. intros [[] | []]. reflexivity. }
    rewrite e. exact (idmap, idmap).
  Defined. (* data: the reduction function is read off *)

  (** Corollary 6.4, seeded by self-halting. *)
  Theorem self_halt_fractran : {r : nat -> fr_inst & reduction mu_self_halt fr_problem r}.
  Proof.
    exact (reduction_compose self_halt_mm mm_fractran_red).
  Defined. (* data: the reduction function is read off *)

  Theorem self_halt_h10 : {r : nat -> h10_problem & reduction mu_self_halt h10 r}.
  Proof.
    exact (reduction_compose self_halt_mm mm_h10).
  Defined. (* data: the reduction function is read off *)

(** * 2. H10 undecidable *)

  (** Theorem 7.4's consequence: under [EPF_mu], no function decides
      [h10]. *)
  Theorem h10_undecidable (h : EPF_mu) (d : h10_problem -> Bool) (hd : decider h10 d)
    : Empty.
  Proof.
    exact (self_halt_not_decidable (H := epf_of_epf_mu h) _
             (decider_reduction _ _ _ self_halt_h10.2 d hd)).
  Qed.

  (** Nor MM. *)
  Theorem mm_undecidable (h : EPF_mu) (d : mm_inst -> Bool) (hd : decider mm_problem d)
    : Empty.
  Proof.
    exact (self_halt_not_decidable (H := epf_of_epf_mu h) _
             (decider_reduction _ _ _ self_halt_mm.2 d hd)).
  Qed.

End SelfHalt.
