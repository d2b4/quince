(** One and addition on the impredicative natural numbers of
    SyntheticHomotopy/ImpredNat: the sum of numbers is the sum of their
    graphs, with its unit, successor and associativity laws and
    cancellation, on which the order of ImpredNatOrder is defined.

    Adapted from Coq-HoTT (commit fd312335), module Metatheory.Nat
    (lines 458 to 546); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. Differences:
    the universes [s], [u] and [p] that upstream fixes for its whole
    module are this file's section universes; the graph lemmas of
    upstream's addition section are in ImpredNatGraph.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.Nat (lines 458–546); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 76 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import ImpredNatGraph ImpredNat.

Local Open Scope path_scope.

Section ImpredNatAdd.

  Context {UA : Univalence} {PR : PropResizing}.

  Universes s u p.

  Local Notation N := N@{s u p}.

  Definition one@{} : N.
  Proof.
    exists graph_one.
    intros P PH P0 Ps.
    rewrite <- graph_succ_zero.
    apply Ps, P0.
  Defined. (* data: a number; [vert_one] computes on it *)

  (** Addition is defined on graphs rather than by recursion, which
      comes later and uses the order defined from it. *)
  Definition N_add@{} (n m : N) : N.
  Proof.
    exists (graph_add n.1 m.1).
    intros P PH P0 Ps.
    apply m.2.
    - intros; apply PH.
    - apply (transport P (graph_add_zero_r n.1)^).
      exact (n.2 P PH P0 Ps).
    - intros A PA.
      apply (transport P (graph_add_succ n.1 A)^).
      apply Ps, PA.
  Defined. (* data: the sum; [vert_one_add_one] computes on it *)

  Local Notation "n + m" := (N_add n m).

  Definition N_add_zero_l@{} (n : N) : zero + n = n.
  Proof.
    apply path_N, graph_add_zero_l.
  Qed.

  Definition N_add_zero_r@{} (n : N) : n + zero = n.
  Proof.
    apply path_N, graph_add_zero_r.
  Qed.

  Definition N_add_succ@{} (n m : N) : n + succ m = succ (n + m).
  Proof.
    apply path_N, graph_add_succ.
  Qed.

  Definition N_add_assoc@{} (n m k : N) : (n + m) + k = n + (m + k).
  Proof.
    apply path_N, graph_add_assoc.
  Qed.

  Definition N_add_cancel_r@{} (n m k : N) (H : n + k = m + k) : n = m.
  Proof.
    revert k H.
    refine (N_propind _ _ _).
    - intros H; rewrite !N_add_zero_r in H; exact H.
    - intros k H1 H2.
      rewrite !N_add_succ in H2.
      apply H1.
      exact (succ_inj _ _ H2).
  Qed.

  Definition N_add_cancel_zero_r@{} (n k : N) (H : k + n = n) : k = zero.
  Proof.
    refine (N_add_cancel_r k zero n _).
    rewrite H; symmetry.
    apply path_N, graph_add_zero_l.
  Qed.

  Definition N_add_one_r@{} (n : N) : n + one = succ n.
  Proof.
    apply path_N; cbn.
    apply graph_add_one_succ.
  Qed.

  Definition N_add_one_l@{} (n : N) : one + n = succ n.
  Proof.
    revert n; refine (N_propind (fun m => one + m = succ m) _ _).
    - rewrite N_add_zero_r.
      apply path_N.
      symmetry; apply graph_succ_zero.
    - intros n H.
      rewrite N_add_succ.
      apply ap, H.
  Qed.

  Definition N_add_succ_l@{} (n m : N) : succ n + m = succ (n + m).
  Proof.
    rewrite <- (N_add_one_r n).
    rewrite N_add_assoc.
    rewrite N_add_one_l.
    apply N_add_succ.
  Qed.

End ImpredNatAdd.

(** One's graph has one vertex, and the graph of [one + one] has the
    vertices of both summands. *)
Example vert_one `{Univalence} `{PropResizing} : vert one.1 = Unit := idpath.

Example vert_one_add_one `{Univalence} `{PropResizing}
  : vert (N_add one one).1 = (Unit + Unit)%type := idpath.
