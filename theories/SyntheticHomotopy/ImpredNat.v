(** The natural numbers defined from univalence and propositional
    resizing, without an inductive type: [N] is the smallest subtype of
    the graphs of SyntheticHomotopy/ImpredNatGraph containing the empty
    graph and closed under the successor, defined impredicatively. It
    is a set, and it satisfies the Peano axioms: the successor is
    injective, zero is not a successor, and induction into families of
    propositions in any universe. Semantically, an elementary
    (oo,1)-topos, unlike an elementary 1-topos, has a natural numbers
    object.

    Adapted from Coq-HoTT (commit fd312335), module Metatheory.Nat
    (lines 194 to 386); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. Differences:
    upstream's universes [s] and [u], fixed for its whole module, are
    this file's section universes, passed to the graphs of
    ImpredNatGraph.

    Contents:
    1. The impredicative definition, zero and successor
    2. The successor injective; [N] a set; zero not a successor
    3. Resizing the definition; every number zero or a successor
    4. Induction into families of propositions

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.Nat (lines 194–386); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 173 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Smallness.
From Quince.SyntheticHomotopy Require Import ImpredNatGraph.

Local Open Scope path_scope.

Section ImpredNat.

  Context {UA : Univalence} {PR : PropResizing}.

  (** [s] and [u] as in ImpredNatGraph; [p] is the universe of [N],
      morally [u+1]. *)
  Universes s u p.

  Local Notation Graph := Graph@{s u}.

  (** * 1. The impredicative definition, zero and successor *)

  (** A graph is a number when it lies in every subtype of graphs that
      contains the empty graph and is closed under the successor. *)
  Definition in_N@{q} (n : Graph)
    := forall (P : Graph -> Type@{q}),
         (forall A, IsHProp (P A))
         -> P graph_zero
         -> (forall A, P A -> P (graph_succ A))
         -> P n.

  Global Instance ishprop_in_N@{q sq} (n : Graph) : IsHProp@{sq} (in_N@{q} n).
  Proof.
    apply istrunc_forall.
  Qed.

  Definition N@{} : Type@{p} := @sig@{u p} Graph in_N@{u}.

  Definition path_N@{} (n m : N) : n.1 = m.1 -> n = m
    := path_sigma_hprop@{u p p} n m.

  Definition zero@{} : N.
  Proof.
    exists graph_zero.
    intros P PH P0 Ps; exact P0.
  Defined. (* data: a number; [vert_zero] computes on it *)

  Definition succ@{} : N -> N.
  Proof.
    intros [n nrec].
    exists (graph_succ n).
    intros P PH P0 Ps. apply Ps.
    exact (nrec P PH P0 Ps).
  Defined. (* data: the successor; [vert_succ_zero] computes on it *)

  (** * 2. The successor injective; [N] a set; zero not a successor *)

  (** The first Peano axiom. *)
  Definition succ_inj@{} (n m : N) (p : succ n = succ m) : n = m.
  Proof.
    apply path_N.
    apply ((graph_succ_path_equiv n.1 m.1)^-1).
    exact (p..1).
  Qed.

  (** The paths out of a number form a proposition, which is a little
      more than [N] being a set. *)
  Lemma ishprop_path_graph_in_N@{} (A B : Graph) (Arec : in_N@{u} A) : IsHProp (A = B).
  Proof.
    apply hprop_inhabited_contr; intros [].
    apply Arec; try exact _.
    - apply contr_inhabited_hprop; try exact 1.
      apply hprop_allpath.
      equiv_intro (equiv_path_graph graph_zero graph_zero) fe.
      destruct fe as [f e].
      equiv_intro (equiv_path_graph graph_zero graph_zero) fe'.
      destruct fe' as [f' e'].
      apply equiv_ap; try exact _.
      apply path_sigma_hprop, path_equiv@{s s s}, path_arrow.
      intros [].
    - intros C CC.
      refine (contr_equiv (C = C) (graph_succ_path_equiv C C)).
  Qed.

  Global Instance ishprop_path_N@{} (n : N) (A : Graph) : IsHProp (n.1 = A).
  Proof.
    apply ishprop_path_graph_in_N, pr2.
  Qed.

  Global Instance ishset_N@{} : IsHSet N.
  Proof.
    apply istrunc_S.
    intros n m.
    change (IsHProp (n = m)).
    refine (istrunc_equiv_istrunc (n.1 = m.1) (equiv_path_sigma_hprop n m)).
  Qed.

  Definition graph_zero_neq_succ@{} {A : Graph} : graph_zero <> graph_succ A.
  Proof.
    intros p.
    destruct ((equiv_path_graph graph_zero (graph_succ A))^-1 p) as [f e].
    exact (f^-1 (inr tt)).
  Qed.

  (** The second Peano axiom. *)
  Definition zero_neq_succ@{} (n : N) : zero <> succ n.
  Proof.
    intros p; apply pr1_path in p; refine (graph_zero_neq_succ p).
  Qed.

  (** * 3. Resizing the definition; every number zero or a successor *)

  (** Membership in [N] at one universe gives it at any other. This is
      where the impredicativity of propositional resizing enters. *)
  Definition resize_nrec@{q0 q1} (n : Graph) (nrec : in_N@{q0} n) : in_N@{q1} n.
  Proof.
    intros P' PH' P0' Ps'.
    srefine ((equiv_smalltype (P' n)) (nrec (fun A => smalltype (P' A)) _ _ _));
      try exact _; cbn.
    - exact ((equiv_smalltype (P' graph_zero))^-1 P0').
    - intros A P'A.
      exact ((equiv_smalltype (P' (graph_succ A)))^-1
               (Ps' A ((equiv_smalltype (P' A)) P'A))).
  Qed.

  Local Instance ishprop_graph_zero_or_succ@{}
    : forall n : Graph, IsHProp ((n = graph_zero) + { m : N & n = graph_succ m.1 }).
  Proof.
    intros n. apply ishprop_sum@{u p p}.
    - apply (@istrunc_equiv_istrunc _ _ (equiv_path_inverse _ _)), ishprop_path_graph_in_N.
      exact zero.2.
    - apply @ishprop_sigma_disjoint.
      + intros m; apply (@istrunc_equiv_istrunc _ _ (equiv_path_inverse _ _)).
        apply ishprop_path_graph_in_N. exact ((succ m).2).
      + intros x y ex ey.
        apply succ_inj, path_N. path_via n.
    - intros e0 [m es].
      apply zero_neq_succ with m, path_N. path_via n.
  Qed.

  Local Instance ishprop_N_zero_or_succ@{}
    : forall n : N, IsHProp ((n = zero) + { m : N & n = succ m }).
  Proof.
    intros n. apply ishprop_sum.
    - exact _.
    - apply ishprop_sigma_disjoint. intros x y ex ey.
      apply succ_inj; path_via n.
    - intros e0 [m es].
      apply zero_neq_succ with m. path_via n.
  Qed.

  Definition N_zero_or_succ@{} (n : N) : (n = zero) + { m : N & n = succ m }.
  Proof.
    apply (functor_sum (path_N _ _)
             (functor_sigma (Q := fun m : N => n = succ m) idmap
                (fun m => path_N _ (succ m)))).
    destruct n as [n nrec]; cbn.
    srefine (resize_nrec n nrec
               (fun n => (n = graph_zero) + {m : N & n = graph_succ m.1}) _ _ _); cbn.
    - apply inl; reflexivity.
    - intros A [A0|[m As]]; apply inr.
      + exists zero.
        rewrite A0.
        reflexivity.
      + exists (succ m).
        rewrite As.
        reflexivity.
  Qed.

  Definition pred_in_N@{} (n : Graph) (snrec : in_N@{u} (graph_succ n)) : in_N@{u} n.
  Proof.
    destruct (N_zero_or_succ (graph_succ n ; snrec)) as [H0|[m Hs]].
    - apply pr1_path in H0; cbn in H0.
      destruct (graph_zero_neq_succ H0^).
    - apply pr1_path in Hs.
      apply graph_unsucc_path in Hs.
      apply (transport@{u p} in_N Hs^).
      exact m.2.
  Qed.

  (** * 4. Induction into families of propositions *)

  (** The last Peano axiom. The universe [P] of the motive is not
      constrained. *)
  Definition N_propind@{P} (P : N -> Type@{P}) `{forall n, IsHProp (P n)}
    (P0 : P zero) (Ps : forall n, P n -> P (succ n))
    : forall n, P n.
  Proof.
    intros [n nrec].
    pose (Q := fun m : Graph => forall (mrec : in_N m), P (m; mrec)).
    refine (resize_nrec n nrec Q _ _ _ nrec); clear n nrec.
    - intros zrec.
      refine (transport P _ P0).
      apply ap.
      apply path_ishprop.
    - intros A QA Asrec.
      pose (m := (A ; pred_in_N A Asrec) : N).
      refine (transport P _ (Ps m (QA (pred_in_N A Asrec)))).
      apply path_N; reflexivity.
  Qed.

  Definition N_neq_succ@{} (n : N) : n <> succ n.
  Proof.
    revert n; apply N_propind@{p}.
    - intros n; exact istrunc_arrow@{p p p}.
    - apply zero_neq_succ.
    - intros n H e.
      apply H.
      exact (succ_inj n (succ n) e).
  Qed.

End ImpredNat.

(** Zero's graph is the empty graph, and one's has one vertex. *)
Example vert_zero `{Univalence} : vert zero.1 = Empty := idpath.

Example vert_succ_zero `{Univalence} : vert (succ zero).1 = (Empty + Unit)%type := idpath.
