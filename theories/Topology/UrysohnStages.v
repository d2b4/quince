(** The stages of Urysohn's lemma. A stage ([dyadic_stage]) holds
    opens [V k] and opens [W k], with [W k] separating [V k] from
    [V (k + 1)] (Normal's [separates]); at level [n], [V k] stands for
    [V_{k/2^n}] and is the whole space past [2^n]
    ([dyadic_stage_good]). The next level keeps [V k] at [2k] and puts
    an open between each two neighbours below [2^n]
    ([dyadic_stage_next]), by Normal's [normal_interpolate], Badzioch's
    Lemma 10.3; these are finitely many choices
    ([Combinatorics/ChoiceBelow], [choice_below]).
    Dependent choice on [nat * dyadic_stage X] then gives a whole
    sequence of stages, starting from an open around [A] separated from
    the complement of [B] ([dyadic_stage_sequence]). Badzioch instead
    enumerates the rationals of [[0, 1]] and inserts one set at a time.
    The file works under [Univalence] and [ExcludedMiddle].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): the proof
    of Theorem 10.1 (p. 68).

    Contents:
    1. The stages
    2. The sequence of stages

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets DependentChoice.
From Quince.Combinatorics Require Import NatDouble ChoiceBelow.
From Quince.Topology Require Import Space Compact Normal Dyadic.

Local Open Scope hierarchy_scope.

(** * 1. The stages *)

(** A dyadic_stage: the opens [V k], and opens [W k] separating [V k] from [V (k + 1)]. *)
Definition dyadic_stage (X : Type) : Type := (nat -> X -> HProp) * (nat -> X -> HProp).

Section Stages.

  Context {X : Type} `{IsTopology X}.

  (** At level [n] the opens are separated in turn and the whole space past [2^n]. *)
  Definition dyadic_stage_good (n : nat) (s : dyadic_stage X) : Type
    := (forall k, is_open (fst s k)) * (forall k, separates (snd s k) (fst s k) (fst s (S k)))
       * (forall k x, (nat_pow 2 n < k)%nat -> fst s k x).

  (** [s'] keeps the opens of [s] at the even places. *)
  Definition dyadic_stage_refines (s s' : dyadic_stage X) : Type
    := forall k x, fst s' (nat_double k) x <-> fst s k x.

  Global Instance ishprop_stage_good `{ua : Univalence}
      (n : nat) (s : dyadic_stage X) : IsHProp (dyadic_stage_good n s).
  Proof. unfold dyadic_stage_good. exact _. Qed.

  Global Instance ishprop_stage_refines `{ua : Univalence}
      (s s' : dyadic_stage X) : IsHProp (dyadic_stage_refines s s').
  Proof. unfold dyadic_stage_refines, iff. exact _. Qed.

  (** [mw] is an open [M] between [V k] and [V (k + 1)], with an open separating [M] from
      [V (k + 1)]. *)
  Definition interpolates (s : dyadic_stage X) (k : nat) (mw : (X -> HProp) * (X -> HProp)) : Type
    := is_open (fst mw) * separates (snd s k) (fst s k) (fst mw)
       * separates (snd mw) (fst mw) (fst s (S k)).

  (** The next dyadic_stage: the opens [g k] put between neighbours below [2^n], and the whole
      space from there on. *)
  Definition dyadic_stage_next (n : nat) (s : dyadic_stage X) (g : nat -> (X -> HProp) * (X -> HProp))
    : dyadic_stage X
    := (interleave (fst s) (fun k => fst (below_or (nat_pow 2 n) (⊤, ⊥) g k)),
        interleave (snd s) (fun k => snd (below_or (nat_pow 2 n) (⊤, ⊥) g k))).

  Example dyadic_stage_next_odd (s : dyadic_stage X) (g : nat -> (X -> HProp) * (X -> HProp))
    : (fst (dyadic_stage_next 0 s g) 1%nat, fst (dyadic_stage_next 0 s g) 3%nat) = (fst (g 0%nat), ⊤)
    := idpath.

  Section Next.

    Context (n : nat) (s : dyadic_stage X) (hs : dyadic_stage_good n s)
      (g : nat -> (X -> HProp) * (X -> HProp))
      (hg : forall k, (k < nat_pow 2 n)%nat -> interpolates s k (g k)).

    Lemma dyadic_stage_next_open (j : nat) : is_open (fst (dyadic_stage_next n s g) j).
    Proof.
      cbn [dyadic_stage_next fst]. destruct (nat_parity j) as [[k p] | [k p]]; rewrite p.
      - rewrite interleave_even. exact (fst (fst hs) k).
      - rewrite interleave_odd. unfold below_or.
        destruct (leq_dichotomy (S k) (nat_pow 2 n)) as [l | l];
          [exact (fst (fst (hg k l))) | exact open_top].
    Qed.

    Lemma dyadic_stage_next_separates `{ua : Univalence} (j : nat)
      : separates (snd (dyadic_stage_next n s g) j) (fst (dyadic_stage_next n s g) j)
          (fst (dyadic_stage_next n s g) (S j)).
    Proof.
      cbn [dyadic_stage_next fst snd]. destruct (nat_parity j) as [[k p] | [k p]]; rewrite p.
      - rewrite interleave_even, interleave_even, interleave_odd. unfold below_or.
        destruct (leq_dichotomy (S k) (nat_pow 2 n)) as [l | l]; [exact (snd (fst (hg k l))) |].
        exact (separates_mono _ _ _ _ (snd (fst hs) k) (fun _ _ => tt)).
      - change (S (S (nat_double k))) with (nat_double (S k)).
        rewrite interleave_odd, interleave_odd, interleave_even. unfold below_or.
        destruct (leq_dichotomy (S k) (nat_pow 2 n)) as [l | l]; [exact (snd (hg k l)) |].
        exact (separates_top _ _ (fun x => snd hs (S k) x l)).
    Qed.

    Lemma dyadic_stage_next_top (j : nat) (x : X) (l : (nat_pow 2 (S n) < j)%nat)
      : fst (dyadic_stage_next n s g) j x.
    Proof.
      rewrite nat_pow_two_succ in l. cbn [dyadic_stage_next fst].
      destruct (nat_parity j) as [[k p] | [k p]]; rewrite p in l |- *.
      - rewrite interleave_even. exact (snd hs k x (nat_double_lt_inv _ _ l)).
      - rewrite interleave_odd. unfold below_or.
        destruct (leq_dichotomy (S k) (nat_pow 2 n)) as [l' | l']; [| exact tt].
        elim (lt_irrefl _ (lt_leq_lt_trans (nat_double_lt_odd_inv _ _ l) l')).
    Qed.

    Lemma dyadic_stage_next_refines : dyadic_stage_refines s (dyadic_stage_next n s g).
    Proof. intros k x. cbn [dyadic_stage_next fst]. rewrite interleave_even. exact (idmap, idmap). Qed.

  End Next.

  Context `{!IsNormal X}.

  (** A good dyadic_stage has a good refinement: an open between each two neighbours below
      [2^n], chosen once for each. *)
  Lemma dyadic_stage_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (s : dyadic_stage X) (hs : dyadic_stage_good n s)
    : merely {s' : dyadic_stage X & dyadic_stage_good (S n) s' * dyadic_stage_refines s s'}%type.
  Proof.
    assert (hq : forall k, merely {mw : (X -> HProp) * (X -> HProp) & interpolates s k mw}).
    { intros k. pose proof (normal_interpolate (snd s k) (fst s k) (fst s (S k))
                              (fst (fst hs) (S k)) (snd (fst hs) k)) as t.
      strip_truncations. destruct t as [M [W' q]]. exact (tr ((M, W'); q)). }
    pose proof (choice_below (⊤, ⊥) (interpolates s) (nat_pow 2 n) (fun k _ => hq k)) as hg.
    strip_truncations. destruct hg as [g hg].
    exact (tr (dyadic_stage_next n s g; ((dyadic_stage_next_open n s hs g hg,
                                    dyadic_stage_next_separates n s hs g hg,
                                    dyadic_stage_next_top n s hs g), dyadic_stage_next_refines n s g))).
  Qed.

End Stages.

(** * 2. The sequence of stages *)

Section Sequence.

  Context {X : Type} `{IsTopology X}.

  (** Level zero: [U] around [A], then the complement of [B], then the whole space. *)
  Definition dyadic_stage_zero `{ua : Univalence} (U V B : X -> HProp) : dyadic_stage X
    := (fun k => match k with 0%nat => U | 1%nat => complement B | _ => ⊤ end,
        fun k => match k with 0%nat => V | _ => ⊥ end).

  Example dyadic_stage_zero_far `{ua : Univalence}
      (U V B : X -> HProp) : fst (dyadic_stage_zero U V B) 5%nat = ⊤ := idpath.

  Lemma dyadic_stage_zero_good `{ua : Univalence}
      (U V B : X -> HProp) (oU : is_open U) (cB : closed B)
    (s : separates V U (complement B))
    : dyadic_stage_good 0 (dyadic_stage_zero U V B).
  Proof.
    refine ((fun k => _, fun k => _), fun k x l => _); cbn.
    - destruct k as [| [| k]]; [exact oU | exact cB | exact open_top].
    - destruct k as [| [| k]]; [exact s | |]; exact (separates_top _ _ (fun _ => tt)).
    - destruct k as [| [| k]]; [elim (not_lt_zero_r _ l) | elim (lt_irrefl _ l) | exact tt].
  Qed.

  (** Step [n] refines a good dyadic_stage to a good dyadic_stage, and is arbitrary on the others. *)
  Definition dyadic_stage_rel `{ua : Univalence} (n : nat) (s s' : dyadic_stage X) : HProp
    := Build_HProp (dyadic_stage_good n s -> dyadic_stage_good (S n) s' * dyadic_stage_refines s s')%type.

  Context `{!IsNormal X}.

  Lemma dyadic_stage_rel_entire `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (s : dyadic_stage X) : merely {s' : dyadic_stage X & dyadic_stage_rel n s s'}.
  Proof.
    destruct (LEM (dyadic_stage_good n s) _) as [g | ng].
    - exact (Trunc_functor (-1) (fun t => (t.1; fun _ => t.2)) (dyadic_stage_step n s g)).
    - exact (tr (s; fun g => Empty_rec (ng g))).
  Qed.

  (** The stages, by dependent choice. *)
  Lemma dyadic_stage_sequence `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasDependentChoice (nat * dyadic_stage X)} (A B : X -> HProp)
    (cA : closed A) (cB : closed B) (disj : forall x, A x -> B x -> Empty)
    : merely {u : nat -> dyadic_stage X & (forall n, dyadic_stage_good n (u n))
                * (forall n, dyadic_stage_refines (u n) (u (S n)))
                * (forall x, A x -> fst (u 0%nat) 0%nat x)
                * (forall x, fst (u 0%nat) 1%nat x -> B x -> Empty)}%type.
  Proof.
    pose proof (normal_start A B cA cB disj) as h0. strip_truncations.
    destruct h0 as [U [V [[oU sA] sUV]]].
    pose proof (dependent_choice_staged dyadic_stage_rel dyadic_stage_rel_entire (dyadic_stage_zero U V B)) as hu.
    strip_truncations. destruct hu as [u [u0 hu]].
    assert (gu : forall n, dyadic_stage_good n (u n)).
    { intros n. induction n as [| n IH].
      - rewrite u0. exact (dyadic_stage_zero_good U V B oU cB sUV).
      - exact (fst (hu n IH)). }
    refine (tr (u; (((gu, fun n => snd (hu n (gu n))), _), _))); rewrite u0.
    - exact sA.
    - intros x nb b. exact (nb b).
  Qed.

End Sequence.
