(** Types satisfying bar induction, and what full bar induction gives.
    The empty and the contractible types satisfy full bar induction; a
    type satisfies decidable or monotone bar induction when it does once
    pointed; so every proposition satisfies monotone bar induction. Full
    bar induction makes a type Σ-compact, and for [nat] it gives the
    limited principle of omniscience.

    Re-proved from Coq-HoTT Misc.BarInduction ([barinduction_empty] to
    [LPO_barinduction]); contributors per Coq-HoTT's history.
    Differences: Σ-compactness is stated as [IsSigmaCompact] of
    Combinatorics/CompactTypes, which Coq-HoTT's
    [issigcompact_barinduction] unfolds; [LPO_barinduction] takes the
    principle as an explicit argument.

    Contents:
    1. Types satisfying bar induction
    2. Bar induction gives Σ-compactness

    Layer: Topology.

    Provenance: Coq-HoTT; module HoTT.Misc.BarInduction (barinduction_empty to
    LPO_barinduction); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 328
    upstream lines; mechanical.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory NatSeq.
From Quince Require Import Topology.BarInduction Combinatorics.CompactTypes.

Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

(** * 1. Types satisfying bar induction *)

Definition barinduction_empty : BarInduction Empty.
Proof.
  intros B iB _.
  apply iB.
  intro a; contradiction a.
Defined. (* data: [B nil] is computed *)

(** The constant sequence reaches the bar at some [n]; induction walks
    back to [nil]. *)
Definition barinduction_contr (A : Type) `{Contr A} : BarInduction A.
Proof.
  intros B iB bB.
  pose (c := fun _ : nat => center A).
  destruct (bB c) as [n hn]; induction n.
  1: exact hn.
  apply IHn, iB.
  intro x.
  refine (_ # hn).
  rewrite (path_contr x (center A)).
  napply list_restrict_succ.
Defined. (* data: [B nil] is computed *)

Example barinduction_unit_length
  : barinduction_contr Unit (fun _ => Unit) (fun _ _ => tt) (fun _ => (0; tt)) = tt
  := idpath.

Definition decidablebarinduction_pointed_decidablebarinduction (A : Type)
  (p : A -> DecidableBarInduction A)
  : DecidableBarInduction A.
Proof.
  intros B dB iB bB.
  destruct (dB nil) as [b | n].
  1: exact b.
  apply iB.
  intro a; cbn.
  pose (B' l := B (a :: l)).
  apply (p a B' _).
  - intros l; unfold B'.
    exact (iB (a :: l)).
  - intro s; unfold B'.
    destruct (bB (seq_cons a s)) as [m r].
    destruct m.
    + contradiction (n r).
    + exists m.
      refine (_ # r).
      snapply path_list_nth'.
      1: cbn; by rewrite !length_list_restrict.
      intros k hk; destruct k.
      1: cbn; by rewrite nth'_list_restrict.
      assert (hk' : k < length (list_restrict s m)).
      { rewrite length_list_restrict in *.
        exact _. }
      by rewrite (nth'_cons _ _ _ hk'), !nth'_list_restrict.
Defined. (* data: [B nil] is computed from the principle *)

Definition monotonebarinduction_pointed_monotonebarinduction (A : Type)
  (p : A -> MonotoneBarInduction A)
  : MonotoneBarInduction A.
Proof.
  intros B mB iB bB.
  apply iB.
  intro a; cbn.
  by apply (mB nil), (p a).
Defined. (* data: [B nil] is computed from the principle *)

(** A proposition is contractible once pointed. *)
Definition monotonebarinduction_hprop (A : Type) `{IsHProp A}
  : MonotoneBarInduction A.
Proof.
  apply monotonebarinduction_pointed_monotonebarinduction.
  intro a.
  pose (contr_inhabited_hprop A a).
  exact (fun B _ iB bB => barinduction_contr A B iB bB).
Defined. (* data: [B nil] is computed from the principle *)

(** * 2. Bar induction gives Σ-compactness *)

(** At [nil], the decision of [sig P]; at [a :: l], the failure of [P a]. *)
Definition bar_sig_family {A : Type} (P : A -> Type) (l : list A) : Type
  := match l with
     | nil => Decidable {a : A & P a}
     | a :: _ => ~ P a
     end.

Example bar_sig_family_cons {A : Type} (P : A -> Type) (a : A)
  : bar_sig_family P [a] = ~ P a
  := idpath.

Definition isbar_bar_sig_family {A : Type} {P : A -> Type}
  (dec : forall a, Decidable (P a))
  : IsBar (bar_sig_family P).
Proof.
  intro s.
  destruct (dec (s 0)) as [p | p'].
  - exists 0.
    exact (inl (s 0; p)).
  - exists 1.
    exact p'.
Defined. (* data: the length is computed *)

Definition isbarinductive_bar_sig_family {A : Type} (P : A -> Type)
  : IsBarInductive (bar_sig_family P).
Proof.
  intros [|a l] h.
  - right; exact (fun pa => h pa.1 pa.2).
  - exact (h a).
Defined. (* data: the decision is computed *)

Definition issigmacompact_barinduction {A : Type} (BI : BarInduction A)
  : IsSigmaCompact A
  := fun P dec =>
       BI (bar_sig_family P) (isbarinductive_bar_sig_family P)
         (isbar_bar_sig_family dec).

(** The limited principle of omniscience: a sequence of naturals is zero
    everywhere or nonzero somewhere. *)
Definition lpo_barinduction (BI : BarInduction nat) (s : nat -> nat)
  : (forall n, s n = 0) + {n : nat & s n <> 0}.
Proof.
  destruct (issigmacompact_barinduction BI (fun n => s n <> 0) _) as [l | r].
  - right; exact l.
  - left; exact (fun n => stable (fun z : s n <> 0 => r (n; z))).
Defined. (* data: the decision is computed *)
