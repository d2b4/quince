(** The fan theorem: every bar on lists over [A] is a uniform bar, in a
    full, a monotone and a decidable form. The empty and the
    contractible types satisfy it, and under it every continuous map
    [(nat -> A) -> Bool] is uniformly continuous.

    Re-proved from Coq-HoTT Misc.FanTheorem; contributors per Coq-HoTT's
    history. Differences: continuity is Topology/UStructure's
    [IsUContinuous] and [IsUniformlyContinuous], with paths in [Bool] as
    its closeness, a local instance; [uc_theorem_family] is
    [fan_uc_family].

    Contents:
    1. The fan theorems
    2. Continuous maps are uniformly continuous

    Layer: Topology.

    Provenance: Coq-HoTT; module HoTT.Misc.FanTheorem; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 95 upstream lines; mechanical.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
From Quince Require Import Topology.BarInduction Topology.UStructure.

Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

(** * 1. The fan theorems *)

Definition DecidableFanTheorem (A : Type) : Type
  := forall (B : list A -> Type) (dec : forall l, Decidable (B l)) (bar : IsBar B),
       IsUniformBar B.

Definition MonotoneFanTheorem (A : Type) : Type
  := forall (B : list A -> Type) (mon : IsBarMonotone B) (bar : IsBar B),
       IsUniformBar B.

Definition FanTheorem (A : Type) : Type
  := forall (B : list A -> Type) (bar : IsBar B), IsUniformBar B.

Definition fantheorem_empty : FanTheorem Empty
  := fun B bB => (0; fun s => Empty_rec (s 0)).

Example fantheorem_empty_bound (B : list Empty -> Type) (bB : IsBar B)
  : (fantheorem_empty B bB).1 = 0
  := idpath.

(** Every sequence restricts as the constant one does. *)
Definition fantheorem_contr (A : Type) `{Contr A} : FanTheorem A.
Proof.
  intros B bB.
  pose (c := fun _ : nat => center A).
  exists (bB c).1.
  intro s.
  assert (p : forall n, list_restrict s n = list_restrict c n).
  { intro n.
    srapply path_list_nth'.
    1: by rewrite !length_list_restrict.
    intros m h.
    by apply path_contr. }
  exists (bB c).1; split.
  - reflexivity.
  - rewrite p.
    exact (bB c).2.
Defined. (* data: the bound is computed *)

(** * 2. Continuous maps are uniformly continuous *)

Local Instance ucloseness_bool : UCloseness Bool := trivial_ucloseness Bool.

(** [p] is constant on the sequences extending [l]. *)
Definition fan_uc_family {A : Type} (p : (nat -> A) -> Bool) (l : list A) : Type
  := forall (u v : nat -> A) (h : list_restrict u (length l) = l)
       (h' : list_restrict v (length l) = l), p u = p v.

Example fan_uc_family_const {A : Type} (b : Bool) (l : list A)
  : fan_uc_family (fun _ => b) l
  := fun _ _ _ _ => idpath.

Definition isbar_fan_uc_family {A : Type} (p : (nat -> A) -> Bool)
  (cont : IsUContinuous p)
  : IsBar (fan_uc_family p).
Proof.
  intro s.
  destruct (cont s 0) as [n H].
  exists n.
  intros u v h t.
  symmetry in h, t.
  rewrite length_list_restrict in h, t.
  apply list_restrict_eq_iff_seq_us in h, t.
  exact ((H _ h)^ @ (H _ t)).
Defined. (* data: the length is computed *)

Definition isuniformlycontinuous_fantheorem {A : Type} (fan : FanTheorem A)
  (p : (nat -> A) -> Bool) (c : IsUContinuous p)
  : IsUniformlyContinuous p.
Proof.
  destruct (fan (fan_uc_family p) (isbar_fan_uc_family p c)) as [n ub].
  intro m.
  exists n.
  intros u v h.
  destruct (ub v) as [k [bound uctf]].
  apply uctf.
  - rewrite length_list_restrict.
    apply (snd list_restrict_eq_iff_seq_us).
    exact (us_rel_leq bound h).
  - exact (ap _ (length_list_restrict _ _)).
Defined. (* data: the modulus is computed *)
