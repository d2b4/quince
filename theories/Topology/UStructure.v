(** [nat]-graded uniform structures: a relation [us_rel n] for every
    [n : nat], each an equivalence relation and each stronger than its
    predecessor. The trivial structure, paths at every level; the
    truncated one, the [n-2]-truncated paths at level [n]; and the
    structure on sequences [nat -> X], agreement below [n]. Continuous
    and uniformly continuous maps, and moduli of uniform continuity into
    paths.

    Re-proved from Coq-HoTT Misc.UStructures ([UStructure],
    [us_rel_leq], [trivial_us], [trunc_us], [IsContinuous],
    [uniformly_continuous], [is_modulus_of_uniform_continuity],
    [uniformly_continuous_has_modulus],
    [iscontinuous_uniformly_continuous]) and Spaces.NatSeq.UStructure,
    whose declarations name Misc.UStructures and so are re-proved here
    ([sequence_type_us] to [cons_decreases_modulus]); contributors to
    both modules per Coq-HoTT's history. Differences: the relation is an
    operation class [UCloseness] and the laws a property class
    [IsUStructure] over it, as Numbers/Premetric does for [Closeness];
    a type carries several structures, so the trivial and truncated
    ones are definitions rather than instances; continuity is
    [IsUContinuous], since Topology/Space has [IsContinuous].

    Contents:
    1. Uniform structures
    2. The structure on sequences
    3. Continuity

    Layer: Topology.

    Provenance: Coq-HoTT; module HoTT.Misc.UStructures;
    HoTT.Spaces.NatSeq.UStructure (84 lines); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 80 upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import ListTheory NatSeq.

Local Open Scope nat_scope.

(** * 1. Uniform structures *)

(** [us_rel n x y]: [x] and [y] are close at level [n]. *)
Class UCloseness (X : Type) := us_rel : nat -> X -> X -> Type.

Notation "u =[ n ] v" := (us_rel n u v) (at level 70, format "u  =[ n ]  v").

Class IsUStructure (X : Type) `{UCloseness X} := {
  us_refl : forall n (x : X), x =[n] x ;
  us_symm : forall n (x y : X), x =[n] y -> y =[n] x ;
  us_trans : forall n (x y z : X), x =[n] y -> y =[n] z -> x =[n] z ;
  us_pred : forall n (x y : X), x =[n.+1] y -> x =[n] y }.

Definition us_rel_leq {X : Type} `{IsUStructure X} {m n : nat} (hm : m <= n)
  {u v : X} (h : u =[n] v)
  : u =[m] v.
Proof.
  induction hm.
  - exact h.
  - exact (IHhm (us_pred _ _ _ h)).
Defined. (* data: the relation need not be a proposition *)

(** The trivial structure: paths at every level. *)
Definition trivial_ucloseness (X : Type) : UCloseness X := fun _ x y => x = y.

Definition isustructure_trivial (X : Type)
  : @IsUStructure X (trivial_ucloseness X).
Proof.
  snapply Build_IsUStructure.
  - exact (fun _ _ => idpath).
  - exact (fun _ _ _ p => p^).
  - exact (fun _ _ _ _ p q => p @ q).
  - exact (fun _ _ _ => idmap).
Defined. (* data: the laws act on paths *)

(** The truncated structure: the [n-2]-truncated paths at level [n]. *)
Definition trunc_ucloseness (X : Type) : UCloseness X
  := fun n x y => Tr (trunc_index_inc (-2) n) (x = y).

Definition isustructure_trunc (X : Type)
  : @IsUStructure X (trunc_ucloseness X).
Proof.
  snapply Build_IsUStructure; unfold us_rel, trunc_ucloseness.
  - intros n x; exact (tr idpath).
  - intros n x y h; strip_truncations; exact (tr h^).
  - intros n x y z h1 h2; strip_truncations; exact (tr (h1 @ h2)).
  - intros n x y h; strip_truncations; exact (tr h).
Defined. (* data: the laws act on truncated paths *)

Example trunc_ucloseness_zero (X : Type) (x y : X)
  : trunc_ucloseness X 0 x y = Tr (-2) (x = y)
  := idpath.

(** * 2. The structure on sequences *)

(** Sequences are close at level [n] when their first [n] terms agree. *)
Global Instance ucloseness_seq {X : Type} : UCloseness (nat -> X) | 10
  := seq_agree_lt.

Global Instance isustructure_seq {X : Type} : IsUStructure (nat -> X).
Proof.
  snapply Build_IsUStructure.
  - exact (fun _ _ _ _ => idpath).
  - exact (fun _ _ _ h m hm => (h m hm)^).
  - exact (fun _ _ _ _ h1 h2 m hm => h1 m hm @ h2 m hm).
  - exact (fun _ _ _ h m hm => h m _).
Defined. (* data: the laws act on paths *)

Definition seq_us_zero {X : Type} (s t : nat -> X) : s =[0] t
  := fun n hn => Empty_rec (not_lt_zero_r n hn).

Definition seq_cons_us {X : Type} {n : nat} {s t : nat -> X} {x : X}
  (h : s =[n] t)
  : seq_cons x s =[n.+1] seq_cons x t.
Proof.
  intros m hm; destruct m.
  - reflexivity.
  - exact (h m _).
Defined. (* data: the paths are computed with *)

Example seq_cons_us_head {X : Type} (x : X) (s t : nat -> X)
  : seq_cons_us (n := 0) (x := x) (seq_us_zero s t) 0 _ = idpath
  := idpath.

(** Agreement below [n] is equality of the restrictions to [n]. *)
Definition list_restrict_eq_iff_seq_us {A : Type} {n : nat} {s t : nat -> A}
  : list_restrict s n = list_restrict t n <-> s =[n] t.
Proof.
  split.
  - intros h m hm.
    lhs_V exact (nth'_list_restrict s ((length_list_restrict _ _)^ # hm)).
    rhs_V exact (nth'_list_restrict t ((length_list_restrict _ _)^ # hm)).
    exact (nth'_path_list h _ _).
  - intro h.
    apply (path_list_nth' _ _
            (length_list_restrict s n @ (length_list_restrict t n)^)).
    intros i Hi.
    lhs snapply nth'_list_restrict.
    rhs snapply nth'_list_restrict.
    exact (h i ((length_list_restrict s n) # Hi)).
Defined. (* data: the paths are computed with *)

(** * 3. Continuity *)

Definition IsUContinuous {X Y : Type} `{UCloseness X, UCloseness Y} (p : X -> Y)
  : Type
  := forall (u : X) (m : nat), {n : nat & forall v : X, u =[n] v -> p u =[m] p v}.

Definition IsUniformlyContinuous {X Y : Type} `{UCloseness X, UCloseness Y}
  (p : X -> Y)
  : Type
  := forall m : nat, {n : nat & forall u v : X, u =[n] v -> p u =[m] p v}.

(** Into paths, a modulus depends only on the map. *)
Definition IsUModulus {X Y : Type} `{UCloseness X} (n : nat) (p : X -> Y) : Type
  := forall u v : X, u =[n] v -> p u = p v.

Definition isuniformlycontinuous_isumodulus {X Y : Type} `{UCloseness X}
  {p : X -> Y} {n : nat} (c : IsUModulus n p)
  : @IsUniformlyContinuous X Y _ (trivial_ucloseness Y) p
  := fun m => (n; c).

Definition isucontinuous_isuniformlycontinuous {X Y : Type}
  `{UCloseness X, UCloseness Y} (p : X -> Y)
  : IsUniformlyContinuous p -> IsUContinuous p
  := fun uc u m => ((uc m).1; fun v => (uc m).2 u v).

Example isumodulus_const {X Y : Type} `{UCloseness X} (y : Y)
  : IsUModulus 0 (fun _ : X => y)
  := fun _ _ _ => idpath.

(** A uniformly continuous map takes pointwise equal sequences to close
    values. *)
Definition isuniformlycontinuous_pointwise {X Y : Type} `{UCloseness Y}
  (p : (nat -> X) -> Y) {m : nat} (c : IsUniformlyContinuous p)
  {u v : nat -> X} (h : u == v)
  : p u =[m] p v
  := (c m).2 u v (fun k _ => h k).

(** Composing with [seq_cons] lowers a modulus by one. *)
Definition isumodulus_seq_cons {X Y : Type} (p : (nat -> X) -> Y) (n : nat)
  (b : X) (hSn : IsUModulus n.+1 p)
  : IsUModulus n (p o seq_cons b)
  := fun u v huv => hSn _ _ (seq_cons_us huv).
