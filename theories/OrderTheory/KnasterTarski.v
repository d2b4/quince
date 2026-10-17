(** The Knaster-Tarski theorem: a monotone endomap of a complete
    lattice has a least fixpoint, the infimum of its prefixpoints, and a
    greatest fixpoint, the supremum of its postfixpoints; each bounds
    every fixpoint.

    Original. Statement list from Mathlib Order.FixedPoints (lfp, gfp,
    lfp_le, le_lfp, map_lfp, isLeast_lfp and their duals), nothing
    copied; the complete lattice is Hierarchy/CompleteLattice.

    Contents:
    1. The least fixpoint [lfp]
    2. The greatest fixpoint [gfp]
    3. An example

    Layer: OrderTheory.
    Dependencies: Hierarchy Operations, Notations, Orders, Lattice,
    LatticeOrder, CompleteLattice, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder
  CompleteLattice.
Local Open Scope hierarchy_scope.

Section KnasterTarski.

  Context {A : Type} `{IsCompleteLattice A}
    (f : A -> A) (mono : forall x y : A, x ≤ y -> f x ≤ f y).

  (** * 1. The least fixpoint *)

  Definition lfp : A := inf (fun p : { a : A & f a ≤ a } => p.1).

  Definition lfp_le (a : A) (h : f a ≤ a) : lfp ≤ a
    := inf_lower_bound (fun p : { a : A & f a ≤ a } => p.1) (exist (fun a : A => f a ≤ a) a h).

  Definition le_lfp (a : A) (h : forall b : A, f b ≤ b -> a ≤ b) : a ≤ lfp
    := inf_greatest (fun p : { a : A & f a ≤ a } => p.1) a (fun p => h p.1 p.2).

  Lemma lfp_prefixpoint : f lfp ≤ lfp.
  Proof.
    apply le_lfp. intros b hb. exact (transitivity (mono _ _ (lfp_le b hb)) hb).
  Qed.

  Theorem lfp_fixpoint : f lfp = lfp.
  Proof.
    apply antisymm_lattice_le.
    - exact lfp_prefixpoint.
    - exact (lfp_le _ (mono _ _ lfp_prefixpoint)).
  Qed.

  Definition lfp_least (a : A) (e : f a = a) : lfp ≤ a
    := lfp_le a (transport (fun w => w ≤ a) e^ (reflexivity a)).

  (** * 2. The greatest fixpoint *)

  Definition gfp : A := sup (fun p : { a : A & a ≤ f a } => p.1).

  Definition le_gfp (a : A) (h : a ≤ f a) : a ≤ gfp
    := sup_upper_bound (fun p : { a : A & a ≤ f a } => p.1) (exist (fun a : A => a ≤ f a) a h).

  Definition gfp_le (a : A) (h : forall b : A, b ≤ f b -> b ≤ a) : gfp ≤ a
    := sup_least (fun p : { a : A & a ≤ f a } => p.1) a (fun p => h p.1 p.2).

  Lemma gfp_postfixpoint : gfp ≤ f gfp.
  Proof.
    apply gfp_le. intros b hb. exact (transitivity hb (mono _ _ (le_gfp b hb))).
  Qed.

  Theorem gfp_fixpoint : f gfp = gfp.
  Proof.
    apply antisymm_lattice_le.
    - exact (le_gfp _ (mono _ _ gfp_postfixpoint)).
    - exact gfp_postfixpoint.
  Qed.

  Definition gfp_greatest (a : A) (e : f a = a) : a ≤ gfp
    := le_gfp a (transport (fun w => a ≤ w) e^ (reflexivity a)).

  Definition lfp_le_gfp : lfp ≤ gfp := lfp_le gfp (transport (fun w => w ≤ gfp) gfp_fixpoint^ (reflexivity gfp)).

End KnasterTarski.

(** * 3. An example *)

Section Example.

  #[local] Instance meet_unit : Meet Unit := fun _ _ => tt.
  #[local] Instance join_unit : Join Unit := fun _ _ => tt.
  #[local] Instance sup_unit : Sup Unit := fun _ _ => tt.

  #[local] Instance iscompletelattice_unit : IsCompleteLattice Unit.
  Proof.
    constructor.
    - constructor; [constructor | constructor | |]; try exact _; intros; apply path_contr.
    - intros I f i. apply path_contr.
    - intros I f y h. apply path_contr.
  Qed.

  Example lfp_unit : lfp (A := Unit) idmap = tt := idpath.
  Example gfp_unit : gfp (A := Unit) idmap = tt := idpath.

End Example.
