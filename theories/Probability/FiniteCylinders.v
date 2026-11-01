(** Finite cylinders of sequences, and products over the first [N]
    places reindexed by an involution. A finite cylinder
    [{h | h k ∈ A k for k < N}], each [A k] measurable, is an
    intersection of coordinate events; the finite cylinders are a
    π-system, measurable for the σ-algebra of sequences, and contain the
    cylinders that generate it. An involution of the first [N] places is
    an equivalence of [FinNat N], so it leaves a product over them
    unchanged. Probability/SampleExchange compares laws of sequences on
    these cylinders.

    Original.

    Contents:
    1. Products reindexed by an involution
    2. Finite cylinders

    Layer: Probability.
    Dependencies: FiniteSelection; Measure SigmaAlgebra, SigmaGenerated,
    MeasurableMap, PiLambda, SequenceSigma; Combinatorics FiniteTypes,
    FiniteClosure, FiniteSum, FiniteSumTypes, FiniteProduct; Reals
    Axioms, Derived, Ring, Order; Hierarchy FinSets, FinNat,
    Operations, Notations, HPropLattice, Subsets; HoTT Basics, Types,
    Universes.TruncType, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.TruncType ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum FiniteSumTypes
  FiniteProduct.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap PiLambda
  SequenceSigma.
From Quince.Probability Require Import FiniteSelection.

Local Open Scope hierarchy_scope.

(** * 1. Products reindexed by an involution *)

(** A product over the first [N] places is a product over [Fin N]. *)
Lemma sel_prod_fprod (p : nat -> R) (N : nat)
  : sel_prod p (fun _ => true) N = fprod (fun k : Fin N => p (fin_to_nat k)).
Proof.
  induction N as [| N IH].
  - exact (@fsum_fin_zero R mult one _ _ _)^.
  - refine (_ @ (fprod_unit _)^). cbn. exact (ap (fun w => w * _) IH).
Qed.

Section Involution.

  Context (N : nat) (pi : nat -> nat) (hpi : forall k, (k < N)%nat -> (pi k < N)%nat)
    (inv : forall k, (k < N)%nat -> pi (pi k) = k).

  #[local] Instance finite_finnat : Finite (FinNat N)
    := finite_equiv' (Fin N) (equiv_fin_finnat N) _.

  (** [pi] on the places below [N]. *)
  Definition finnat_inv (u : FinNat N) : FinNat N := (pi u.1; hpi u.1 u.2).

  Example finnat_inv_fst (u : FinNat N) : (finnat_inv u).1 = pi u.1 := idpath.

  Definition equiv_finnat_inv : FinNat N <~> FinNat N
    := equiv_involution finnat_inv
         (fun u => path_sigma_hprop (finnat_inv (finnat_inv u)) u (inv u.1 u.2)).

  Example equiv_finnat_inv_at (u : FinNat N) : equiv_finnat_inv u = finnat_inv u := idpath.

  (** An involution of the first [N] places leaves their product unchanged. *)
  Lemma sel_prod_involution (p : nat -> R)
    : sel_prod (fun k => p (pi k)) (fun _ => true) N = sel_prod p (fun _ => true) N.
  Proof.
    rewrite !sel_prod_fprod.
    refine (fprod_equiv (equiv_fin_finnat N) (fun u => p (pi u.1)) @ _).
    refine (_ @ (fprod_equiv (equiv_fin_finnat N) (fun u => p u.1))^).
    exact (fprod_equiv equiv_finnat_inv (fun u => p u.1)).
  Qed.

End Involution.

(** * 2. Finite cylinders *)

(** [A k] on the places below [N], and [⊤] above. *)
Definition pad {Z : Type} (N : nat) (A : nat -> Z -> HProp) (k : nat) : Z -> HProp
  := match dec (k < N)%nat with inl _ => A k | inr _ => ⊤ end.

Lemma pad_below {Z : Type} (N : nat) (A : nat -> Z -> HProp) (k : nat) (lk : (k < N)%nat)
  (w : Z) : pad N A k w <-> A k w.
Proof.
  unfold pad. destruct (dec (k < N)%nat) as [_ | n]; [exact (idmap, idmap) |].
  elim (n lk).
Qed.

Lemma pad_above {Z : Type} (N : nat) (A : nat -> Z -> HProp) (k : nat) (lk : ~ (k < N)%nat)
  (w : Z) : pad N A k w.
Proof.
  unfold pad. destruct (dec (k < N)%nat) as [l | _]; [elim (lk l) | exact tt].
Qed.

Section Cylinders.

  Context `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z}.

  #[local] Existing Instance measurable_seq.
  #[local] Instance issigmaalgebra_seq : IsSigmaAlgebra (nat -> Z) := issigmaalgebra_generated _.

  (** [{h | h k ∈ A k for every k < N}], each [A k] measurable. *)
  Definition IsFiniteCylinder (E : (nat -> Z) -> HProp) : Type
    := {N : nat & {A : nat -> Z -> HProp & ((forall k, is_measurable (A k))
         * (forall h, E h <-> forall k, (k < N)%nat -> A k (h k)))%type}}.

  (** The whole space is a finite cylinder on no places. *)
  Example isfinitecylinder_top : IsFiniteCylinder (fun _ => ⊤)
    := (0%nat; (fun _ => ⊤; (fun _ => measurable_top,
          fun h => (fun _ k lk => Empty_rec (not_lt_zero_r k lk), fun _ => tt)))).

  Lemma measurable_pad (N : nat) (A : nat -> Z -> HProp) (mA : forall k, is_measurable (A k))
    (k : nat) : is_measurable (pad N A k).
  Proof.
    unfold pad. destruct (dec (k < N)%nat); [exact (mA k) | exact measurable_top].
  Qed.

  (** A finite cylinder read on more places. *)
  Lemma cylinder_widen (N N' : nat) (le : (N <= N')%nat) (A : nat -> Z -> HProp) (h : nat -> Z)
    : (forall k, (k < N)%nat -> A k (h k)) <-> (forall k, (k < N')%nat -> pad N A k (h k)).
  Proof.
    split.
    - intros a k lk. destruct (dec (k < N)%nat) as [l | n].
      + exact (snd (pad_below N A k l _) (a k l)).
      + exact (pad_above N A k n _).
    - intros a k lk. exact (fst (pad_below N A k lk _) (a k (lt_lt_leq_trans lk le))).
  Qed.

  Global Instance ispisystem_finite_cylinder : IsPiSystem IsFiniteCylinder.
  Proof.
    intros U V [N [A [mA hA]]] [M [B [mB hB]]].
    refine ((N + M)%nat; (fun k => pad N A k ⊓ pad M B k;
                    (fun k => measurable_meet _ _ (measurable_pad N A mA k)
                                (measurable_pad M B mB k), _))).
    intro h. split.
    - intros [u v] k lk.
      exact (fst (cylinder_widen N (N + M)%nat _ A h) (fst (hA h) u) k lk,
             fst (cylinder_widen M (N + M)%nat _ B h) (fst (hB h) v) k lk).
    - intro a. split.
      + exact (snd (hA h) (snd (cylinder_widen N (N + M)%nat _ A h) (fun k lk => fst (a k lk)))).
      + exact (snd (hB h) (snd (cylinder_widen M (N + M)%nat _ B h) (fun k lk => snd (a k lk)))).
  Qed.

  (** A finite cylinder is an intersection of coordinate events. *)
  Lemma finite_cylinder_sel (E : (nat -> Z) -> HProp) (c : IsFiniteCylinder E)
    : E = sel_inter (fun k h => c.2.1 k (h k)) (fun _ => true) c.1.
  Proof.
    destruct c as [N [A [mA hA]]]. apply path_forall; intro h. apply path_iff_hprop.
    - intro e. apply (snd (sel_inter_iff _ _ _ h)). intros k lk _. exact (fst (hA h) e k lk).
    - intro e. apply (snd (hA h)). intros k lk. exact (fst (sel_inter_iff _ _ _ h) e k lk idpath).
  Qed.

  Lemma measurable_finite_cylinder (E : (nat -> Z) -> HProp) (c : IsFiniteCylinder E)
    : is_measurable E.
  Proof.
    rewrite (finite_cylinder_sel E c). refine (measurable_sel_inter _ _ _ _). intro k.
    exact (measurable_coord k _ (fst c.2.2 k)).
  Qed.

  (** A cylinder [{h | h k ∈ U}] is a finite cylinder on [k + 1] places. *)
  Lemma finite_of_cylinder (E : (nat -> Z) -> HProp) (c : is_cylinder E) : IsFiniteCylinder E.
  Proof.
    destruct c as [k [U [mU p]]]. destruct p.
    refine (S k; (fun j => match dec (j = k) with inl _ => U | inr _ => ⊤ end; (_, _))).
    - intro j. destruct (dec (j = k)); [exact mU | exact measurable_top].
    - intro h. split.
      + intros u j lj. destruct (dec (j = k)) as [p | _]; [destruct p; exact u | exact tt].
      + intro a. pose proof (a k (leq_refl _)) as u. cbn in u.
        destruct (dec (k = k)) as [_ | n]; [exact u | elim (n idpath)].
  Qed.

End Cylinders.
