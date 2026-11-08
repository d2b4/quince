(** The families model has universes and a cumulative hierarchy of
    them. Over a universe [(U, El)] of sets, a code [u] with a decoding
    [l : El u -> U] of its elements is a Tarski universe of the
    families model: [U] in [Γ] is the constant family [u], and the
    decoding of a term [a] is [l ∘ a]; a code [c] in [El u] decoding to
    a code of the unit type is a code for the unit type. Then a concrete
    universe of sets: codes for [nat], the unit type and each universe
    [Uₙ], where [Uₙ] is the set of codes of level at most [n] and the
    code of [Uₙ] has level [n + 1]. The families model over all codes
    has the cumulative hierarchy [U₀, U₁, ...], with lifts the
    inclusions, and the unit type in each universe.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages: section 2.1.6 (pages 12-13),
    rules U-F and El-F, and Definition 3.20 (page 36) for the form of a
    universe, a closed type with a type over it. Hofmann's universe in
    the set-theoretic model (page 36) is the impredicative [Prop] of the
    Calculus of Constructions, with [Prop] the two truth values; the
    universes of codes and their cumulative hierarchy here are this
    file's. The families cwf is that of [CwFFamilies], an instance of
    Castellan, Clairambault and Dybjer, arXiv 1904.00827v2,
    Definition 1 (pages 6-7), which the paper does not give as a
    model.

    Contents:
    1. Universes in the families model
    2. A universe of codes with levels
    3. The cumulative hierarchy of the families model

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFUnit CwFFamiliesUnitId CwFUniverse
  CwFUniverseHierarchy.

(** * 1. Universes in the families model *)

Section FamiliesUniverse.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation M := (fam_cwf U El).

  Context (u : U) (l : El u -> U).

  Definition fam_univ : UnivStr M.
  Proof.
    snapply (@Build_UnivStr _ _ M (fun Γ _ => u)).
    - intros Γ Δ s. reflexivity.
    - intros Γ a. exact (l o a).
    - intros Γ Δ s a. reflexivity.
  Defined. (* data: the universe is the constant family, decoding by l *)

  Example fam_univ_el (Γ : HSet) (a : Γ -> El u) (γ : Γ) : univ_el fam_univ a γ = l (a γ)
    := idpath.

  Example fam_univ_subst {Γ Δ : HSet} (s : Δ -> Γ) (a : Γ -> El u) (δ : Δ)
    : univ_subst fam_univ s a δ = a (s δ) := idpath.

  (** A code of the unit type in [El u]. *)
  Definition fam_univ_unit (u₁ : U) (ct : Contr (El u₁)) (c : El u) (e : l c = u₁)
    : UnivUnit fam_univ (fam_unit_str U El u₁ ct).
  Proof.
    snapply (@Build_UnivUnit _ _ M fam_univ _ (fun Γ _ => c)).
    - intro Γ. exact (ap (fun x _ => x) e).
    - intros Γ Δ s. reflexivity.
  Defined. (* data: the code is the constant family c *)

  Example fam_univ_unit_code (u₁ : U) (ct : Contr (El u₁)) (c : El u) (e : l c = u₁)
    (Γ : HSet) (γ : Γ) : univ_unit_code (fam_univ_unit u₁ ct c e) Γ γ = c := idpath.

End FamiliesUniverse.

(** * 2. A universe of codes with levels *)

Inductive code : Type0 :=
| cnat : code
| cunit : code
| cuniv : nat -> code.

Definition code_level (c : code) : nat :=
  match c with
  | cnat => 0
  | cunit => 0
  | cuniv n => S n
  end.

Definition code_nat (c : code) : nat :=
  match c with
  | cnat => 0
  | cunit => 1
  | cuniv n => S (S n)
  end.

Definition nat_code (k : nat) : code :=
  match k with
  | O => cnat
  | S O => cunit
  | S (S n) => cuniv n
  end.

Definition nat_code_code_nat (c : code) : nat_code (code_nat c) = c.
Proof. destruct c; reflexivity. Defined. (* computes: decidablepaths_code transports along it *)

#[export] Instance decidablepaths_code : DecidablePaths code.
Proof.
  intros c d. destruct (dec_paths (code_nat c) (code_nat d)) as [p | q].
  - exact (inl ((nat_code_code_nat c)^ @ ap nat_code p @ nat_code_code_nat d)).
  - exact (inr (fun e => q (ap code_nat e))).
Defined. (* computes: dec_code_univ *)

Example dec_code_univ : dec_paths (cuniv 2) (cuniv 2) = inl idpath := idpath.

Definition code_hset : HSet := Build_HSet code.

(** [Uₙ], the codes of level at most [n]. *)
Definition ucode (n : nat) : HSet := Build_HSet {c : code & (code_level c <= n)%nat}.

Definition code_el (c : code) : HSet :=
  match c with
  | cnat => Build_HSet nat
  | cunit => unit_hset
  | cuniv n => ucode n
  end.

Example code_el_univ (n : nat) : code_el (cuniv n) = ucode n := idpath.

(** * 3. The cumulative hierarchy of the families model *)

Section CodeHierarchy.

  Context `{Funext}.

  Local Notation M := (fam_cwf code_hset code_el).

  Definition code_univ (n : nat) : UnivStr M := fam_univ code_hset code_el (cuniv n) pr1.

  Definition code_hierarchy : UnivHierarchy M.
  Proof.
    snapply (@Build_UnivHierarchy _ _ M code_univ).
    - intros n Γ γ. exact (cuniv n; leq_refl _).
    - intros n Γ. reflexivity.
    - intros n Γ Δ s. reflexivity.
    - intros n Γ a γ. exact ((a γ).1; leq_succ_r (a γ).2).
    - intros n Γ a. reflexivity.
    - intros n Γ Δ s a. reflexivity.
  Defined. (* data: codes and lifts are the inclusions of levels *)

  Example code_hierarchy_code (n : nat) (Γ : HSet) (γ : Γ)
    : (hier_code code_hierarchy n Γ γ).1 = cuniv n := idpath.

  (** [U₀] lifted twice decodes to [U₀]. *)
  Example code_hierarchy_lift_two (Γ : HSet) (γ : Γ)
    : univ_el (hier_univ code_hierarchy 3) (hier_code_by code_hierarchy 2 0 Γ) γ = cuniv 0
    := idpath.

  Definition code_univ_unit (n : nat)
    : UnivUnit (code_univ n) (fam_unit_str code_hset code_el cunit contr_unit).
  Proof.
    exact (fam_univ_unit code_hset code_el (cuniv n) pr1 cunit contr_unit
             (cunit; leq_zero_l n) idpath).
  Defined. (* data: the code of the unit type at every level *)

  Example code_univ_unit_el (n : nat) (Γ : HSet) (γ : Γ)
    : univ_el (code_univ n) (univ_unit_code (code_univ_unit n) Γ) γ = cunit := idpath.

  (** The code of [nat] in [U₀] decodes to [nat]. *)
  Example code_univ_nat (Γ : HSet) (γ : Γ)
    : code_el (univ_el (code_univ 0) (Γ := Γ) (fun _ => (cnat; leq_refl 0)) γ) = Build_HSet nat
    := idpath.

End CodeHierarchy.
