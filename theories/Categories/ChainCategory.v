(** The chain precategories. The precategory ω of the natural numbers
    under [≤], one morphism [m → n] when [m ≤ n], and for each [n] the
    chain [[n]], its full subcategory on [0, 1, ..., n], a linear order
    on [n + 1] objects, so that [[n]] is the shape of an [n]-simplex.
    Both are strict and univalent. The discrete precategory on [n]
    objects closes the file.

    Re-proved from Coq-HoTT Categories.ChainCategory ([omega], [chain],
    [isstrict_omega], [isstrict_chain], [iscategory_omega],
    [iscategory_chain]) and Categories.NatCategory ([nat_category]);
    Jason Gross. ω is [Category.preorder_precategory] of the poset
    [nat_poset], so its univalence is [Univalent.isunivalent_poset],
    where Coq-HoTT proves it again; the discrete precategory on [n]
    objects is [StrictCategory.discrete_precategory] of the kernel's
    [Fin n], where Coq-HoTT defines a type [CardinalityRepresentative]
    and takes the indiscrete precategory for [n ≤ 1]. The notations
    [[n]], [[ω]] and the numerals for [nat_category] are not kept.

    Contents:
    1. The poset of natural numbers and the precategory ω
    2. The chains [[n]]
    3. Discrete precategories on [n] objects

    Layer: Categories.
    Dependencies: Category, Univalent, SigmaCategory, SigmaUnivalent,
    StrictCategory; Hierarchy Operations, Notations, Orders,
    OrderStructures; HoTT Basics, Types, Spaces.Nat.Core,
    Spaces.Finite.Fin.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders OrderStructures.
From Quince.Categories Require Import Category Univalent SigmaCategory SigmaUnivalent
  StrictCategory.

Local Open Scope nat_scope.
Local Open Scope hierarchy_scope.

(** * 1. The poset of natural numbers and the precategory ω *)

#[local] Instance le_nat : Le nat := leq.

#[local] Instance ispartialorder_nat : IsPartialOrder nat.
Proof.
  snapply Build_IsPartialOrder.
  - snapply Build_IsPreOrder.
    + intros m n. exact _.
    + intro n. exact (leq_refl n).
    + intros k m n p q. exact (leq_trans p q).
  - intros m n p q. exact (leq_antisym p q).
Defined. (* computes: composition in omega is [leq_trans], [omega_comp] *)

(** The natural numbers under [≤]. *)
Definition nat_poset : Poset := Build_Poset nat le_nat ispartialorder_nat.

Example nat_poset_le (m n : nat_poset) : (m ≤ n) = (m <= n) := idpath.

(** ω: a morphism [m → n] is a proof of [m ≤ n]. *)
Definition omega : PreCategory := preorder_precategory (poset_preorder nat_poset).

Example omega_hom (m n : omega) : hom m n = (m <= n) := idpath.

Example omega_comp (k m n : omega) (p : k <= m) (q : m <= n)
  : @cat_comp omega _ _ k m n p q = leq_trans p q := idpath.

Theorem isstrict_omega : IsStrictCategory omega.
Proof. exact _. Qed.

Theorem isunivalent_omega : IsUnivalent omega.
Proof. exact (isunivalent_poset nat_poset). Qed.

(** * 2. The chains [[n]] *)

(** [[n]], the full subcategory of ω on [m ≤ n]: [n + 1] objects in a
    line. *)
Definition chain (n : nat) : PreCategory := full_subcategory omega (fun m => m <= n).

Example chain_hom (n : nat) (a b : chain n) : hom a b = (a.1 <= b.1) := idpath.

(** The two endpoints of [[1]], and the one morphism between them. *)
Example chain_one_arrow : @hom (chain 1) _ (0; leq_zero_l 1) (1; leq_refl 1) := leq_zero_l 1.

Theorem isstrict_chain (n : nat) : IsStrictCategory (chain n).
Proof. exact _. Qed.

Theorem isunivalent_chain (n : nat) : IsUnivalent (chain n).
Proof. exact (isunivalent_full_subcategory omega _ isunivalent_omega). Qed.

(** * 3. Discrete precategories on [n] objects *)

(** The discrete precategory on the [n] elements of [Fin n]. *)
Definition nat_category (n : nat) : PreCategory := discrete_precategory (Fin n).

Example nat_category_two_ob : cat_ob (nat_category 2) = Fin 2 := idpath.

Theorem isstrict_nat_category (n : nat) : IsStrictCategory (nat_category n).
Proof. exact _. Qed.

Theorem isunivalent_nat_category (n : nat) : IsUnivalent (nat_category n).
Proof. exact (isunivalent_discrete (Fin n)). Qed.
