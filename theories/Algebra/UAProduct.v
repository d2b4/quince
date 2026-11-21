(** Product algebras. A family of algebras [A i] over any index type
    [I] has a product: its carrier at a sort is the product of the
    carriers there, and its operations act coordinatewise. The
    projections are homomorphisms, and a family of homomorphisms into
    the factors is one homomorphism into the product: the product is
    the categorical product of algebras. The binary product is the
    product over [Bool].

    Re-proved from Coq-HoTT Classes.theory.ua_prod_algebra
    ([ProdAlgebra], [hom_proj_prod_algebra], [hom_prod_algebra_mapin],
    [ump_prod_algebra], [BinProdAlgebra], [fst_prod_algebra],
    [snd_prod_algebra], [ump_bin_prod_algebra]; the module names no
    author), for the finite arities of [UAlgebra]: an operation takes
    its arguments as one family, so the product's operation is defined
    at once rather than by recursion on the symbol's type, and each
    operation preserved by reflexivity or by one [funext].

    Contents:
    1. The product algebra
    2. Projections
    3. The universal property
    4. Binary products

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.ua_prod_algebra; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 188 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import UAlgebra UAHom.

(** * 1. The product algebra *)

Section ProdAlgebra.

  Context `{Funext} {σ : Signature} (I : Type) (A : I -> UAlgebra σ).

  Definition prod_carriers : Carriers σ := fun s => forall i, A i s.

  Definition prod_ops (u : ua_symbol σ) : Operation prod_carriers u
    := fun a i => ops (A i) u (fun j => a j i).

  Definition prod_ualgebra : UAlgebra σ := Build_UAlgebra prod_carriers prod_ops.

  (** * 2. Projections *)

  Global Instance isuahom_proj_prod (i : I) : IsUAHom (fun s (c : prod_ualgebra s) => c i).
  Proof. intros u a. reflexivity. Defined. (* data: an instance whose fields are computed with *)

  Definition uahom_proj_prod (i : I) : UAHom prod_ualgebra (A i)
    := Build_UAHom (fun s (c : prod_ualgebra s) => c i).

  (** * 3. The universal property *)

  Context (C : UAlgebra σ).

  Global Instance isuahom_prod_mapin (f : forall i, UAHom C (A i))
    : IsUAHom (B := prod_ualgebra) (fun s (x : C s) i => f i s x).
  Proof. intros u a. funext i. exact (oppreserving_hom (f i) u a). Qed.

  Definition uahom_prod_mapin (f : forall i, UAHom C (A i)) : UAHom C prod_ualgebra
    := @Build_UAHom _ C prod_ualgebra (fun s (x : C s) i => f i s x) _.

  Definition uahom_prod_mapout (f : UAHom C prod_ualgebra) (i : I) : UAHom C (A i)
    := uahom_compose (uahom_proj_prod i) f.

  (** Homomorphisms into the product are families of homomorphisms
      into the factors. *)
  Theorem equiv_uahom_prod : (forall i, UAHom C (A i)) <~> UAHom C prod_ualgebra.
  Proof.
    apply (equiv_adjointify uahom_prod_mapin uahom_prod_mapout).
    - intro f. by apply path_uahom.
    - intro f. funext i. by apply path_uahom.
  Defined. (* data: an equivalence, whose map is uahom_prod_mapin *)

  Lemma uahom_proj_prod_mapin (f : forall i, UAHom C (A i)) (i : I)
    : uahom_compose (uahom_proj_prod i) (uahom_prod_mapin f) = f i.
  Proof. by apply path_uahom. Qed.

End ProdAlgebra.

Arguments prod_ualgebra {_ σ} I A.
Arguments uahom_proj_prod {_ σ I A} i.
Arguments uahom_prod_mapin {_ σ I A C} f.

(** The product of two copies of the natural numbers adds coordinatewise. *)
Example prod_ualgebra_nat `{Funext} (a : Fin 2 -> Bool -> nat)
  : ops (prod_ualgebra Bool (fun _ => nat_pointed_magma)) true a false
    = nat_add (a (inl (inr tt)) false) (a (inr tt) false)
  := idpath.

(** * 4. Binary products *)

Section BinProd.

  Context `{Funext} {σ : Signature} (A B : UAlgebra σ).

  Definition bin_prod_family (b : Bool) : UAlgebra σ := if b then B else A.

  Definition bin_prod_ualgebra : UAlgebra σ := prod_ualgebra Bool bin_prod_family.

  Definition uahom_fst_prod : UAHom bin_prod_ualgebra A := uahom_proj_prod (A := bin_prod_family) false.

  Definition uahom_snd_prod : UAHom bin_prod_ualgebra B := uahom_proj_prod (A := bin_prod_family) true.

  Definition equiv_uahom_bin_prod (C : UAlgebra σ)
    : UAHom C A * UAHom C B <~> UAHom C bin_prod_ualgebra
    := equiv_uahom_prod Bool bin_prod_family C
         oE (equiv_bool_forall_prod (fun b => UAHom C (bin_prod_family b)))^-1.

End BinProd.

Example equiv_uahom_bin_prod_fst `{Funext} {σ : Signature} (A B C : UAlgebra σ)
  (f : UAHom C A) (g : UAHom C B) (s : ua_sort σ) (x : C s)
  : equiv_uahom_bin_prod A B C (f, g) s x false = f s x
  := idpath.
