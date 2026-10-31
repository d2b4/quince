(** The sequent calculus of regular logic. A theory is a family of
    sequents [φ ⊢_n ψ] between regular formulas in each scope
    ([RegTheory]). Derivability [rderiv T φ ψ] in scope [n] is generated
    by the theory's sequents and the rules of Butz's calculus: identity
    and cut; substitution along any [σ : Fin m -> term n]; [⊤]; the
    conjunction rules; the existential rule in both directions,
    [∃ψ ⊢_n p] exactly when [ψ ⊢_{n+1} ↑p]; the Frobenius rule
    [∃ψ ∧ p ⊢_n ∃(ψ ∧ ↑p)]; and reflexivity, symmetry
    and transitivity of equality, with its congruence for function
    symbols and its substitution into atoms.

    Derived here: weakening ([rd_weaken]), the projections and pairing
    of [∧] as sequents, monotonicity of [∧] and [∃] ([rd_and_mono],
    [rd_ex_mono]), and the introduction of [∃] at a term
    ([rd_ex_intro]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 4, rules 1.1
    to 3.5 (pp. 19-20). Butz's contexts are finite sets of named
    variables, with rule 1.3 adding a variable and rule 1.4 substituting
    a term for one; here a scope is a number, and the single rule
    [rd_subst] along a substitution gives both, and renaming. The
    equality rules 3.1 to 3.5, stated there for variables, are stated
    for terms, which [rd_subst] makes equivalent.

    The Frobenius rule [rd_frob] is not among Butz's rules, and does not
    follow from them: his rule 2.3 has no side formula. Reading
    formulas in scope [n] as maps [A^n -> L] into a complete lattice,
    with [∃] as a join over [A] and [s = t] as [⊤] or [⊥], satisfies
    every rule 1.1 to 3.5 in any complete lattice, but Frobenius only in
    a distributive one; in the diamond [M₃] with atoms [a, b, c], [A]
    with two points, [P] read as [a, b] and a nullary [Q] as [c], the
    sequent [∃P ∧ Q ⊢_0 ∃(P ∧ ↑Q)] fails. Butz's Lemma 4.2 (i), left
    there as an exercise, needs it. The rule is the one Jacobs, *Categorical
    Logic and Type Theory* (Elsevier, 1999), builds into the
    elimination of [∃] by its side context [Ξ] (Fig. 4.1, p. 225; p. 195:
    "The Frobenius property is thus a result of the parametrised
    formulation of this rule involving a proposition context").

    Contents:
    1. Theories and derivations
    2. Derived rules

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax; TypeTheory Binding,
    Substitution; Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax.

(** * 1. Theories and derivations *)

(** A set of sequents in each scope. *)
Definition RegTheory (Sg : FolSig) : Type := forall n : nat, rform Sg n -> rform Sg n -> Type.

(** The empty theory. *)
Definition reg_empty_theory (Sg : FolSig) : RegTheory Sg := fun _ _ _ => Empty.

Example reg_empty_theory_unfold (Sg : FolSig) {n : nat} (φ ψ : rform Sg n)
  : reg_empty_theory Sg n φ ψ = Empty := idpath.

Section Calculus.

  Context {Sg : FolSig} (T : RegTheory Sg).

  Inductive rderiv : forall {n : nat}, rform Sg n -> rform Sg n -> Type :=
  | rd_ax {n : nat} (φ ψ : rform Sg n) : T n φ ψ -> rderiv φ ψ
  (* 1.1, 1.2 *)
  | rd_refl {n : nat} (φ : rform Sg n) : rderiv φ φ
  | rd_cut {n : nat} (φ ψ χ : rform Sg n) : rderiv φ ψ -> rderiv ψ χ -> rderiv φ χ
  (* 1.3 and 1.4 *)
  | rd_subst {m n : nat} (φ ψ : rform Sg m) (σ : Fin m -> term Sg n)
    : rderiv φ ψ -> rderiv (rsubst φ σ) (rsubst ψ σ)
  (* 2.1, 2.2 *)
  | rd_top {n : nat} (φ : rform Sg n) : rderiv φ rtop
  | rd_and_l {n : nat} (χ φ ψ : rform Sg n) : rderiv χ (rand φ ψ) -> rderiv χ φ
  | rd_and_r {n : nat} (χ φ ψ : rform Sg n) : rderiv χ (rand φ ψ) -> rderiv χ ψ
  | rd_and_intro {n : nat} (χ φ ψ : rform Sg n)
    : rderiv χ φ -> rderiv χ ψ -> rderiv χ (rand φ ψ)
  (* 2.3, both directions *)
  | rd_ex_elim {n : nat} (ψ : rform Sg (S n)) (p : rform Sg n)
    : rderiv ψ (rshift p) -> rderiv (rex ψ) p
  | rd_ex_inv {n : nat} (ψ : rform Sg (S n)) (p : rform Sg n)
    : rderiv (rex ψ) p -> rderiv ψ (rshift p)
  (* Frobenius, from Jacobs's side context [Ξ] *)
  | rd_frob {n : nat} (ψ : rform Sg (S n)) (p : rform Sg n)
    : rderiv (rand (rex ψ) p) (rex (rand ψ (rshift p)))
  (* 3.1 to 3.5 *)
  | rd_eq_refl {n : nat} (t : term Sg n) : rderiv rtop (req t t)
  | rd_eq_sym {n : nat} (s t : term Sg n) : rderiv (req s t) (req t s)
  | rd_eq_trans {n : nat} (s t u : term Sg n) : rderiv (rand (req s t) (req t u)) (req s u)
  | rd_eq_func {n : nat} (f : fol_func Sg) (s t : Fin (fol_func_arity f) -> term Sg n)
    : rderiv (reqs s t) (req (tfunc f s) (tfunc f t))
  | rd_eq_pred {n : nat} (P : fol_pred Sg) (s t : Fin (fol_pred_arity P) -> term Sg n)
    : rderiv (rand (reqs s t) (ratom P s)) (ratom P t).

  (** * 2. Derived rules *)

  Definition rd_weaken {n : nat} {φ ψ : rform Sg n} (d : rderiv φ ψ)
    : rderiv (rshift φ) (rshift ψ)
    := rd_subst _ _ _ d.

  Definition rd_and_fst {n : nat} (φ ψ : rform Sg n) : rderiv (rand φ ψ) φ
    := rd_and_l _ _ _ (rd_refl _).

  Definition rd_and_snd {n : nat} (φ ψ : rform Sg n) : rderiv (rand φ ψ) ψ
    := rd_and_r _ _ _ (rd_refl _).

  Definition rd_and_comm {n : nat} (φ ψ : rform Sg n) : rderiv (rand φ ψ) (rand ψ φ)
    := rd_and_intro _ _ _ (rd_and_snd _ _) (rd_and_fst _ _).

  Definition rd_and_mono {n : nat} {φ φ' ψ ψ' : rform Sg n}
    (d : rderiv φ φ') (e : rderiv ψ ψ') : rderiv (rand φ ψ) (rand φ' ψ')
    := rd_and_intro _ _ _ (rd_cut _ _ _ (rd_and_fst _ _) d) (rd_cut _ _ _ (rd_and_snd _ _) e).

  (** The unit of the existential rule: [ψ ⊢_{n+1} ↑∃ψ]. *)
  Definition rd_ex_unit {n : nat} (ψ : rform Sg (S n)) : rderiv ψ (rshift (rex ψ))
    := rd_ex_inv _ _ (rd_refl _).

  Definition rd_ex_mono {n : nat} {ψ χ : rform Sg (S n)} (d : rderiv ψ χ)
    : rderiv (rex ψ) (rex χ)
    := rd_ex_elim _ _ (rd_cut _ _ _ d (rd_ex_unit χ)).

  (** [ψ[t] ⊢_n ∃ψ]: the unit instantiated at [t]. *)
  Definition rd_ex_intro `{Funext} {n : nat} (ψ : rform Sg (S n)) (t : term Sg n)
    : rderiv (rinst ψ t) (rex ψ)
    := transport (rderiv (rinst ψ t)) (rinst_rshift (rex ψ) t)
         (rd_subst _ _ (inst_sub t) (rd_ex_unit ψ)).

End Calculus.

Arguments rd_ax {Sg T n} φ ψ _.
Arguments rd_refl {Sg T n} φ.
Arguments rd_cut {Sg T n} φ ψ χ _ _.
Arguments rd_subst {Sg T m n} φ ψ σ _.
Arguments rd_top {Sg T n} φ.
Arguments rd_eq_refl {Sg T n} t.

(** Every scope with a variable proves that a point exists. *)
Example rd_ex_eq `{Funext} {Sg : FolSig} (T : RegTheory Sg)
  : rderiv T (n := 1) rtop (rex (req (tvar var0) (tvar var0)))
  := rd_cut _ _ _ (rd_eq_refl (tvar var0)) (rd_ex_intro T (req (tvar var0) (tvar var0)) (tvar var0)).
