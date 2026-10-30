# Hints: 19. Categorical logic and proof theory

Hints for the absent original nodes of section 19 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. `theories/Logic/` does not exist at that
commit, so every definition marked "proposed" is a shape for the first
batch to adopt or change, typechecked over Quince's hierarchy.

The five hints share one design choice, made in the first: formulas use
well-scoped de Bruijn syntax, indexed by the number of free variables,
and terms are section 17's `TypeTheory/Binding` terms over a signature
whose operations bind nothing, so renaming and substitution of terms
and their laws are reused, not re-proved. The texts this file follows
(Forster, Kirst and Wehr; Herbelin and Lee; Kirst and Peters) use
unscoped indices, where a fresh variable always exists. Where a proof
in those texts needs freshness, the hint says how the scoped version
replaces it.

## Propositional and first-order logic

**Statements.** Forster, Kirst and Wehr, "Completeness theorems for
first-order logic analysed in constructive type theory (extended
version)", *Journal of Logic and Computation* 31(1) (2021), 112–151,
read in arXiv 2006.04399v2:

- Definition 1, p. 4: terms are variables or function symbols applied
  to vectors of terms; formulas are `⊥`, atoms, `→`, `∧`, `∨`, `∀`,
  `∃`, with de Bruijn indices. Definition 2, p. 5: instantiation
  `φ[σ]`, which under a binder fixes index 0 and shifts.
- Definition 90, p. 37: intuitionistic natural deduction, with the
  quantifier rules of p. 5: `∀I` from `↑Γ ⊢ φ`, `∀E` at any term,
  `∃I` at a term, `∃E` from `Γ ⊢ ∃φ` and `↑Γ, φ ⊢ ↑ψ`. Definition 91,
  p. 38: classical natural deduction adds Peirce's law.
- Lemma 3, p. 5: weakening, and closure under substitution
  (`Γ ⊢ φ` implies `Γ[σ] ⊢ φ[σ]`).
- Definition 66, p. 23: Heyting algebras. Fact 70 and Corollary 71,
  pp. 24–25: soundness of intuitionistic ND for complete Heyting
  algebras. Fact 72, p. 25: formulas under `⊢` form a Heyting algebra
  (the Lindenbaum algebra; there a preorder, not a quotient). Theorem
  74, p. 25: validity in every complete Heyting algebra implies `⊢ φ`.
  Fact 75 and Theorem 79, pp. 25–26: the same for classical ND and
  complete Boolean algebras.

The row asks only for propositional soundness and completeness. Those
need no completion: the Lindenbaum algebra itself is the universal
Heyting algebra. The completion (their Fact 68, the MacNeille
completion) is needed only for the first-order statements of section 4
of the paper, which no row of this section lists.

G3 is from Pfenning, *Lecture notes on sequent calculus* and *on cut
elimination*, 15-317 Constructive Logic, Lectures 9 and 10 (Carnegie
Mellon, 3 and 5 October 2017). In his calculus a left rule keeps its
principal formula in the premises. That is Kleene's G3 form, not the
contraction-free G3ip of Troelstra and Schwichtenberg or Negri and von
Plato. Read from memory, not checked: those books' G3ip drops the
principal formula in every left rule except `→L`. Both books are
closed and no copy was found.

**Route.**

1. Signature, terms, formulas. Terms are `Tm (term_sig Sg) n`, so
   `rename`, `subst`, `lift_sub`, `inst_sub` and their laws come from
   section 17. Formulas are a new inductive indexed by scope; their
   substitution `fsubst` maps term substitution over atoms and lifts it
   by `lift_sub 1` under a quantifier. Weakening `fshift` substitutes
   `tvar ∘ fin_incl`, and `finst φ t` substitutes `inst_sub t`.
2. Substitution laws for formulas (`fsubst_ext`, `fsubst_var`,
   `fsubst_fsubst`, `finst_fshift`). Each case is the term law under
   `ap`; the quantifier case uses `Substitution.lift_sub_comp`. They
   take Funext, as `Substitution` does, because atoms hold functions
   from `Fin k`.
3. Natural deduction `nd m Γ φ` as one Type-valued inductive, with a
   mode `intu | clas`. Peirce's rule asks for `m = clas`. Contexts are
   lists and hypotheses are found by `InList`. Then weakening along
   inclusion, substitution `nd_subst` (by induction, the quantifier
   cases by `fsubst_fsubst`), cut, intuitionistic into classical, and
   double-negation elimination in `clas`.
4. G3 in Pfenning's form (`g3i`), and G3 to ND (`g3i_nd`). The
   converse needs cut admissibility, which is the next node.
5. Algebraic semantics. Evaluate formulas over `prop_sig A` (no
   function symbols, all predicates nullary) in a Heyting algebra. Send
   `∀φ` and `∃φ` to the value of `φ`. Atoms there ignore terms, so
   `heval (fsubst φ σ) = heval φ`, and every ND rule, including the
   quantifier rules, is sound for this reading (`heyting_sound`). This
   reading is suggested here, not taken from a text. It is what lets
   soundness go by induction over derivations that pass through
   quantified formulas.
6. The Lindenbaum algebra is the set quotient of formulas in scope `n`
   by truncated interderivability, with meet, join, top and bottom from
   `∧`, `∨`, `⊤ := ⊥ → ⊥`, `⊥` by `Quotient_rec2`, and implication from
   `→`. It is a Heyting algebra for `intu` and a Boolean algebra for
   `clas` (complement from `¬`). Its order is `lattice_le`, the path
   `[φ ∧ ψ] = [φ]`, which needs effectiveness of the quotient,
   `related_quotient_paths`, to get back to derivability.
7. Completeness. For quantifier-free `φ` the valuation `P ↦ [P]` gives
   `heval φ = [φ]` by induction. Validity at the Lindenbaum algebra
   gives `[⊤] ≤ [φ]`, hence `merely (nd intu nil φ)`. Classical is the
   same with `isheytingalgebra_of_boolean`.

**Lemmas in build order.**

```coq
(* proposed: Logic/Syntax *)
Record FolSig := {
  fol_func : Type ; fol_func_arity : fol_func -> nat ;
  fol_pred : Type ; fol_pred_arity : fol_pred -> nat }.
Definition term_sig (Sg : FolSig) : BindingSig
  := Build_BindingSig (fol_func Sg) fol_func_arity (fun _ _ => 0%nat).
Definition term (Sg : FolSig) (n : nat) : Type := Tm (term_sig Sg) n.
Inductive form (Sg : FolSig) : nat -> Type :=
| fbot {n : nat} : form Sg n
| fatom {n : nat} (P : fol_pred Sg) : (Fin (fol_pred_arity P) -> term Sg n) -> form Sg n
| fimp {n : nat} : form Sg n -> form Sg n -> form Sg n
| fand {n : nat} : form Sg n -> form Sg n -> form Sg n
| forr {n : nat} : form Sg n -> form Sg n -> form Sg n
| fall {n : nat} : form Sg (S n) -> form Sg n
| fex {n : nat} : form Sg (S n) -> form Sg n.
Definition fneg {Sg : FolSig} {n : nat} (φ : form Sg n) : form Sg n := fimp φ fbot.
Fixpoint fsubst {m : nat} (φ : form Sg m) : forall {n : nat}, (Fin m -> term Sg n) -> form Sg n.
  (* atoms: fun i => subst (ts i) σ; quantifiers: fsubst φ (lift_sub 1 σ) *)
Definition fshift {n : nat} (φ : form Sg n) : form Sg (S n) := fsubst φ (fun x => tvar (fin_incl x)).
Definition finst {n : nat} (φ : form Sg (S n)) (t : term Sg n) : form Sg n := fsubst φ (inst_sub t).
(* in a section with `{Funext} *)
Lemma fsubst_ext {m n : nat} (φ : form Sg m) (σ σ' : Fin m -> term Sg n)
  (h : forall x, σ x = σ' x) : fsubst φ σ = fsubst φ σ'.
Theorem fsubst_var {n : nat} (φ : form Sg n) : fsubst φ tvar = φ.
Theorem fsubst_fsubst {l m n : nat} (φ : form Sg l) (σ : Fin l -> term Sg m) (τ : Fin m -> term Sg n)
  : fsubst (fsubst φ σ) τ = fsubst φ (fun x => subst (σ x) τ).
Lemma finst_fshift {n : nat} (φ : form Sg n) (t : term Sg n) : finst (fshift φ) t = φ.
Fixpoint qfree {n : nat} (φ : form Sg n) : Type.   (* Empty at ∀ and ∃ *)
Definition ctx_shift {Sg : FolSig} {n : nat} (Γ : list (form Sg n)) : list (form Sg (S n))
  := list_map fshift Γ.

(* proposed: Logic/NaturalDeduction *)
Inductive ndmode := intu | clas.
Inductive nd {Sg : FolSig} (m : ndmode) : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| nd_ax {n} {Γ : list (form Sg n)} {φ} : InList φ Γ -> nd m Γ φ
| nd_impI {n} {Γ : list (form Sg n)} {φ ψ} : nd m (cons φ Γ) ψ -> nd m Γ (fimp φ ψ)
| nd_impE {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ (fimp φ ψ) -> nd m Γ φ -> nd m Γ ψ
| nd_botE {n} {Γ : list (form Sg n)} {φ} : nd m Γ fbot -> nd m Γ φ
| nd_andI {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ φ -> nd m Γ ψ -> nd m Γ (fand φ ψ)
| nd_andE1 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ (fand φ ψ) -> nd m Γ φ
| nd_andE2 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ (fand φ ψ) -> nd m Γ ψ
| nd_orI1 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ φ -> nd m Γ (forr φ ψ)
| nd_orI2 {n} {Γ : list (form Sg n)} {φ ψ} : nd m Γ ψ -> nd m Γ (forr φ ψ)
| nd_orE {n} {Γ : list (form Sg n)} {φ ψ χ}
  : nd m Γ (forr φ ψ) -> nd m (cons φ Γ) χ -> nd m (cons ψ Γ) χ -> nd m Γ χ
| nd_allI {n} {Γ : list (form Sg n)} {φ} : nd m (ctx_shift Γ) φ -> nd m Γ (fall φ)
| nd_allE {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nd m Γ (fall φ) -> nd m Γ (finst φ t)
| nd_exI {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nd m Γ (finst φ t) -> nd m Γ (fex φ)
| nd_exE {n} {Γ : list (form Sg n)} {φ ψ}
  : nd m Γ (fex φ) -> nd m (cons φ (ctx_shift Γ)) (fshift ψ) -> nd m Γ ψ
| nd_peirce {n} {Γ : list (form Sg n)} (φ ψ : form Sg n)
  : m = clas -> nd m Γ (fimp (fimp (fimp φ ψ) φ) φ).
Definition ctx_incl {n : nat} (Γ Δ : list (form Sg n)) : Type
  := forall φ, InList φ Γ -> InList φ Δ.
(* in a section with `{Funext} {Sg : FolSig} (m : ndmode) *)
Theorem nd_weaken {n : nat} {Γ Δ : list (form Sg n)} {φ : form Sg n}
  : nd m Γ φ -> ctx_incl Γ Δ -> nd m Δ φ.
Theorem nd_subst {n n' : nat} {Γ : list (form Sg n)} {φ : form Sg n} (σ : Fin n -> term Sg n')
  : nd m Γ φ -> nd m (list_map (fun ψ => fsubst ψ σ) Γ) (fsubst φ σ).
Theorem nd_cut {n : nat} {Γ : list (form Sg n)} {φ ψ : form Sg n}
  : nd m Γ φ -> nd m (cons φ Γ) ψ -> nd m Γ ψ.
Theorem nd_intu_clas {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd intu Γ φ -> nd clas Γ φ.
Theorem nd_dne {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
  : nd clas Γ (fneg (fneg φ)) -> nd clas Γ φ.

(* proposed: Logic/SequentG3, Pfenning's rules: left rules keep the principal formula *)
Inductive g3i {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| g3_ax {n} {Γ : list (form Sg n)} P ts : InList (fatom P ts) Γ -> g3i Γ (fatom P ts)
| g3_botL {n} {Γ : list (form Sg n)} {χ} : InList fbot Γ -> g3i Γ χ
| g3_andR {n} {Γ : list (form Sg n)} {φ ψ} : g3i Γ φ -> g3i Γ ψ -> g3i Γ (fand φ ψ)
| g3_andL {n} {Γ : list (form Sg n)} {φ ψ χ}
  : InList (fand φ ψ) Γ -> g3i (cons φ (cons ψ Γ)) χ -> g3i Γ χ
| g3_orR1 {n} {Γ : list (form Sg n)} {φ ψ} : g3i Γ φ -> g3i Γ (forr φ ψ)
| g3_orR2 {n} {Γ : list (form Sg n)} {φ ψ} : g3i Γ ψ -> g3i Γ (forr φ ψ)
| g3_orL {n} {Γ : list (form Sg n)} {φ ψ χ}
  : InList (forr φ ψ) Γ -> g3i (cons φ Γ) χ -> g3i (cons ψ Γ) χ -> g3i Γ χ
| g3_impR {n} {Γ : list (form Sg n)} {φ ψ} : g3i (cons φ Γ) ψ -> g3i Γ (fimp φ ψ)
| g3_impL {n} {Γ : list (form Sg n)} {φ ψ χ}
  : InList (fimp φ ψ) Γ -> g3i Γ φ -> g3i (cons ψ Γ) χ -> g3i Γ χ
| g3_allR {n} {Γ : list (form Sg n)} {φ} : g3i (ctx_shift Γ) φ -> g3i Γ (fall φ)
| g3_allL {n} {Γ : list (form Sg n)} {φ χ} (t : term Sg n)
  : InList (fall φ) Γ -> g3i (cons (finst φ t) Γ) χ -> g3i Γ χ
| g3_exR {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : g3i Γ (finst φ t) -> g3i Γ (fex φ)
| g3_exL {n} {Γ : list (form Sg n)} {φ χ}
  : InList (fex φ) Γ -> g3i (cons φ (ctx_shift Γ)) (fshift χ) -> g3i Γ χ.
Theorem g3i_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : g3i Γ φ -> nd intu Γ φ.
Theorem g3i_id {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : InList φ Γ -> g3i Γ φ.

(* proposed: Logic/HeytingSemantics *)
Definition prop_sig (A : Type) : FolSig
  := Build_FolSig Empty (fun e => match e with end) A (fun _ => 0%nat).
Definition patom {A : Type} {n : nat} (P : A) : form (prop_sig A) n
  := @fatom (prop_sig A) n P (fun i : Fin 0 => Empty_rec i).
(* in a section over {A H : Type} `{IsHeytingAlgebra H} (v : A -> H) *)
Fixpoint heval {n : nat} (φ : form (prop_sig A) n) : H.
  (* ⊥ ↦ ⊥, atom P ↦ v P, → ↦ himp, ∧ ↦ ⊓, ∨ ↦ ⊔, ∀φ and ∃φ ↦ heval φ *)
Fixpoint heval_ctx {n : nat} (Γ : list (form (prop_sig A) n)) : H.   (* ⊤ and ⊓ *)
Lemma heval_fsubst {m n : nat} (φ : form (prop_sig A) m) (σ : Fin m -> term (prop_sig A) n)
  : heval (fsubst φ σ) = heval φ.
Lemma heval_ctx_inlist {n : nat} (Γ : list (form (prop_sig A) n)) (φ : form (prop_sig A) n)
  : InList φ Γ -> heval_ctx Γ ≤ heval φ.
Theorem heyting_sound {n : nat} {Γ : list (form (prop_sig A) n)} {φ : form (prop_sig A) n}
  : nd intu Γ φ -> heval_ctx Γ ≤ heval φ.
(* over {A H : Type} `{IsBooleanAlgebra H} (v : A -> H) *)
Theorem boolean_sound {n : nat} {Γ : list (form (prop_sig A) n)} {φ : form (prop_sig A) n}
  : nd clas Γ φ
    -> @heval_ctx A H _ _ _ _ isheytingalgebra_of_boolean v n Γ
       ≤ @heval A H _ _ _ _ isheytingalgebra_of_boolean v n φ.

(* proposed: Logic/Lindenbaum; in a section over {Sg : FolSig} (m : ndmode) (n : nat) *)
Definition interderivable (φ ψ : form Sg n) : Type
  := merely (nd m (cons φ nil) ψ) * merely (nd m (cons ψ nil) φ).
Definition lindenbaum : Type := Quotient interderivable.
Global Instance meet_lindenbaum : Meet lindenbaum.   (* and Join, Top, Bot *)
Definition lclass (φ : form Sg n) : lindenbaum := class_of interderivable φ.
Lemma lclass_meet (φ ψ : form Sg n) : lclass (fand φ ψ) = lclass φ ⊓ lclass ψ.
Lemma lclass_le `{Univalence} (φ ψ : form Sg n)
  : lclass φ ≤ lclass ψ <-> merely (nd m (cons φ nil) ψ).
Global Instance isheytingalgebra_lindenbaum {Sg : FolSig} (n : nat)
  : IsHeytingAlgebra (lindenbaum (Sg := Sg) intu n).
Global Instance isbooleanalgebra_lindenbaum {Sg : FolSig} (n : nat)
  : IsBooleanAlgebra (lindenbaum (Sg := Sg) clas n).
(* in a section with `{Univalence} {A : Type} *)
Lemma heval_lindenbaum {n : nat} (φ : form (prop_sig A) n) (hq : qfree φ)
  : heval (fun P => lclass intu n (patom P)) φ = lclass intu n φ.
Theorem heyting_complete (φ : form (prop_sig A) 0) (hq : qfree φ)
  (hv : forall (H : Type) `(IsHeytingAlgebra H) (v : A -> H), ⊤ ≤ heval v φ)
  : merely (nd intu nil φ).
Theorem boolean_complete (φ : form (prop_sig A) 0) (hq : qfree φ)
  (hv : forall (H : Type) `(IsBooleanAlgebra H) (v : A -> H),
          ⊤ ≤ @heval A H _ _ _ _ isheytingalgebra_of_boolean v 0 φ)
  : merely (nd clas nil φ).
```

**Already in Quince.**

- `TypeTheory/Binding` (`BindingSig`, `Tm`, `tvar`, `top`, `rename`,
  `rename_id`, `rename_rename`, `var0`) and `TypeTheory/Substitution`
  (`subst`, `lift_sub`, `inst_sub`, `subst_ext`, `subst_var`,
  `subst_subst`, `rename_as_subst`, `subst_rename`, `rename_subst`,
  `subst_inst`) are the term layer; `fin_incl` and `decidablepaths_fin`
  are `Hierarchy/Fin`'s (facade `Hierarchy/FinSets`).
- `Hierarchy/Heyting`: `IsHeytingAlgebra`, `himp`, `himp_adjoint_l`,
  `himp_adjoint_r`, `himp_eval`, and `isheytingalgebra_of_boolean`. That
  last one is a `Definition`, not an instance, so a Boolean statement
  names it, as `boolean_sound` does. `Hierarchy/BooleanAlgebra`:
  `IsBooleanAlgebra`, `compl`, `join_compl`. `Hierarchy/LatticeOrder`:
  `lattice_le`, `meet_le_l`, `meet_le_r`, `meet_le_case`,
  `ispartialorder_lattice`.
- The kernel's `Colimits.Quotient`: `Quotient`, `class_of`,
  `Quotient_rec2`, `Quotient_ind_hprop`, and `related_quotient_paths`,
  which takes `Univalence` and a mere equivalence relation.
- Quince's `Hierarchy/List`: `InList`, `list_map`.
- `TypeTheory/SimpleConversion` and `SimpleLambdaQuot` show the pattern
  of a Type-valued inductive relation and its set quotient.

**Obstacles.**

- Scope: the node lists "natural deduction and G3 ... equivalent".
  Only G3 to ND is cheap. ND to G3 needs cut admissibility in G3, so it
  belongs in the next node's batch (`nd_g3i` there). It is placed there
  in the split below; the row's node cell is unchanged.
- Universes: `heyting_complete` quantifies over Heyting algebras in a
  universe that must hold the Lindenbaum algebra of the formulas.
  Instantiating the hypothesis at `lindenbaum intu 0` typechecks at
  `05b6a89` (checked in the scratch file).
- `lclass_le` and both completeness theorems take `Univalence`, through
  `related_quotient_paths`. To avoid it, a batch can state
  completeness as an equality of classes, `lclass φ = ⊤`, and keep the
  effective form as a corollary.
- Numerals: arities are `0%nat`, `1%nat`, `2%nat`, outside
  `hierarchy_scope` (`proofs.md`, Numerals). Under `hierarchy_scope`
  write `(_ * _)%type` for a product of types where the expected type
  is not yet known: `kforce`'s `∧` clause failed with "Could not find
  an instance for Mult Type".
- Match patterns on `form` and `g3i` must give every implicit argument
  (`@fall _ _ φ`, `g3_andL _ _ _ _ _ _ d`); `fsubst` and other recursion
  over terms put the term first and the assignment after the colon, or
  the index of `ts i` fails to unify.
- Decidability: with decidable equality on `fol_func` and `fol_pred`,
  terms and formulas have decidable equality under Funext (arguments
  are functions on `Fin k`). Nothing in this node needs it; the
  first-order Henkin construction (next-but-one node) does.
- Classical mode: `nd clas` takes no `ExcludedMiddle`; Peirce's law is
  a rule. `ExcludedMiddle` enters only in semantic completeness for
  arbitrary theories (Kripke node).

**Split.** (a) syntax, substitution laws, ND and its structural
lemmas, G3 and `g3i_nd`; (b) Heyting and Boolean semantics, Lindenbaum
algebras, propositional soundness and completeness. ND to G3 moves to
the cut-elimination node.

**(a) landed** on 2026-10-30 as `Logic/Syntax`, `NaturalDeduction`
and `SequentG3`, with the new layer `Logic/` (README, layer row,
`LAYER_IMPORTS`). Added to the statements above: `fsubst_fsubst_ext`,
`fsubst_fshift`, `fsubst_finst`, `finst_lift_fshift` (which `g3i_id`'s
quantifier cases need), `ctx_shift_fsubst`, `ctx_subst`, `FormShape`
and `form_shape` (a readback for Examples), the signature `rel_sig`
of one binary predicate, and `inlist_here`/`inlist_there`. A bare
`inl idpath` or `inr h` as a hypothesis of `nd_ax`, `g3_impL` and the
like fails to elaborate ("expected to have type InList ?φ ?Γ"), since
the argument is checked before the conclusion is unified; use
`inlist_here`/`inlist_there`, or `apply` and then `exact`. `qfree`
was left for (b), which uses it. All three files compile in seconds.

**Checked against.** Forster, Kirst and Wehr, arXiv 2006.04399v2,
pp. 4–6, 23–26, 37–38 (text; pp. 10, 19, 25 rendered); Pfenning,
15-317 Lectures 9 and 10 (2017), text; Troelstra and Schwichtenberg and
Negri and von Plato not read (closed); the statements typechecked at
`05b6a89`.

## Cut elimination

**Statements.** Pfenning, 15-317 (2017): Lecture 9, p. L9.7, Theorem 4
(weakening) and Theorem 5 (contraction), each "with a structurally
identical deduction"; p. L9.6, Theorem 1 (consistency: not `⇒ ⊥`) and
Theorem 2 (disjunction property). Lecture 10, p. L10.2, Theorem 1 (cut:
`Γ ⇒ A` and `Γ, A ⇒ C` give `Γ ⇒ C`), proved by nested induction on the
cut formula, then on the two derivations, one getting smaller while the
other stays fixed. Lecture 10, p. L10.7: natural deduction into the
sequent calculus, by cut in the elimination cases. Lecture 10, p. L10.8,
Theorem 3 (cut elimination for the calculus with a cut rule). The notes
are propositional; the quantifier cases are this hint's extension.

Herbelin and Lee, "Forcing-based cut-elimination for Gentzen-style
intuitionistic sequent calculus", WoLLIC 2009, LNCS 5514, read in the
authors' copy (HAL inria-00381554): Theorem 15, p. 8, cut admissibility
for LJT on sentences, obtained by composing soundness (Theorem 7, p. 6)
with strong completeness (Theorem 9, p. 6) for Kripke models. Remark
14, p. 8, extends this to `⊥` with exploding nodes. This is the
semantic route, and the Kripke node rebuilds it.

**Route.**

1. Height. Define `g3i_height`. Weakening along `ctx_incl`
   preserves height, because the rules find formulas by membership.
   Contraction is weakening along `φ :: φ :: Γ ⊆ φ :: Γ`.
2. Height-preserving substitution `g3i_subst`: the `∀R` and `∃L` cases
   push `σ` under `ctx_shift` with `fsubst_fsubst` and `lift_sub`.
3. `g3i_bot_r`: a derivation of `⊥` on the right gives one of any `χ`
   (no right rule for `⊥`; replace the leaves).
4. Cut, by induction on `fsize φ`, then on the sum of heights. The
   principal cases: `∧`, `∨`, `→` as Pfenning's p. L10.3–L10.4; `∀R`
   against `∀L t` substitutes `inst_sub t` into the `∀R` premise
   (`g3i_subst`, then `finst_fshift` to get `Γ` back); `∃R t` against
   `∃L` the same on the other side. `fsize_fsubst` keeps the cut formula
   `finst φ t` smaller than `fall φ`.
5. ND to G3 (`nd_g3i`): the introduction rules are right rules; each
   elimination is a cut against a one-step G3 proof (Pfenning p. L10.7,
   `→E` shown there).
6. Consequences: consistency, disjunction and existence properties read
   off the last rule of a cut-free derivation with empty context.
   Derivations are data, so these give a sum or a Σ-type, with no
   truncation.
7. Subformula property: a predicate closed under immediate subformulas,
   their instances and shifts holds of every sequent of a derivation
   whose end sequent satisfies it (`g3i_subformula`).
8. Normal natural deductions (verifications `nf_up` and uses `ne_down`,
   Pfenning's Lecture 9 terms): `g3i_nf_up` by induction on the G3
   derivation, so `nd_normalise` follows from `nd_g3i`. This is weak
   normalisation by existence of a normal form. Strong normalisation
   of detour reduction, if wanted, is separate work and is where
   section 17's abstract rewriting enters.
9. Classical G3 with multiple succedents (`g3c`), cut there, and
   `nd clas` equivalent to it.

**Lemmas in build order.**

```coq
(* in a section with `{Funext} {Sg : FolSig} *)
Fixpoint g3i_height {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ) : nat.
Fixpoint fsize {n : nat} (φ : form Sg n) : nat.
Lemma fsize_fsubst {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n)
  : fsize (fsubst φ σ) = fsize φ.
Theorem g3i_weaken {n : nat} {Γ Δ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
  (h : ctx_incl Γ Δ) : {d' : g3i Δ χ & g3i_height d' = g3i_height d}.
Corollary g3i_contract {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
  (d : g3i (cons φ (cons φ Γ)) χ) : {d' : g3i (cons φ Γ) χ & g3i_height d' = g3i_height d}.
Theorem g3i_subst {n n' : nat} {Γ : list (form Sg n)} {χ : form Sg n} (σ : Fin n -> term Sg n')
  (d : g3i Γ χ)
  : {d' : g3i (list_map (fun ψ => fsubst ψ σ) Γ) (fsubst χ σ) & g3i_height d' = g3i_height d}.
Lemma g3i_bot_r {n : nat} {Γ : list (form Sg n)} (χ : form Sg n) : g3i Γ fbot -> g3i Γ χ.
Theorem g3i_cut {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
  : g3i Γ φ -> g3i (cons φ Γ) χ -> g3i Γ χ.
Theorem nd_g3i {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd intu Γ φ -> g3i Γ φ.
Theorem g3i_consistent : @g3i Sg 0 nil fbot -> Empty.
Theorem g3i_disjunction {φ ψ : form Sg 0} : g3i nil (forr φ ψ) -> g3i nil φ + g3i nil ψ.
Theorem g3i_existence {φ : form Sg 1} : g3i nil (fex φ) -> {t : term Sg 0 & g3i nil (finst φ t)}.
Corollary nd_disjunction {φ ψ : form Sg 0} : nd intu nil (forr φ ψ) -> nd intu nil φ + nd intu nil ψ.
Definition sf_closed (P : forall n, form Sg n -> Type) : Type
  := (forall n (φ ψ : form Sg n), P n (fimp φ ψ) -> P n φ * P n ψ)
     * (forall n (φ ψ : form Sg n), P n (fand φ ψ) -> P n φ * P n ψ)
     * (forall n (φ ψ : form Sg n), P n (forr φ ψ) -> P n φ * P n ψ)
     * (forall n (φ : form Sg (S n)) (t : term Sg n), P n (fall φ) -> P n (finst φ t))
     * (forall n (φ : form Sg (S n)) (t : term Sg n), P n (fex φ) -> P n (finst φ t))
     * (forall n (φ : form Sg (S n)), P n (fall φ) -> P (S n) φ)
     * (forall n (φ : form Sg (S n)), P n (fex φ) -> P (S n) φ)
     * (forall n (φ : form Sg n), P n φ -> P (S n) (fshift φ)).
Fixpoint g3i_all (P : forall n, form Sg n -> Type) {n : nat} {Γ : list (form Sg n)}
  {χ : form Sg n} (d : g3i Γ χ) : Type.   (* P on the sequent, and on every premise's *)
Theorem g3i_subformula (P : forall n, form Sg n -> Type) (hP : sf_closed P)
  {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
  : (forall φ, InList φ Γ -> P n φ) -> P n χ -> g3i_all P d.
Inductive nf_up : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| nfu_down {n} {Γ : list (form Sg n)} P ts : ne_down Γ (fatom P ts) -> nf_up Γ (fatom P ts)
| nfu_impI {n} {Γ : list (form Sg n)} {φ ψ} : nf_up (cons φ Γ) ψ -> nf_up Γ (fimp φ ψ)
| nfu_andI {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ φ -> nf_up Γ ψ -> nf_up Γ (fand φ ψ)
| nfu_orI1 {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ φ -> nf_up Γ (forr φ ψ)
| nfu_orI2 {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ ψ -> nf_up Γ (forr φ ψ)
| nfu_orE {n} {Γ : list (form Sg n)} {φ ψ χ}
  : ne_down Γ (forr φ ψ) -> nf_up (cons φ Γ) χ -> nf_up (cons ψ Γ) χ -> nf_up Γ χ
| nfu_botE {n} {Γ : list (form Sg n)} {χ} : ne_down Γ fbot -> nf_up Γ χ
| nfu_allI {n} {Γ : list (form Sg n)} {φ} : nf_up (ctx_shift Γ) φ -> nf_up Γ (fall φ)
| nfu_exI {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nf_up Γ (finst φ t) -> nf_up Γ (fex φ)
| nfu_exE {n} {Γ : list (form Sg n)} {φ χ}
  : ne_down Γ (fex φ) -> nf_up (cons φ (ctx_shift Γ)) (fshift χ) -> nf_up Γ χ
with ne_down : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| ned_ax {n} {Γ : list (form Sg n)} {φ} : InList φ Γ -> ne_down Γ φ
| ned_impE {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fimp φ ψ) -> nf_up Γ φ -> ne_down Γ ψ
| ned_andE1 {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fand φ ψ) -> ne_down Γ φ
| ned_andE2 {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fand φ ψ) -> ne_down Γ ψ
| ned_allE {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : ne_down Γ (fall φ) -> ne_down Γ (finst φ t).
Theorem nf_up_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nf_up Γ φ -> nd intu Γ φ.
Theorem g3i_nf_up {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : g3i Γ φ -> nf_up Γ φ.
Corollary nd_normalise {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd intu Γ φ -> nf_up Γ φ.

(* proposed: classical G3; the →, ∀ rules shown, ∧, ∨, ∃ analogous *)
Inductive g3c {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> list (form Sg n) -> Type :=
| g3c_ax {n} {Γ Δ : list (form Sg n)} P ts : InList (fatom P ts) Γ -> InList (fatom P ts) Δ -> g3c Γ Δ
| g3c_botL {n} {Γ Δ : list (form Sg n)} : InList fbot Γ -> g3c Γ Δ
| g3c_impR {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fimp φ ψ) Δ -> g3c (cons φ Γ) (cons ψ Δ) -> g3c Γ Δ
| g3c_impL {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fimp φ ψ) Γ -> g3c Γ (cons φ Δ) -> g3c (cons ψ Γ) Δ -> g3c Γ Δ
| g3c_allR {n} {Γ Δ : list (form Sg n)} {φ}
  : InList (fall φ) Δ -> g3c (ctx_shift Γ) (cons φ (ctx_shift Δ)) -> g3c Γ Δ
| g3c_allL {n} {Γ Δ : list (form Sg n)} {φ} (t : term Sg n)
  : InList (fall φ) Γ -> g3c (cons (finst φ t) Γ) Δ -> g3c Γ Δ.
Theorem g3c_cut {n : nat} {Γ Δ : list (form Sg n)} {φ : form Sg n}
  : g3c Γ (cons φ Δ) -> g3c (cons φ Γ) Δ -> g3c Γ Δ.
Theorem nd_g3c {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd clas Γ φ -> g3c Γ (cons φ nil).
Theorem g3c_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : g3c Γ (cons φ nil) -> nd clas Γ φ.
```

**Already in Quince.**

- Everything of the first node (it is a prerequisite), in particular
  `fsubst_fsubst` and `finst_fshift`.
- The kernel's `nat_max` (`Spaces.Nat.Core`) for heights; Stdlib's
  `Nat.max` is not available.
- `OrderTheory/WellFounded` (`Accessible`, `IsWellFounded`, `wf_ind`,
  `iswellfounded_pullback`) for the lexicographic induction of step 4,
  as the pullback of `lt` on pairs of naturals.
- `TypeTheory/Rewriting`, `NormalForm`, `Newman` only if strong
  normalisation is attempted.

**Obstacles.**

- The cut proof cannot be a structural induction in Rocq, because the
  induction hypothesis is applied to a weakened derivation. Pfenning's
  "structurally identical" becomes the height equality in
  `g3i_weaken` and `g3i_subst`, and the induction is on
  `(fsize φ, height d + height e)`.
- In the quantifier principal case the cut formula `finst φ t` has the
  size of `φ`, which is smaller than `fall φ` only through
  `fsize_fsubst`. The proof goes through `fsubst`, and `fsubst` is not
  definitionally size-preserving.
- Contexts are lists with `InList`, which is Type-valued. A
  derivation can depend on which occurrence it uses. Weakening only
  needs `ctx_incl`, a map of occurrences, so this does no harm.
- The existence property is stated in scope 0. It may be vacuous for a
  signature with no constants (no `term Sg 0`). That is correct, since
  then `g3i nil (fex φ)` has no derivation, but the batch should test
  it on a signature with a constant.
- No classical axiom is used anywhere in this node.

**Split.** (a) height, weakening, contraction, substitution, cut for
`g3i`, and `nd_g3i` (moved from the first node); (b) consistency,
disjunction, existence, subformula property; (c) normal natural
deductions; (d) classical `g3c`. (a) is the large batch.

**Checked against.** Pfenning, 15-317 Lectures 9 and 10 (2017), text;
Herbelin and Lee (WoLLIC 2009), pp. 6–8, text, p. 8 rendered;
Troelstra and Schwichtenberg and Negri and von Plato not read (closed);
the statements typechecked at `05b6a89`.

## Kripke semantics and translations

**Statements.** Forster, Kirst and Wehr, arXiv 2006.04399v2, section
3.4, pp. 17–20, for the `→, ∀, ⊥` fragment:

- Definition 43, p. 17: a Kripke model is a preorder of worlds over a
  domain `D`, with monotone predicates and a monotone interpretation of
  `⊥`; `w ⊩ φ → ψ` quantifies over `v ≥ w`. The model is standard if
  `⊥` is never forced, and exploding if it forces `⊥ → φ` for every
  `φ`.
- Fact 44, p. 17: soundness of intuitionistic ND for exploding models.
- Definition 46 and Lemma 47, p. 18: the universal model on contexts
  ordered by inclusion, atoms and `⊥` read as cut-free provability.
  Lemma 47 has two directions, (1) forcing gives a cut-free derivation
  and (2) a formula usable in every extension is forced. Fact 49, p. 19:
  completeness for exploding models. Lemma 50, p. 19: cut admissibility
  from soundness and completeness.
- Definition 51, Lemma 52, Corollary 53, pp. 19–20: the standard
  universal model on consistent contexts, atoms doubly negated. Fact
  54, p. 20: completeness for standard models given that provability
  is stable (`¬¬` elimination). Theorem 56, p. 20: completeness for
  finite contexts is equivalent to a form of Markov's principle; for
  arbitrary theories it implies `EM`.

Herbelin and Lee (WoLLIC 2009), p. 8, Remark 13: their constant-domain
completeness also covers `∧`. Remark 14 covers `⊥` with exploding nodes,
and notes that standard models force a case split on consistency,
hence Markov's principle (citing Kreisel).

Ferreira and Oliva, "On various negative translations", Classical Logic
and Computation 2010, EPTCS 47 (2011), pp. 21–33, p. 22: the
Gödel–Gentzen translation double-negates atoms, `∨` and `∃` and
commutes with `∧`, `→`, `∀`; `CL ⊢ A` iff `IL ⊢ A^GG`. On the same page,
from Kuroda: for `A` with no universal quantifier, `CL ⊢ A` iff
`IL ⊢ ¬¬A`. This is Glivenko's theorem, extended to `∀`-free
first-order formulas. Lemma 1, p. 23, lists the intuitionistic
equivalences the route uses (items 3 and 4: `¬¬(¬¬A → ¬¬B) ↔ ¬¬(A → B)`
and `¬¬∃x¬¬A ↔ ¬¬∃xA`). The paper omits all proofs.

Troelstra and van Dalen (closed, not read) are not needed for any
statement here.

**Route.**

1. Kripke models with expanding domains. A world has its own domain,
   and an order step `w ≤ v` maps `D_w` to `D_v` functorially. This is
   forced by the scoped syntax: in the universal model the `∀R` case
   moves from `Γ` in scope `n` to `ctx_shift Γ` in scope `S n`, which
   needs a new domain element, the new variable. In unscoped syntax,
   Forster, Kirst and Wehr and Herbelin and Lee use a fresh variable
   and a constant domain instead (Lemma 4, p. 5). The route is this
   hint's adaptation.
2. Forcing `kforce`: `∨` by `hor`, `∃` by `hexists`, `∀` over later
   worlds and their domains. With HProp atoms and `⊥` it is an HProp
   (`ishprop_kforce`, Funext). Monotonicity and the substitution lemma
   by induction on `φ`.
3. Soundness for exploding models, for the whole language
   (`kripke_sound`).
4. The universal model `umodel` on scoped contexts `(n; Γ)`:
   `(n; Γ) ≤ (n'; Γ')` is `leq n n'` with a mere inclusion of the
   lifted `Γ` in `Γ'`. That is an HProp, as `IsPreOrder` asks, and the
   `leq` part carries the domain map `fin_lift`. Atoms and `⊥` are
   `merely (g3i Γ _)`.
5. Reify and reflect (`umodel_reify`, `umodel_reflect`) by joint
   induction on `φ` in the `→, ∧, ∀, ⊥` fragment. Forster, Kirst and
   Wehr's Lemma 47 (2) uses LJT's focused sequent `Γ; φ ⇒ ψ`. With
   Pfenning's G3 the same hypothesis reads "for every extension `Γ'`
   and goal `χ`, `g3i (φ :: Γ') χ` gives `g3i Γ' χ`". The `→` case is
   then `g3_impL` with the principal formula kept; the `∀` case of (1)
   goes to world `(S n; ctx_shift Γ)` with the new variable and ends
   with `g3_allR`. The G3 form of (2) is suggested here, not taken from
   the text.
6. Completeness for exploding models (`kripke_complete_exploding`):
   the identity assignment forces `Γ`, so it forces `φ`, and reify.
   Constructive.
7. Standard models: restrict to consistent worlds and double-negate
   atoms, as Definition 51. Completeness assumes stability of `g3i`
   (`kripke_complete_standard`), as Fact 54.
8. Negative translations: `gg_fsubst`; `gg φ` is stable
   (`gg_stable`, by induction, the `→`, `∧`, `∀` cases from stability of
   the parts); `gg_sound` by induction on classical derivations, with
   Peirce's law sound because its translation is stable; `gg_equiv_clas`;
   then Glivenko through `gg φ ↔ ¬¬φ` for `∀`-free `φ`.

**Lemmas in build order.**

```coq
(* proposed: Logic/Kripke; operations over an explicit carrier W, laws in a class *)
Record KripkeInterp (Sg : FolSig) (W : Type) `{Le W} := {
  kdom : W -> Type ;
  kdom_map : forall {w v : W}, w ≤ v -> kdom w -> kdom v ;
  kfunc : forall (w : W) (f : fol_func Sg), (Fin (fol_func_arity f) -> kdom w) -> kdom w ;
  kpred : forall (w : W) (P : fol_pred Sg), (Fin (fol_pred_arity P) -> kdom w) -> HProp ;
  kbot : W -> HProp }.
Class IsKripkeModel (Sg : FolSig) (W : Type) `{Le W} (K : KripkeInterp Sg W) := {
  kripke_preorder :: IsPreOrder W ;
  kdom_map_id : forall (w : W) (h : w ≤ w) (a : kdom K w), kdom_map K h a = a ;
  kdom_map_comp : forall (u v w : W) (h : u ≤ v) (h' : v ≤ w) (a : kdom K u),
      kdom_map K h' (kdom_map K h a) = kdom_map K (transitivity h h') a ;
  kfunc_natural : forall (w v : W) (h : w ≤ v) f xs,
      kdom_map K h (kfunc K w f xs) = kfunc K v f (fun i => kdom_map K h (xs i)) ;
  kpred_mono : forall (w v : W) (h : w ≤ v) P xs,
      kpred K w P xs -> kpred K v P (fun i => kdom_map K h (xs i)) ;
  kbot_mono : forall (w v : W) (h : w ≤ v), kbot K w -> kbot K v }.
(* in a section over K with `{!IsKripkeModel Sg W K} *)
Definition keval {w : W} {m : nat} (ρ : Fin m -> kdom K w) (t : term Sg m) : kdom K w.
Fixpoint kforce {m : nat} (φ : form Sg m) : forall (w : W), (Fin m -> kdom K w) -> Type.
  (* ⊥ ↦ kbot; → and ∀ over v ≥ w along kdom_map; ∨ ↦ hor; ∃ ↦ hexists *)
Fixpoint kforce_ctx {m : nat} (Γ : list (form Sg m)) (w : W) (ρ : Fin m -> kdom K w) : Type.
Global Instance ishprop_kforce `{Funext} {m : nat} (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w)
  : IsHProp (kforce φ w ρ).
Lemma kforce_mono {m : nat} (φ : form Sg m) (w v : W) (h : w ≤ v) (ρ : Fin m -> kdom K w)
  : kforce φ w ρ -> kforce φ v (fun x => kdom_map K h (ρ x)).
Lemma kforce_fsubst {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n) (w : W)
  (ρ : Fin n -> kdom K w)
  : kforce (fsubst φ σ) w ρ <-> kforce φ w (fun x => keval ρ (σ x)).
Definition IsExploding : Type
  := forall (m : nat) (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w), kbot K w -> kforce φ w ρ.
Definition IsStandard : Type := forall w : W, kbot K w -> Empty.
Lemma standard_exploding : IsStandard -> IsExploding.
Theorem kripke_sound (hK : IsExploding) {m : nat} {Γ : list (form Sg m)} {φ : form Sg m}
  : nd intu Γ φ -> forall w ρ, kforce_ctx Γ w ρ -> kforce φ w ρ.

(* the universal model; in a section with `{Funext} {Sg : FolSig} *)
Fixpoint fin_lift {n n' : nat} (p : leq n n') : Fin n -> Fin n'.
Definition ctx_lift {n n' : nat} (p : leq n n') (Γ : list (form Sg n)) : list (form Sg n')
  := list_map (fun φ => fsubst φ (fun x => tvar (fin_lift p x))) Γ.
Definition term_lift {n n' : nat} (p : leq n n') (t : term Sg n) : term Sg n' := rename t (fin_lift p).
Definition uworld : Type := {n : nat & list (form Sg n)}.
Global Instance le_uworld : Le uworld
  := fun w v => {p : leq w.1 v.1 & merely (ctx_incl (ctx_lift p w.2) v.2)}.
Global Instance ispreorder_uworld : IsPreOrder uworld.
Definition umodel : KripkeInterp Sg uworld.          (* atoms, ⊥: merely (g3i Γ _) *)
Global Instance iskripkemodel_umodel : IsKripkeModel Sg uworld umodel.
Fixpoint neg_fragment {n : nat} (φ : form Sg n) : Type.   (* Empty at ∨ and ∃ *)
Definition uassign (w : uworld) : Fin w.1 -> kdom umodel w.
Lemma umodel_reify {m : nat} (φ : form Sg m) (hφ : neg_fragment φ) (w : uworld)
  (σ : Fin m -> term Sg w.1)
  : kforce umodel φ w (fun x => keval umodel (uassign w) (σ x)) -> merely (g3i w.2 (fsubst φ σ)).
Lemma umodel_reflect {m : nat} (φ : form Sg m) (hφ : neg_fragment φ) (w : uworld)
  (σ : Fin m -> term Sg w.1)
  : (forall (v : uworld) (h : w ≤ v) (χ : form Sg v.1),
       g3i (cons (fsubst φ (fun x => term_lift h.1 (σ x))) v.2) χ -> merely (g3i v.2 χ))
    -> kforce umodel φ w (fun x => keval umodel (uassign w) (σ x)).
Theorem kripke_complete_exploding {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  (hv : forall (W : Type) `(Le W) (K : KripkeInterp Sg W) `(!IsKripkeModel Sg W K),
          IsExploding K -> forall w ρ, kforce_ctx K Γ w ρ -> kforce K φ w ρ)
  : merely (g3i Γ φ).
Theorem kripke_complete_standard
  (stable : forall n (Γ : list (form Sg n)) φ, ~ ~ merely (g3i Γ φ) -> merely (g3i Γ φ))
  {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  (hv : forall (W : Type) `(Le W) (K : KripkeInterp Sg W) `(!IsKripkeModel Sg W K),
          IsStandard K -> forall w ρ, kforce_ctx K Γ w ρ -> kforce K φ w ρ)
  : merely (g3i Γ φ).
Corollary g3i_cut_semantic {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (hχ : neg_fragment χ)
  : g3i Γ φ -> g3i (cons φ Γ) χ -> merely (g3i Γ χ).

(* proposed: Logic/NegativeTranslation; in a section with `{Funext} {Sg : FolSig} *)
Fixpoint gg {n : nat} (φ : form Sg n) : form Sg n.
  (* atoms, ∨, ∃ double-negated; ⊥, →, ∧, ∀ kept *)
Fixpoint forall_free {n : nat} (φ : form Sg n) : Type.
Lemma gg_fsubst {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n) : gg (fsubst φ σ) = fsubst (gg φ) σ.
Lemma gg_stable {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  : nd intu Γ (fimp (fneg (fneg (gg φ))) (gg φ)).
Lemma gg_equiv_clas {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  : nd clas Γ (fimp φ (gg φ)) * nd clas Γ (fimp (gg φ) φ).
Theorem gg_sound {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
  : nd clas Γ φ -> nd intu (list_map gg Γ) (gg φ).
Corollary gg_correct {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
  : nd clas Γ φ <-> nd intu (list_map gg Γ) (gg φ).
Lemma gg_forall_free_dneg {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) (h : forall_free φ)
  : nd intu Γ (fimp (gg φ) (fneg (fneg φ))) * nd intu Γ (fimp (fneg (fneg φ)) (gg φ)).
Theorem glivenko {n : nat} (φ : form Sg n) (h : forall_free φ)
  : nd clas nil φ <-> nd intu nil (fneg (fneg φ)).

(* proposed sub-node (d), see Obstacles: Tarski semantics *)
Record TarskiStructure (D : Type) := {
  sfunc : forall f : fol_func Sg, (Fin (fol_func_arity f) -> D) -> D ;
  spred : forall P : fol_pred Sg, (Fin (fol_pred_arity P) -> D) -> HProp }.
Definition tsat {m : nat} (ρ : Fin m -> D) (φ : form Sg m) : Type.   (* ⊥ ↦ bot : HProp *)
Definition IsClassicalStructure : Type
  := forall (m : nat) (ρ : Fin m -> D) (φ ψ : form Sg m), tsat ρ (fimp (fimp (fimp φ ψ) φ) φ).
Definition tvalid {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) (exploding : Bool) : Type
  := forall (D : Type) (M : TarskiStructure (Sg := Sg) D) (bot : HProp),
       (if exploding then Unit else (bot -> Empty))
       -> IsClassicalStructure M bot
       -> (forall m (ρ : Fin m -> D) (ψ : form Sg m), bot -> tsat M bot ρ ψ)
       -> forall ρ : Fin n -> D, (forall ψ, InList ψ Γ -> tsat M bot ρ ψ) -> tsat M bot ρ φ.
Theorem tarski_sound {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (b : Bool)
  : nd clas Γ φ -> tvalid Γ φ b.
Theorem tarski_complete_exploding `{Funext}
  (enum : nat -> {n : nat & form Sg n}) (enum_surj : forall n φ, hexists (fun k => enum k = (n; φ)))
  {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  : tvalid Γ φ true -> merely (nd clas Γ φ).
Theorem tarski_complete_standard_iff `{Funext}
  : (forall n (Γ : list (form Sg n)) φ, neg_fragment φ -> tvalid Γ φ false -> merely (nd clas Γ φ))
    <-> (forall n (Γ : list (form Sg n)) φ, neg_fragment φ ->
           ~ ~ merely (nd clas Γ φ) -> merely (nd clas Γ φ)).
```

**Already in Quince.**

- `Hierarchy/Orders`: `IsPreOrder` (with `preorder_mere`, so the order
  of a frame must be an HProp), `Hierarchy/OrderStructures`:
  `Preorder`.
- The kernel's `Truncations.Core` (`hor`, `hexists`, `merely`) and
  `Spaces.Nat.Core` (`leq`, `leq_refl`, `leq_succ_r`, `ishprop_leq`).
- `Categories/Presheaf` and `preorder_precategory`. An expanding-domain
  Kripke structure is a presheaf on the opposite of a preorder. A batch
  may state that agreement as a lemma, but the forcing clauses are
  easier to write against the record above.
- The cut-elimination node's `g3i_weaken` (for monotonicity of the
  universal model's atoms) and `g3i_bot_r` (for its explosion).

**Obstacles.**

- Constructivity, after Forster, Kirst and Wehr. Completeness for
  exploding models is constructive. For standard models it is
  equivalent to stability of provability, a Markov-type principle
  (Fact 54, Theorem 56). For arbitrary theories it implies `EM`
  (Theorem 56.3). In Quince the standard form takes the stability
  hypothesis as an argument, as `kripke_complete_standard` does, and
  `ExcludedMiddle` (a section hypothesis) gives that hypothesis.
- Fragment. Completeness through the universal model holds for `→, ∧,
  ∀, ⊥` (`neg_fragment`). With `∨` or `∃` the universal model is not
  complete, since `Γ ⇒ φ ∨ ψ` does not give `Γ ⇒ φ` or `Γ ⇒ ψ` for
  non-empty `Γ`. Full intuitionistic first-order logic needs another
  semantics; Herbelin and Ilik (arXiv 2401.13304v1, p. 10) list
  variants of Kripke semantics, Beth models and topological models.
  Soundness holds for the whole language. Constant domains would
  validate `∀x(A ∨ B(x)) → A ∨ ∀x B(x)`, which is not intuitionistic,
  so expanding domains are also the right choice if `∨` is added
  later. That example is from memory.
- Scope: the node names no first-order classical completeness (Gödel's
  completeness theorem for Tarski semantics), yet it cites Forster,
  Kirst and Wehr, whose section 3.1 is that theorem. Sub-node (d)
  below gives its statements: soundness (Fact 10, p. 7), model existence
  for exploding models in the `→, ∀, ⊥` fragment, hence constructive
  completeness for them (Lemma
  18, p. 10), and, for standard models, equivalence with stability
  (Facts 13–14, p. 9) and with `EM` for arbitrary theories (Theorem
  15.3, p. 10). Herbelin and Ilik, section 1.7, pp. 10–11, give the same
  analysis. Its Henkin step (Lemma 11, pp. 7–9) enumerates formulas and
  takes variable `n` fresh for the `n`-th formula. With scoped syntax,
  extend the signature by `ℕ` constants instead (`fol_func Sg + nat`),
  and require `fol_func` and `fol_pred` to be enumerable with decidable
  equality, as the paper assumes (p. 6).
- Universes: the validity hypotheses quantify over `W : Type`. The
  universal model's worlds live in the universe of the formulas, so the
  hypothesis universe must contain it (compare the first node's
  Lindenbaum check).
- The universal model's forcing is truncated, so completeness gives
  `merely (g3i Γ φ)`, and the semantic cut `g3i_cut_semantic` is
  truncated too. The syntactic cut of the previous node gives data and
  should stay the main one.

**Split.** (a) Kripke models, forcing, monotonicity, substitution,
soundness; (b) the universal model, reify and reflect, completeness for
exploding and, under stability, standard models; (c) the Gödel–Gentzen
translation and Glivenko; (d) proposed: Tarski semantics and classical
completeness as analysed by Forster, Kirst and Wehr. (c) needs only the
first node and can go first.

**Checked against.** Forster, Kirst and Wehr, arXiv 2006.04399v2,
pp. 5–10, 17–20 (text; pp. 10 and 19 rendered); Herbelin and Lee
(WoLLIC 2009), pp. 1–8, text, p. 8 rendered; Herbelin and Ilik, arXiv
2401.13304v1, pp. 1, 10–11, text; Ferreira and Oliva, EPTCS 47,
pp. 21–23, text, p. 22 rendered; Troelstra and van Dalen not read
(closed); the statements typechecked at `05b6a89`.

## Proofs as morphisms

**Statements.** Abramsky and Tzevelekos, "Introduction to categories
and categorical logic", arXiv 1102.1313v1 (2011), section 1.6, read in
the arXiv PDF:

- Table 1.7, p. 66: natural deduction for `∧, ⊃` read in a cartesian
  closed category; a proof of `A₁, …, Aₖ ⊢ A` is a morphism
  `A₁ × ⋯ × Aₖ → A`.
- Definition 96, p. 67: the interpretation of the simply typed
  λ-calculus with `×` and `→` in a CCC, contexts as iterated products.
- Proposition 97, p. 68: naturality of currying. Definition 98 and
  Proposition 99, pp. 68–69: the substitution lemma,
  `⟦t[t₁/x₁, …]⟧ = ⟦t⟧ ∘ ⟨⟦t₁⟧, …⟩`.
- p. 70: β and η (for `→` and `×`) are preserved, so the interpretation
  is sound.
- Section 1.6.6, Definitions 101–102 and Propositions 103–105,
  pp. 70–72: the term model `C_λ`, with morphisms terms in one variable
  up to `=_λ`, composition by substitution, products and exponentials;
  p. 72–73: in it a term's interpretation is its class, so the term
  model is complete. Their calculus has no unit type and adds `1` as an
  object; with `⊤` as a type (the row's fragment) the objects are just
  the types.

Lambek and Scott, part I, is closed and was not read; its statements
are not needed beyond these.

**Route.**

1. Types `ptype B`: base, `punit`, `pprod`, `parr`. Terms `ptm Γ A`
   over lists of types, variables by section 17's `fvar`. Renaming,
   substitution and their fusion laws, as `SimpleLambda` and
   `SimpleLambdaSubst` do for the arrow-only terms.
2. Conversion `pconv`: congruence, `β` and `η` for `→`, the two
   projection `β`s, surjective pairing, and `η` for the unit. Stable
   under substitution. Quotient `pqtm`.
3. Agreement with section 17: `ptype_of_stype` and `ptm_of_ltm` embed
   the arrow-only calculus, and `pconv_of_lconv` shows conversion is
   preserved, the agreement lemma `hierarchy.md` asks for when two
   definitions overlap.
4. Interpretation in any `CartesianClosed C` with `I : B -> C`: types to
   objects, contexts to left-nested products ending in the terminal
   object (as `CwFSimple` reads `Γ.A` as `Γ × I A`), terms to morphisms
   by `bp_pair`, projections, `exp_lam` and evaluation. Substitution
   lemma, then soundness `ccc_sound` from `exp_beta`, `exp_eta`,
   `bp_pair_pr1`, `bp_pair_pr2`, `bp_unique` and terminal uniqueness.
5. The term model `pterm_cat`: objects the types, `hom A A'` the classes
   of terms of `A'` in context `[A]`, composition by substitution,
   laws from the substitution laws on classes. Products are `pprod`,
   the terminal object is `punit`, and exponentials are `parr` (A–T
   Propositions 103–105).
6. Completeness `ccc_complete`: interpret in the term model with `I :=
   pbase`. The interpretation of `t` is the class of `t` with its
   variable read through the projections (A–T p. 72). Hence equal
   interpretations give equal classes. Stated as an equality of
   classes, so no `Univalence` is needed.
7. Heyting algebras as thin CCCs: `heyting_preorder` from
   `lattice_le`, and `heyting_ccc` on `preorder_precategory` with meet,
   top and `himp` as product, terminal object and exponential. Uniqueness
   is free, since homs are propositions. Then a term gives an inequality
   (`ptm_heyting_le`), the proof-irrelevant shadow of soundness.

**Lemmas in build order.**

```coq
(* proposed: Logic/ProductLambda *)
Inductive ptype (B : Type) : Type :=
| pbase : B -> ptype B
| punit : ptype B
| pprod : ptype B -> ptype B -> ptype B
| parr : ptype B -> ptype B -> ptype B.
Global Instance ishset_ptype {B : Type} `{IsHSet B} : IsHSet (ptype B).
Definition ptype_hset (B : HSet) : HSet := Build_HSet (ptype B).
Fixpoint ptype_of_stype {B : Type} (A : stype B) : ptype B.
(* in a section over {B : HSet}, T := ptype_hset B *)
Inductive ptm : list T -> T -> Type :=
| pvar {Γ : list T} {A : T} : fvar Γ A -> ptm Γ A
| pstar {Γ : list T} : ptm Γ punit
| ppair {Γ : list T} {A A' : T} : ptm Γ A -> ptm Γ A' -> ptm Γ (pprod A A')
| pfst {Γ : list T} {A A' : T} : ptm Γ (pprod A A') -> ptm Γ A
| psnd {Γ : list T} {A A' : T} : ptm Γ (pprod A A') -> ptm Γ A'
| plam {Γ : list T} {A A' : T} : ptm (cons A Γ) A' -> ptm Γ (parr A A')
| papp {Γ : list T} {A A' : T} : ptm Γ (parr A A') -> ptm Γ A -> ptm Γ A'.
Definition PSub (Γ Δ : list T) : Type := forall A : T, fvar Γ A -> ptm Δ A.
Definition pren {Γ Δ : list T} {A : T} (t : ptm Γ A) (ρ : forall A, fvar Γ A -> fvar Δ A) : ptm Δ A.
Definition psubst {Γ Δ : list T} {A : T} (t : ptm Γ A) (σ : PSub Γ Δ) : ptm Δ A.
Definition pinst {Γ : list T} {A A' : T} (b : ptm (cons A Γ) A') (a : ptm Γ A) : ptm Γ A'.
Definition pwk {Γ : list T} {A A' : T} (t : ptm Γ A) : ptm (cons A' Γ) A.
Definition pzero {Γ : list T} {A : T} : ptm (cons A Γ) A := pvar (inr idpath : fvar (cons A Γ) A).
Inductive pconv : forall {Γ : list T} {A : T}, ptm Γ A -> ptm Γ A -> Type :=
  (* refl, sym, trans, congruences for ppair, pfst, psnd, plam, papp, and: *)
| pc_beta {Γ A A'} (b : ptm (cons A Γ) A') (a : ptm Γ A) : pconv (papp (plam b) a) (pinst b a)
| pc_eta {Γ A A'} (c : ptm Γ (parr A A')) : pconv (plam (papp (pwk c) pzero)) c
| pc_fst_beta {Γ A A'} (t : ptm Γ A) (u : ptm Γ A') : pconv (pfst (ppair t u)) t
| pc_snd_beta {Γ A A'} (t : ptm Γ A) (u : ptm Γ A') : pconv (psnd (ppair t u)) u
| pc_pair_eta {Γ A A'} (t : ptm Γ (pprod A A')) : pconv (ppair (pfst t) (psnd t)) t
| pc_unit_eta {Γ} (t : ptm Γ punit) : pconv t pstar.
Definition pqtm (Γ : list T) (A : T) : Type := Quotient (@pconv Γ A).
Definition pqcl {Γ : list T} {A : T} (t : ptm Γ A) : pqtm Γ A := class_of _ t.
Theorem pconv_subst {Γ Δ : list T} {A : T} {t t' : ptm Γ A} (σ : PSub Γ Δ)
  : pconv t t' -> pconv (psubst t σ) (psubst t' σ).
Definition ptm_of_ltm {Γ : list (stype_hset B)} {A : stype_hset B} (t : ltm B Γ A)
  : ptm (list_map ptype_of_stype Γ) (ptype_of_stype A).
Theorem pconv_of_lconv {Γ : list (stype_hset B)} {A : stype_hset B} {t t' : ltm B Γ A}
  : lconv t t' -> pconv (ptm_of_ltm t) (ptm_of_ltm t').
Definition pterm_cat : PreCategory.
Definition pterm_ccc : CartesianClosed pterm_cat.

(* in a section over {B : HSet} {C : PreCategory} (X : CartesianClosed C) (I : B -> C) *)
Fixpoint pty_interp (A : ptype B) : C.        (* exp_ob (ccc_exps C X _ _) at parr *)
Fixpoint pctx_interp (Γ : list (ptype B)) : C. (* prod_ob (ccc_prods C X) (pctx_interp Γ) _ *)
Definition ptm_interp {Γ : list (ptype_hset B)} {A : ptype_hset B} (t : ptm B Γ A)
  : hom (pctx_interp Γ) (pty_interp A).
Theorem ptm_interp_subst {Γ Δ : list (ptype_hset B)} {A : ptype_hset B} (t : ptm B Γ A)
  (σ : PSub Γ Δ)
  : {s : hom (pctx_interp Δ) (pctx_interp Γ) & ptm_interp (psubst t σ) = cat_comp s (ptm_interp t)}.
Theorem ccc_sound {Γ : list (ptype_hset B)} {A : ptype_hset B} {t t' : ptm B Γ A}
  : pconv t t' -> ptm_interp t = ptm_interp t'.
Theorem ccc_complete {A A' : ptype_hset B} (t t' : ptm B (cons A nil) A')
  (h : forall (C : PreCategory) (X : CartesianClosed C) (I : B -> C),
         ptm_interp X I t = ptm_interp X I t')
  : pqcl t = pqcl t'.

(* in a section over {H : Type} `{IsHeytingAlgebra H} *)
Definition heyting_preorder : Preorder := Build_Preorder H _ _.
Definition heyting_ccc : CartesianClosed (preorder_precategory heyting_preorder).
Corollary ptm_heyting_le {B : HSet} (v : B -> H) {Γ : list (ptype_hset B)} {A : ptype_hset B}
  (t : ptm B Γ A)
  : @pctx_interp B _ heyting_ccc v Γ ≤ @pty_interp B _ heyting_ccc v A.
```

**Already in Quince.**

- `Categories/CartesianClosed`: the record `CartesianClosed`
  (`ccc_terminal`, `ccc_isterminal`, `ccc_prods`, `ccc_exps`),
  `exp_functor`, `exp_adjunction`, `cartesian_closed_hset` (a test
  instance). `Categories/Exponential`: `BinProducts`, `prod_ob`,
  `bp_map`, `exp_lam`, `exp_beta`, `exp_unique`, `exp_eta`,
  `exp_lam_eval`, `exp_lam_natural` (A–T's Proposition 97).
  `Categories/BinProduct`: `bp_pair`, `bp_pair_pr1`, `bp_pair_pr2`,
  `bp_unique`. `Categories/Terminal`: `IsTerminal`.
- `Categories/Category`: `preorder_precategory`; composition
  `cat_comp f g` is diagrammatic (`f` then `g`).
- Section 17's arrow-only calculus: `SimpleTypes` (`stype`, `tarr`),
  `FreeSCwF` (`fvar`), `SimpleLambda` (`ltm`, `lren`, `lren_lren`),
  `SimpleLambdaSubst` (`lsubst`, `linst`, `lsubst_lsubst`,
  `lsubst_linst`), `SimpleConversion` (`lconv`, `lconv_subst`),
  `SimpleLambdaQuot` (`qtm`, `qsubst`, `qsubst_qsubst`,
  `qsub_merely_rep`), and the initiality `LambdaCwFInitial`. Copy
  their proof structure for `ptm`; the merely-representatives argument
  for substituting classes carries over.
- `TypeTheory/CwFSimple` (`simple_cwf`) reads contexts as products, the
  same nesting `pctx_interp` uses.

**Obstacles.**

- One definition per concept: `ptype` overlaps `stype`. The other
  option is to add `punit` and `pprod` to `stype` and update section
  17's dozen files, including the initiality proof. That is a larger
  batch, and the arrow-only cwf results would have to be restated. The
  hint proposes the separate type with the embedding and
  `pconv_of_lconv`.
- Order: the old row said the term model "is section 17's free
  cartesian closed category". That node (Gluing and normalisation by
  evaluation) is absent and comes later. This node builds the term
  model; the gluing node will need its freeness (initiality among CCCs
  with an interpretation of `B`), which is not in this row and can be a
  later sub-node. The row was reworded accordingly.
- A–T write composition right to left (`f ∘ g`); Quince's `cat_comp f g`
  is `g ∘ f`. Their `⟨f, g⟩` is `bp_pair f g`, and their `Λ(f)` is
  `exp_lam _ f`.
- Funext: `LambdaCwF` takes it and `SimpleLambdaQuot` does not. If the
  term model's laws need it, keep it a section hypothesis.
- `pconv` is an equivalence, never oriented as a reduction: the route
  uses only its quotient. Normalisation for this calculus, with unit
  and pairing `η`, belongs to section 17's gluing node.

**Split.** (a) `ptype`, `ptm`, substitution and its laws; (b)
conversion, quotient, the embedding of section 17's calculus; (c)
interpretation, substitution lemma, soundness; (d) term model,
completeness, Heyting algebras as thin CCCs. (a) is a port of three
existing files and is the largest.

**Checked against.** Abramsky and Tzevelekos, arXiv 1102.1313v1,
pp. 66–73, text, p. 70 rendered; Lambek and Scott not read (closed);
the statements typechecked at `05b6a89`.

## Incompleteness and ordinal analysis

**Statements.** Kirst and Peters, "Gödel's theorem without tears:
essential incompleteness in synthetic computability", CSL 2023, LIPIcs
252, 30:1–30:18 (CC-BY), read in the LIPIcs PDF:

- Definitions 1, 3, 4, pp. 30:4–30:5: decidable, semi-decidable and
  enumerable predicates; partial functions as step-indexed
  `X → ℕ → option Y`, deterministic; many-one reductions. Section 2.3,
  p. 30:5: PA is the defining equations of `⊕`, `⊗`, injectivity of
  `S`, `S x ≠ 0`, and induction; Q replaces induction by case
  distinction. The same page warns that synthetic notions are
  meaningful only while no classical axiom is assumed.
- Definition 7, p. 30:6: a formal system is sentences, a negation, and
  a semi-decidable, consistent provability. Lemma 9 (partial decider)
  and Fact 10 (a complete system is decidable), p. 30:6. Theorem 12
  (weak incompleteness), p. 30:7.
- Axiom 13 (EPF), p. 30:7: a universal partial function. Fact 15,
  p. 30:7: every partial decider of the self-halting problem diverges
  on an explicit input. Theorem 16, p. 30:8.
- Definition 17 and Fact 19, p. 30:8: strong separability, and the
  recursive inseparability of `K⁰`, `K¹`. Theorem 20 (Gödel–Rosser)
  and Theorem 21 (essential undecidability), p. 30:9.
- Definition 23 and Axiom 24 (CTQ), p. 30:10: for every partial
  `f : ℕ ⇀ ℕ` there is a `Σ₁` formula `φ(x, y)` with
  `f x ↓ y ↔ Q ⊢ ∀y'. φ(x, y') ↔ y' ≡ y`. `Σ₁` there is semantic: an
  existential prefix over a formula all of whose closed instances Q
  proves or refutes. Theorem 28, p. 30:11: representability; its part
  (2) makes disjoint enumerable predicates strongly `Σ₁`-separable.
  Theorem 29: every consistent
  axiomatisation `A ⊇ Q` has an independent sentence; Theorem 30: it is
  undecidable (p. 30:11, rendered). Section 6, pp. 30:11–30:12: CTQ from
  EPF for µ-recursive functions through the DPRM theorem.

O'Connor, "Essential incompleteness of arithmetic verified by Coq",
TPHOLs 2005, arXiv cs/0505034v2 (LaTeX source), section "The Statement
of Incompleteness": for `T ⊇ NN` that expresses its own axioms and is a
decidable set, there is a sentence `f` with `T ⊢ f ∨ T ⊢ ¬f` implying
`T` inconsistent. The nine axioms of NN are in the section "Languages
and Theories of Number Theory". In "Definition of Formula" he reports
that named variables cost constant renaming work and that de Bruijn
indices might have been better.

Castéran et al., *Hydras & Co.* (the `coq-hydra-battles`
documentation, version of 19 February 2024), chapter 4: `T1` with
`cons a n b` for `ω^a·(n+1)+b`, p. 74; `nf` by a Boolean `nf_b`, p. 80;
`lt` by a comparison function; Exercise 4.4, p. 87, `lt` is not
well-founded on all terms; Theorem `nf_Acc`, p. 89, every term in
normal form is accessible for `LT` (rendered); Corollary `T1_wf`,
p. 89.

Bryce and Goré, "A formally verified constructive proof of the
consistency of Peano arithmetic using ordinal assignments", arXiv
2603.00487v1 (2026, marked a draft; LaTeX source): Gentzen's proof in
Gödel's reformulation, verified in Coq. Its sections are the Hilbert
system for PA, ordinals in normal form with transfinite induction
(taken from Castéran and Contejean), the infinitary sequent calculus
`PA_ω`, cut elimination with ordinal bounds (`cut_elim`), consistency
of `PA_ω`, and the embedding of PA (`PA_Consistent`).

**Route.**

1. Synthetic computability with HProp-valued predicates: semi-deciders
   `X → ℕ → Bool` with `hexists`, partial functions step-indexed,
   `pf_returns` truncated. `minimal_n` turns a `hexists` of a decidable
   stage into a witness, which the partial decider's totalisation in
   Fact 10 needs.
2. The abstract theorems (Lemma 9, Fact 10, Theorem 12) for any
   `IsFormalSystem`. No Church's thesis yet.
3. Under the hypothesis `EPF`: the self-halting problems, Fact 15 and
   Fact 19 by diagonalisation, then Theorems 20 and 21. All abstract.
4. First-order arithmetic: `pa_sig` over the first node's syntax.
   Equality is a predicate, so the theory carries the equality axioms.
   A theory is an HProp predicate on closed formulas, and `tprv`
   derivability from finitely many of its members. Q's axioms, numerals,
   `Σ₁` formulas.
5. Under the hypothesis `CTQ`, Theorem 28 (2) and then Theorems 29 and
   30, by instantiating step 3 at the formal system of a consistent,
   enumerable `T ⊇ Q`. Deriving CTQ (Kirst and Peters, section 6) needs
   µ-recursive functions and the DPRM theorem; it is a far target, and
   the only place section 18's machine model enters.
6. Ordinal notations: `cnf`, `cnf_ltb`, `cnf_nf`, and `cnf_LT` the order
   restricted to normal forms. Accessibility of normal forms
   (`cnf_LT_accessible`) goes by Castéran's strengthened predicate
   (p. 88: accessibility of `cons a n b` for all `n` and `b`, by
   induction on accessibility of `a`), then `iswellfounded_cnf_LT`.
   Constructive.
7. Far target: Gentzen's consistency proof along Bryce and Goré.

**Lemmas in build order.**

```coq
(* proposed: Logic/Synthetic *)
Definition semi_decider {X : Type} (P : X -> Type) (f : X -> nat -> Bool) : Type
  := forall x, P x <-> hexists (fun k => f x k = true).
Definition decider {X : Type} (P : X -> Type) (d : X -> Bool) : Type := forall x, P x <-> d x = true.
Definition pfun (X Y : Type) : Type := X -> nat -> option Y.
Definition pf_deterministic {X Y : Type} (f : pfun X Y) : Type
  := forall x k k' y y', f x k = Some y -> f x k' = Some y' -> y = y'.
Definition pf_returns {X Y : Type} (f : pfun X Y) (x : X) (y : Y) : HProp
  := hexists (fun k => f x k = Some y).
Class EPF := {
  epf_theta : nat -> pfun nat nat ;
  epf_theta_det : forall c, pf_deterministic (epf_theta c) ;
  epf_universal : forall f : pfun nat nat, pf_deterministic f ->
      hexists (fun c => forall x y, pf_returns (epf_theta c) x y <-> pf_returns f x y) }.
Class IsFormalSystem (S : Type) (neg : S -> S) (prv : S -> HProp) := {
  fs_semidec : {f : S -> nat -> Bool & semi_decider prv f} ;
  fs_consistent : forall φ, prv φ -> prv (neg φ) -> Empty }.
(* in a section over S neg prv `{!IsFormalSystem S neg prv} *)
Definition fs_complete : Type := forall φ, prv φ + prv (neg φ).
Definition fs_independent (φ : S) : Type := (prv φ -> Empty) * (prv (neg φ) -> Empty).
Lemma partial_decider
  : {d : pfun S Bool & pf_deterministic d
      * forall φ, (prv φ <-> pf_returns d φ true) * (prv (neg φ) <-> pf_returns d φ false)}.
Theorem complete_decidable : fs_complete -> {d : S -> Bool & decider prv d}.
Theorem weak_incompleteness {X : Type} (P : X -> HProp) (r : X -> S)
  (hr : forall x, P x <-> prv (r x)) : fs_complete -> {d : X -> Bool & decider P d}.
(* in a section with `{EPF} *)
Definition self_halt (x : nat) : HProp := hexists (fun y => pf_returns (epf_theta x) x y).
Definition self_halt_val (b : nat) (x : nat) : HProp := pf_returns (epf_theta x) x b.
Theorem self_halt_undecidable (d : pfun nat Bool) (hd : pf_deterministic d)
  (h : forall x, self_halt x <-> pf_returns d x true)
  : {x : nat & (self_halt x -> Empty) * forall b, pf_returns d x b -> Empty}.
Theorem self_halt_inseparable (s : pfun nat Bool) (hs : pf_deterministic s)
  (h : forall x, (self_halt_val 1%nat x -> pf_returns s x true)
                 * (self_halt_val 0%nat x -> pf_returns s x false))
  : {x : nat & (self_halt_val 1%nat x -> Empty) * (self_halt_val 0%nat x -> Empty)
               * forall b, pf_returns s x b -> Empty}.
Definition strongly_separates (r : nat -> S) : Type
  := forall x, (self_halt_val 1%nat x -> prv (r x)) * (self_halt_val 0%nat x -> prv (neg (r x))).
Theorem goedel_rosser (r : nat -> S) (hr : strongly_separates r)
  (prv' : S -> HProp) `{!IsFormalSystem S neg prv'} (ext : forall φ, prv φ -> prv' φ)
  : {φ : S & fs_independent neg prv' φ}.
Theorem essential_undecidability (r : nat -> S) (hr : strongly_separates r)
  (prv' : S -> HProp) `{!IsFormalSystem S neg prv'} (ext : forall φ, prv φ -> prv' φ)
  (d : S -> Bool) : decider prv' d -> Empty.

(* proposed: Logic/Robinson, over the first node's syntax *)
Inductive pa_func := pa_zero | pa_succ | pa_plus | pa_mult.
Inductive pa_pred := pa_eq.
Definition pa_sig : FolSig
  := Build_FolSig pa_func (fun f => match f with pa_zero => 0%nat | pa_succ => 1%nat | _ => 2%nat end)
       pa_pred (fun _ => 2%nat).
Definition theory : Type := form pa_sig 0 -> HProp.
Definition tprv (T : theory) (φ : form pa_sig 0) : HProp
  := hexists (fun Γ : list (form pa_sig 0) => (forall ψ, InList ψ Γ -> T ψ) * nd clas Γ φ).
(* in a section over (robinson : theory) *)
Definition sigma1 {n : nat} (φ : form pa_sig n) : Type.
Definition numeral (k : nat) : term pa_sig 0.
Definition sub2 {n : nat} (a b : term pa_sig n) : Fin 2 -> term pa_sig n
  := fun i => match i with inl _ => a | inr _ => b end.
Definition feq {n : nat} (a b : term pa_sig n) : form pa_sig n := fatom (Sg := pa_sig) pa_eq (sub2 a b).
Definition fiff {n : nat} (φ ψ : form pa_sig n) : form pa_sig n := fand (fimp φ ψ) (fimp ψ φ).
Definition wk0 (t : term pa_sig 0) : term pa_sig 1 := rename t fin_incl.
Definition v0 : term pa_sig 1 := tvar (var0 (n := 0)).
Definition CTQ : Type
  := forall f : pfun nat nat, pf_deterministic f ->
     hexists (fun φ : form pa_sig 2 => sigma1 φ *
       forall x y, pf_returns f x y <->
         tprv robinson (fall (fiff (fsubst φ (sub2 (wk0 (numeral x)) v0)) (feq v0 (wk0 (numeral y)))))).
Theorem robinson_essentially_incomplete (ct : CTQ) (T : theory)
  (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
  (henum : {f : form pa_sig 0 -> nat -> Bool & semi_decider T f})
  : {φ : form pa_sig 0 & (tprv T φ -> Empty) * (tprv T (fneg φ) -> Empty)}.
Theorem robinson_essentially_undecidable (ct : CTQ) (T : theory)
  (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
  (d : form pa_sig 0 -> Bool) : decider (tprv T) d -> Empty.

(* proposed: Logic/CantorNormalForm *)
Inductive cnf : Type :=
| cnf_zero : cnf
| cnf_cons : cnf -> nat -> cnf -> cnf.   (* ω^a · (n+1) + b *)
Definition cnf_ltb : cnf -> cnf -> Bool.
Definition cnf_lt (a b : cnf) : Type := cnf_ltb a b = true.
Definition cnf_nf : cnf -> Bool.
Definition cnf_LT (a b : cnf) : Type := (cnf_nf a = true) * cnf_lt a b * (cnf_nf b = true).
Global Instance ishset_cnf : IsHSet cnf.
Lemma cnf_lt_trans (a b c : cnf) : cnf_lt a b -> cnf_lt b c -> cnf_lt a c.
Lemma cnf_lt_not_wf : {f : nat -> cnf & forall k, cnf_lt (f (S k)) (f k)}.
Theorem cnf_LT_accessible (a : cnf) : cnf_nf a = true -> Accessible cnf_LT a.
Global Instance iswellfounded_cnf_LT : IsWellFounded cnf_LT.

(* far target; (peano : theory) holds Q's axioms and the induction schema *)
Theorem pa_consistent : tprv peano fbot -> Empty.
```

**Already in Quince.**

- The first node's syntax, `nd clas`, `fsubst`; the cut node is not
  needed until Gentzen's proof, and there `PA_ω` has its own cut
  elimination.
- `OrderTheory/WellFounded`: `Accessible`, `IsWellFounded`, `wf_ind`,
  `accessible_subrelation`, `iswellfounded_pullback`.
  `OrderTheory/Ordinal` (`IsOrdinal`) and `OrdinalOfOrdinals`: a later
  lemma could show that `cnf` in normal form with `cnf_LT` is an
  ordinal in the HoTT Book sense, linking the notation to Quince's
  ordinals.
- `Combinatorics/BoundedSearch`: `minimal_n`; the kernel's `Truncations.Core`
  (`hexists`, `merely`).

**Obstacles.**

- Never with `ExcludedMiddle`. In Coq-HoTT, `ExcludedMiddle` gives
  `P + ¬P` as data for every HProp `P`, so it turns `self_halt` into a
  function `ℕ → Bool` deciding it, against Fact 15. `EPF` or `CTQ`
  together with `ExcludedMiddle` is therefore inconsistent in Quince's
  foundation. (In Coq's `Prop`, excluded middle produces no functions.)
  Kirst and Peters warn of this in general terms on p. 30:5; the HoTT
  form is this hint's observation. Files assuming `EPF` or `CTQ` must
  not import classical sections, and this node cannot share a section
  with the Kripke node's classical completeness.
- `EPF` and `CTQ` are section hypotheses (classes or arguments), never
  axioms (`proofs.md`). Church's thesis is consistent with univalent
  type theory: Swan and Uemura, "On Church's thesis in cubical
  assemblies", arXiv 1905.03014, abstract (read).
- Equality: the first node's syntax has no equality rules. `robinson`
  and `peano` must include reflexivity, symmetry, transitivity and
  congruence for `S`, `⊕`, `⊗`, `=`. Kirst and Peters use a syntax with
  built-in `≡` (p. 30:5); O'Connor works in a language with `<` (NN).
  Q's exact axiom list was not read in either text and is from memory.
- The CTQ statement above was typechecked as a shape; the batch should
  check its substitution indices with an `Example` on a concrete
  formula (`proofs.md`, Test before proving).
- Scope: the node says "Robinson arithmetic essentially incomplete and
  undecidable"; with CTQ as a hypothesis that is two batches. Deriving
  CTQ needs µ-recursive functions and DPRM (Kirst and Peters, section
  6). That is a far target of its own, and the only use of section 18's
  machine-model row; the row's prerequisite was narrowed to say so.
- `cnf_lt` is not well-founded on all terms (Castéran's Exercise 4.4),
  so well-foundedness is stated for `cnf_LT`, the order restricted to
  normal forms, as Castéran's `LT`.
- Gentzen's proof is a far target. Bryce and Goré's development is a
  2026 draft, and their `PA_ω` derivations are infinitely branching
  trees (an ω-rule). In Quince these are functions `nat → ptree`, and
  equality of derivations then needs Funext.

**Split.** (a) synthetic computability and the abstract theorems
without Church's thesis (Lemma 9 to Theorem 12); (b) under `EPF`,
Facts 15 and 19, Theorems 20 and 21; (c) Robinson arithmetic and its
essential incompleteness and undecidability under `CTQ`; (d) ordinal
notations below ε₀, well-founded; (e) far: CTQ from µ-recursive
functions; (f) far: Gentzen's consistency proof. (d) is independent of
the rest and can go first.

**Checked against.** Kirst and Peters, CSL 2023, pp. 30:4–30:12, text,
p. 30:11 rendered; O'Connor, arXiv cs/0505034v2, LaTeX source; Castéran
et al., *Hydras & Co.* (2024), pp. 73–89, text, p. 89 rendered; Bryce
and Goré, arXiv 2603.00487v1, LaTeX source (sections listed above);
Swan and Uemura, arXiv 1905.03014, abstract; the statements typechecked
at `05b6a89`.
