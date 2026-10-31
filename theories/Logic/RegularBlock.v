(** Existentials over a block of variables. In scope [k + n] the [k]
    innermost variables form a block [ȳ], read through [fin_l], and the
    [n] outer ones [x̄], read through [fin_r]; [rexs k] binds the block,
    so that [rexs k φ] is Butz's [∃ȳ φ(x̄, ȳ)]. Weakening [rwk k] puts a
    formula of the outer scope under the block, and a pair of tuples
    [fin_app k n ys xs] substitutes for both blocks at once. The rules
    of the calculus for [∃] extend to blocks: elimination and its
    converse, the unit, monotonicity, introduction at a tuple of terms,
    and Frobenius both ways. The provably functional formulas built
    on them are Logic/RegularFunctional.v.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, pp. 26-27,
    whose syntactic category composes by [∃ȳ] over a list of variables;
    the calculus of [Logic/RegularCalculus] binds one variable at a
    time, and these rules are its iterates.

    Contents:
    1. Blocks of variables and block existentials
    2. Substitution through blocks
    3. The rules for block existentials
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived; TypeTheory Binding, Substitution; Hierarchy FinSets,
    FinBlocks; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived.

(** * 1. Blocks of variables and block existentials *)

Section Block.

  Context {Sg : FolSig}.

  (** [∃ȳ φ], the [k] innermost variables bound. *)
  Fixpoint rexs (k : nat) {n : nat} : rform Sg (k + n)%nat -> rform Sg n
    := match k return rform Sg (k + n)%nat -> rform Sg n with
       | O => fun φ => φ
       | S k => fun φ => rexs k (rex φ)
       end.

  (** The block's variables, and the outer ones, as terms. *)
  Definition bvar (k n : nat) (y : Fin k) : term Sg (k + n)%nat := tvar (fin_l k n y).

  Definition ovar (k n : nat) (x : Fin n) : term Sg (k + n)%nat := tvar (fin_r k n x).

  (** Weakening under a block. *)
  Definition rwk (k : nat) {n : nat} (φ : rform Sg n) : rform Sg (k + n)%nat := rsubst φ (ovar k n).

  Example rexs_two {n : nat} (φ : rform Sg (2 + n)%nat) : rexs 2 φ = rex (rex φ) := idpath.

  Example rwk_req {n : nat} (x y : Fin n)
    : rwk 1 (req (tvar x) (tvar y)) = req (tvar (fin_incl x)) (tvar (fin_incl y)) := idpath.

  (** * 2. Substitution through blocks *)

  Context `{Funext}.

  Lemma rsubst_rexs (k : nat) {m n : nat} (φ : rform Sg (k + m)%nat) (σ : Fin m -> term Sg n)
    : rsubst (rexs k φ) σ = rexs k (rsubst φ (lift_sub k σ)).
  Proof.
    revert φ. induction k as [|k IH]; intro φ; [reflexivity |]. exact (IH (rex φ)).
  Qed.

  (** One more variable in the block is one more weakening. *)
  Lemma rwk_succ (k : nat) {n : nat} (φ : rform Sg n) : rwk (S k) φ = rshift (rwk k φ).
  Proof. exact (rsubst_rsubst φ (ovar k n) (fun x => tvar (fin_incl x)))^. Qed.

  (** Substituting a pair of tuples into a weakened formula substitutes
      the outer tuple. *)
  Lemma rwk_join (k : nat) {m n : nat} (φ : rform Sg m) (ys : Fin k -> term Sg n)
    (xs : Fin m -> term Sg n)
    : rsubst (rwk k φ) (fin_app k m ys xs) = rsubst φ xs.
  Proof.
    refine (rsubst_rsubst _ _ _ @ rsubst_ext _ _ _ _). intro x. exact (fin_app_r k m ys xs x).
  Qed.

  (** The block's and the outer variables, joined, are all variables. *)
  Lemma rsubst_join_var (k : nat) {n : nat} (φ : rform Sg (k + n)%nat)
    : rsubst φ (fin_app k n (bvar k n) (ovar k n)) = φ.
  Proof.
    refine (rsubst_ext _ _ _ _ @ rsubst_var φ). intro z. exact (fin_app_eta k n tvar z).
  Qed.

  Lemma rsubst_rwk (k : nat) {m n : nat} (φ : rform Sg m) (σ : Fin m -> term Sg n)
    (τ : Fin (k + m)%nat -> term Sg (k + n)%nat) (h : forall x, τ (fin_r k m x) = subst (σ x) (ovar k n))
    : rsubst (rwk k φ) τ = rwk k (rsubst φ σ).
  Proof.
    exact (rsubst_rsubst φ (ovar k m) τ @ rsubst_ext φ _ _ h @ (rsubst_rsubst φ σ (ovar k n))^).
  Qed.

  (** Lifting a substitution over a block fixes the block's variables
      and weakens the substitution's values. *)
  Lemma lift_sub_fin_l (k : nat) {m n : nat} (σ : Fin m -> term Sg n) (y : Fin k)
    : lift_sub k σ (fin_l k m y) = bvar k n y.
  Proof.
    induction k as [|k IH]; [destruct y |].
    destruct y as [y | []]; [exact (ap (fun t => rename t fin_incl) (IH y)) | reflexivity].
  Qed.

  Lemma lift_sub_fin_r (k : nat) {m n : nat} (σ : Fin m -> term Sg n) (x : Fin m)
    : lift_sub k σ (fin_r k m x) = subst (σ x) (ovar k n).
  Proof.
    induction k as [|k IH]; [exact (subst_var _)^ |].
    exact (ap (fun t => rename t fin_incl) IH @ rename_as_subst _ _ @ subst_subst _ _ _).
  Qed.

End Block.

Arguments rexs {Sg} k {n} φ.

(** * 3. The rules for block existentials *)

Section BlockRules.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  Definition rd_exs_elim (k : nat) {n : nat} (ψ : rform Sg (k + n)%nat) (p : rform Sg n)
    (d : rderiv T ψ (rwk k p)) : rderiv T (rexs k ψ) p.
  Proof.
    revert ψ d. induction k as [|k IH]; intros ψ d.
    - exact (transport (rderiv T ψ) (rsubst_var p) d).
    - refine (IH (rex ψ) (rd_ex_elim T _ _ _)).
      exact (transport (rderiv T ψ) (rwk_succ k p) d).
  Defined. (* data: a derivation, which later rules compose *)

  Definition rd_exs_inv (k : nat) {n : nat} (ψ : rform Sg (k + n)%nat) (p : rform Sg n)
    (d : rderiv T (rexs k ψ) p) : rderiv T ψ (rwk k p).
  Proof.
    revert ψ d. induction k as [|k IH]; intros ψ d.
    - exact (transport (rderiv T ψ) (rsubst_var p)^ d).
    - refine (transport (rderiv T ψ) (rwk_succ k p)^ _).
      exact (rd_ex_inv T _ _ (IH (rex ψ) d)).
  Defined. (* data: a derivation, which later rules compose *)

  (** [ψ ⊢ ↑(∃ȳ ψ)]. *)
  Definition rd_exs_unit (k : nat) {n : nat} (ψ : rform Sg (k + n)%nat)
    : rderiv T ψ (rwk k (rexs k ψ))
    := rd_exs_inv k ψ _ (rd_refl _).

  Definition rd_exs_mono (k : nat) {n : nat} {ψ χ : rform Sg (k + n)%nat} (d : rderiv T ψ χ)
    : rderiv T (rexs k ψ) (rexs k χ)
    := rd_exs_elim k ψ _ (rd_cut _ _ _ d (rd_exs_unit k χ)).

  (** [ψ(x̄, t̄) ⊢ ∃ȳ ψ(x̄, ȳ)]. *)
  Definition rd_exs_intro (k : nat) {n : nat} (ψ : rform Sg (k + n)%nat) (ts : Fin k -> term Sg n)
    : rderiv T (rsubst ψ (fin_app k n ts tvar)) (rexs k ψ)
    := transport (rderiv T _) (rwk_join k (rexs k ψ) ts tvar @ rsubst_var _)
         (rd_subst _ _ (fin_app k n ts tvar) (rd_exs_unit k ψ)).

  (** Frobenius for a block: [∃ȳ ψ ∧ p ⊢ ∃ȳ (ψ ∧ ↑p)]. *)
  Definition rd_exs_frob (k : nat) {n : nat} (ψ : rform Sg (k + n)%nat) (p : rform Sg n)
    : rderiv T (rand (rexs k ψ) p) (rexs k (rand ψ (rwk k p))).
  Proof.
    revert ψ. induction k as [|k IH]; intro ψ.
    - exact (transport (fun r => rderiv T _ (rand ψ r)) (rsubst_var p)^ (rd_refl _)).
    - refine (rd_cut _ _ _ (IH (rex ψ)) (rd_exs_mono k _)).
      refine (transport (fun r => rderiv T _ (rex (rand ψ r))) (rwk_succ k p)^ _).
      exact (rd_frob T ψ (rwk k p)).
  Defined. (* data: a derivation, which later rules compose *)

  Definition rd_exs_frob_inv (k : nat) {n : nat} (ψ : rform Sg (k + n)%nat) (p : rform Sg n)
    : rderiv T (rexs k (rand ψ (rwk k p))) (rand (rexs k ψ) p)
    := rd_exs_elim k _ (rand (rexs k ψ) p) (rd_and_mono T (rd_exs_unit k ψ) (rd_refl _)).

End BlockRules.

(** * 4. Examples *)

Example bvar_ovar_one {Sg : FolSig} {n : nat} (x : Fin n)
  : (bvar (Sg := Sg) 1 n (inr tt), ovar (Sg := Sg) 1 n x) = (tvar var0, tvar (fin_incl x))
  := idpath.

(** Over an empty block the rules are transports along [rsubst φ tvar = φ]. *)
Example rd_exs_elim_zero `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n : nat}
  (ψ p : rform Sg n) (d : rderiv T ψ (rwk 0 p))
  : rd_exs_elim T 0 ψ p d = transport (rderiv T ψ) (rsubst_var p) d := idpath.

Example rd_exs_inv_zero `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n : nat}
  (ψ p : rform Sg n) (d : rderiv T ψ p)
  : rd_exs_inv T 0 ψ p d = transport (rderiv T ψ) (rsubst_var p)^ d := idpath.

Example rd_exs_unit_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (k : nat) {n : nat}
  (ψ : rform Sg (k + n)%nat)
  : rd_exs_unit T k ψ = rd_exs_inv T k ψ _ (rd_refl _) := idpath.

Example rd_exs_mono_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (k : nat) {n : nat}
  (ψ χ : rform Sg (k + n)%nat) (d : rderiv T ψ χ)
  : rd_exs_mono T k d = rd_exs_elim T k ψ _ (rd_cut _ _ _ d (rd_exs_unit T k χ)) := idpath.

Example rd_exs_intro_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (k : nat) {n : nat}
  (ψ : rform Sg (k + n)%nat) (ts : Fin k -> term Sg n)
  : rd_exs_intro T k ψ ts
    = transport (rderiv T _) (rwk_join k (rexs k ψ) ts tvar @ rsubst_var _)
        (rd_subst _ _ (fin_app k n ts tvar) (rd_exs_unit T k ψ)) := idpath.

Example rd_exs_frob_zero `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n : nat}
  (ψ p : rform Sg n)
  : rd_exs_frob T 0 ψ p
    = transport (fun r => rderiv T _ (rand ψ r)) (rsubst_var p)^ (rd_refl _) := idpath.

Example rd_exs_frob_inv_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (k : nat) {n : nat}
  (ψ : rform Sg (k + n)%nat) (p : rform Sg n)
  : rd_exs_frob_inv T k ψ p
    = rd_exs_elim T k _ (rand (rexs k ψ) p) (rd_and_mono T (rd_exs_unit T k ψ) (rd_refl _))
  := idpath.
