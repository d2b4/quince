(** Derived rules of the regular calculus: Butz's Lemma 4.2. A finite
    conjunction proves each conjunct and is proved by proving each
    ([rd_rconj_proj], [rd_rconj_intro]); equal tuples give equal values
    of every term ([rd_eq_cong]), from the congruence rule for function
    symbols; together with the Frobenius rule and its converse
    ([rd_frob_inv]), these give Lemma 4.2:

    - (i) [∃x (p(x) ∧ q) ⊣⊢ (∃x p(x)) ∧ q] for [x] not free in [q]: the
      rule [rd_frob] and [rd_frob_inv];
    - (ii) replacement, [σ = τ ∧ φ[σ] ⊢ φ[τ]] for every regular [φ] and
      substitutions [σ, τ] ([rd_replace]), by induction on [φ]; under
      [∃] the equations are carried inside by Frobenius and weakened
      ([rd_shift_reqs]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 4.2 (p. 22),
    whose proof is left there as an exercise. Butz states (ii) for the
    variables [x̄, x̄'] of one context; here it is stated for any two
    substitutions, which [rd_subst] makes equivalent. Clause (i) does not
    follow from Butz's rules 1.1 to 3.5 ([Logic/RegularCalculus] gives a
    model where it fails), so the calculus has the rule [rd_frob], from
    the side context of the [∃]-elimination rule in Jacobs,
    *Categorical Logic and Type Theory* (Elsevier, 1999), Fig. 4.1
    (p. 225); (ii) is Jacobs's replacement rule there, for a tuple of
    terms rather than one, stated for every formula. Butz states (i)
    for a block [x̄] of variables; here it is for one, and the block is
    [rd_exs_frob] of [Logic/RegularBlock].

    Contents:
    1. Finite conjunctions and equations
    2. Frobenius (Lemma 4.2 (i))
    3. Replacement (Lemma 4.2 (ii))

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus.

Section Derived.

  Context {Sg : FolSig} (T : RegTheory Sg).

  (** * 1. Finite conjunctions and equations *)

  Definition rd_rconj_proj {n k : nat} (φs : Fin k -> rform Sg n) (i : Fin k)
    : rderiv T (rconj k φs) (φs i).
  Proof.
    induction k as [|k IH].
    - destruct i.
    - destruct i as [i | []].
      + exact (rd_cut _ _ _ (rd_and_fst T _ _) (IH (fun j => φs (inl j)) i)).
      + exact (rd_and_snd T _ _).
  Defined. (* data: a derivation, which later rules compose *)

  Definition rd_rconj_intro {n k : nat} {χ : rform Sg n} (φs : Fin k -> rform Sg n)
    (h : forall i, rderiv T χ (φs i)) : rderiv T χ (rconj k φs).
  Proof.
    induction k as [|k IH].
    - exact (rd_top χ).
    - exact (rd_and_intro T _ _ _ (IH _ (fun j => h (inl j))) (h (inr tt))).
  Defined. (* data: a derivation, which later rules compose *)

  Definition rd_sym {n : nat} {χ : rform Sg n} {s t : term Sg n} (d : rderiv T χ (req s t))
    : rderiv T χ (req t s)
    := rd_cut _ _ _ d (rd_eq_sym T s t).

  Definition rd_trans {n : nat} {χ : rform Sg n} {s t u : term Sg n}
    (d : rderiv T χ (req s t)) (e : rderiv T χ (req t u)) : rderiv T χ (req s u)
    := rd_cut _ _ _ (rd_and_intro T _ _ _ d e) (rd_eq_trans T s t u).

  (** Equal tuples give equal values of a term: [σ = τ ⊢ s[σ] = s[τ]]. *)
  Definition rd_eq_cong {k n : nat} (s : term Sg k) (σ τ : Fin k -> term Sg n)
    : rderiv T (reqs σ τ) (req (subst s σ) (subst s τ)).
  Proof.
    induction s as [k x | k f ts IH].
    - exact (rd_rconj_proj _ x).
    - exact (rd_cut _ _ _ (rd_rconj_intro (χ := reqs σ τ) _ (fun i => IH i σ τ))
               (rd_eq_func T f _ _)).
  Defined. (* data: a derivation, which later rules compose *)

  (** * 2. Frobenius (Lemma 4.2 (i)) *)

  (** The converse of [rd_frob]: [∃(ψ ∧ ↑p) ⊢ ∃ψ ∧ p]. *)
  Definition rd_frob_inv {n : nat} (ψ : rform Sg (S n)) (p : rform Sg n)
    : rderiv T (rex (rand ψ (rshift p))) (rand (rex ψ) p)
    := rd_ex_elim T _ (rand (rex ψ) p) (rd_and_mono T (rd_ex_unit T ψ) (rd_refl _)).

  (** * 3. Replacement (Lemma 4.2 (ii)) *)

  Context `{Funext}.

  (** Weakened equations between two tuples prove the equations between
      the lifted tuples, whose new component is [x₀ = x₀]. *)
  Definition rd_shift_reqs {k n : nat} (σ τ : Fin k -> term Sg n)
    : rderiv T (rshift (reqs σ τ)) (reqs (lift_sub 1 σ) (lift_sub 1 τ)).
  Proof.
    refine (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_top _) (rd_eq_refl _))).
    refine (transport (fun φ => rderiv T φ _) _^ (rd_refl _)).
    refine (rsubst_reqs _ _ _ @ _).
    change (reqs (fun i => subst (σ i) (fun x : Fin n => tvar (fin_incl x)))
              (fun i => subst (τ i) (fun x : Fin n => tvar (fin_incl x)))
            = reqs (fun i => lift_sub 1 σ (inl i)) (fun i => lift_sub 1 τ (inl i))).
    apply (ap011 reqs); apply path_forall; intro i; exact (rename_as_subst _ _)^.
  Defined. (* data: a derivation, which later rules compose *)

  Definition rd_replace {k : nat} (φ : rform Sg k) {n : nat} (σ τ : Fin k -> term Sg n)
    : rderiv T (rand (reqs σ τ) (rsubst φ σ)) (rsubst φ τ).
  Proof.
    revert n σ τ.
    induction φ as [k | k s t | k P ts | k φ IHφ ψ IHψ | k φ IH]; intros n σ τ; cbn.
    - exact (rd_top _).
    - pose (e := fun u => rd_cut _ _ _ (rd_and_fst T _ (req (subst s σ) (subst t σ)))
                           (rd_eq_cong u σ τ)).
      exact (rd_trans (rd_trans (rd_sym (e s)) (rd_and_snd T _ _)) (e t)).
    - refine (rd_cut _ _ _ _ (rd_eq_pred T P (fun i => subst (ts i) σ) _)).
      refine (rd_and_intro T _ _ _ _ (rd_and_snd T _ _)).
      exact (rd_cut _ _ _ (rd_and_fst T _ _)
               (rd_rconj_intro (χ := reqs σ τ) _ (fun i => rd_eq_cong (ts i) σ τ))).
    - exact (rd_and_intro T _ _ _
               (rd_cut _ _ _ (rd_and_mono T (rd_refl _) (rd_and_fst T _ _)) (IHφ _ _ _))
               (rd_cut _ _ _ (rd_and_mono T (rd_refl _) (rd_and_snd T _ _)) (IHψ _ _ _))).
    - refine (rd_cut _ _ _ (rd_and_comm T _ _) (rd_cut _ _ _ (rd_frob T _ _) (rd_ex_mono T _))).
      exact (rd_cut _ _ _
               (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_shift_reqs σ τ))
                  (rd_and_fst T _ _))
               (IH _ _ _)).
  Defined. (* data: a derivation, which later rules compose *)

End Derived.

Example rd_rconj_intro_zero {Sg : FolSig} (T : RegTheory Sg) {n : nat} (χ : rform Sg n)
  (φs : Fin 0 -> rform Sg n) (h : forall i, rderiv T χ (φs i))
  : rd_rconj_intro T φs h = rd_top χ := idpath.

Example rd_rconj_proj_last {Sg : FolSig} (T : RegTheory Sg) {n : nat} (φs : Fin 1 -> rform Sg n)
  : rd_rconj_proj T φs (inr tt) = rd_and_snd T _ _ := idpath.

Example rd_sym_unfold {Sg : FolSig} (T : RegTheory Sg) {n : nat} {χ : rform Sg n}
  {s t : term Sg n} (d : rderiv T χ (req s t))
  : rd_sym T d = rd_cut _ _ _ d (rd_eq_sym T s t) := idpath.

Example rd_trans_unfold {Sg : FolSig} (T : RegTheory Sg) {n : nat} {χ : rform Sg n}
  {s t u : term Sg n} (d : rderiv T χ (req s t)) (e : rderiv T χ (req t u))
  : rd_trans T d e = rd_cut _ _ _ (rd_and_intro T _ _ _ d e) (rd_eq_trans T s t u) := idpath.

(** On a variable, congruence is the projection to its equation. *)
Example rd_eq_cong_var {Sg : FolSig} (T : RegTheory Sg) {k n : nat} (x : Fin k)
  (σ τ : Fin k -> term Sg n)
  : rd_eq_cong T (tvar x) σ τ = rd_rconj_proj T _ x := idpath.

Example rd_frob_inv_unfold {Sg : FolSig} (T : RegTheory Sg) {n : nat} (ψ : rform Sg (S n))
  (p : rform Sg n)
  : rd_frob_inv T ψ p
    = rd_ex_elim T _ (rand (rex ψ) p) (rd_and_mono T (rd_ex_unit T ψ) (rd_refl _)) := idpath.

(** The new component of the lifted equations is reflexivity at [x₀]. *)
Example rd_shift_reqs_last `{Funext} {Sg : FolSig} (T : RegTheory Sg) {k n : nat}
  (σ τ : Fin k -> term Sg n)
  : rd_and_r T _ _ _ (rd_shift_reqs T σ τ)
    = rd_and_r T _ _ _ (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_top _) (rd_eq_refl _)))
  := idpath.

(** Replacement in [⊤] is the rule for [⊤]. *)
Example rd_replace_top `{Funext} {Sg : FolSig} (T : RegTheory Sg) {k n : nat}
  (σ τ : Fin k -> term Sg n)
  : rd_replace T (rtop (n := k)) σ τ = rd_top _ := idpath.
