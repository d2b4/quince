(** Lemma 32 of Kirst and Peters: every [Σ₁] formula is equivalent in
    Q to a single existential over a [Δ₁] formula ([sigma1_fex]),
    closed formulas giving derivations in Q ([tprv_sigma1_fex]).
    Equivalence in Q ([qequiv]) is derivability of both implications
    from Q's axioms at the formula's scope; [∃] and a prefix of them
    preserve it ([qequiv_fex], [qequiv_fexs]), so the innermost two
    quantifiers of a prefix are merged ([qequiv_fmerge]) until one is
    left ([sigma1_prefix]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, Lemma 32 and its proof, p. 30:12.

    Contents:
    1. Equivalence in Q
    2. Lemma 32

    Layer: Logic.
    Dependencies: Logic RobinsonMerge, RobinsonBounded, RobinsonOpen,
    RobinsonChurch, Robinson, NdNegation, Syntax, NaturalDeduction;
    TypeTheory Binding, Substitution; Hierarchy FinSets, List; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction NdNegation Robinson
  RobinsonChurch RobinsonOpen RobinsonBounded RobinsonMerge.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Equivalence in Q *)

(** [Q ⊢ φ ↔ ψ], at the scope of [φ] and [ψ]. *)
Definition qequiv {n : nat} (φ ψ : form pa_sig n) : Type
  := (nd clas (qctx n) (fimp φ ψ) * nd clas (qctx n) (fimp ψ φ))%type.

Example qequiv_bot
  : qequiv (n := 0) fbot fbot
    = (nd clas (qctx 0) (fimp fbot fbot) * nd clas (qctx 0) (fimp fbot fbot))%type
  := idpath.

Section Prefix.

  Context `{Funext}.

  Local Notation h0 := (inlist_here _ _).

  Definition qequiv_refl {n : nat} (φ : form pa_sig n) : qequiv φ φ
    := (nd_impI (nd_ax h0), nd_impI (nd_ax h0)).

  Definition qequiv_trans {n : nat} {φ ψ χ : form pa_sig n}
    (e : qequiv φ ψ) (e' : qequiv ψ χ) : qequiv φ χ
    := (nd_comp clas (fst e) (fst e'), nd_comp clas (snd e') (snd e)).

  (** [∃] is monotone under Q's derivations. *)
  Lemma qd_fex_mono {n : nat} {A B : form pa_sig (S n)}
    (d : nd clas (qctx (S n)) (fimp A B))
    : nd clas (qctx n) (fimp (fex A) (fex B)).
  Proof.
    apply nd_impI. refine (nd_exE (nd_ax h0) _).
    pose (hQ := qin_cons A (qin_shift (qin_cons (fex A) (qin_qctx n)))).
    refine (nd_exI (tvar var0) _).
    refine (transport (nd clas _) (finst_lift_fshift _)^ _).
    exact (nd_impE (nd_weaken clas d _ hQ) (nd_ax h0)).
  Qed.

  Definition qequiv_fex {n : nat} {A B : form pa_sig (S n)} (e : qequiv A B)
    : qequiv (fex A) (fex B)
    := (qd_fex_mono (fst e), qd_fex_mono (snd e)).

  Fixpoint qequiv_fexs (k : nat) {n : nat} {A B : form pa_sig (k + n)}
    : qequiv A B -> qequiv (fexs k A) (fexs k B)
    := match k return forall A B : form pa_sig (k + n), qequiv A B ->
                        qequiv (fexs k A) (fexs k B) with
       | 0 => fun A B e => e
       | S k => fun A B e => qequiv_fexs k (qequiv_fex e)
       end A B.

  Definition qequiv_fmerge {n : nat} (φ : form pa_sig (S (S n)))
    : qequiv (fex (fex φ)) (fex (fmerge φ))
    := (qd_fmerge_fwd φ, qd_fmerge_bwd φ).

  (** * 2. Lemma 32 *)

  (** A prefix of [k + 1] quantifiers over a [Δ₁] formula, merged into one. *)
  Theorem sigma1_prefix (k : nat)
    : forall {n : nat} (φ : form pa_sig (S k + n)), delta1 φ ->
      {ψ : form pa_sig (S n) & (delta1 ψ * qequiv (fexs (S k) φ) (fex ψ))%type}.
  Proof.
    induction k as [|k IH]; intros n φ h.
    - exact (φ; (h, qequiv_refl _)).
    - destruct (IH n (fmerge φ) (delta1_fmerge φ h)) as [ψ [hψ e]].
      exact (ψ; (hψ, qequiv_trans (qequiv_fexs k (qequiv_fmerge φ)) e)).
  Qed.

  (** Lemma 32. *)
  Theorem sigma1_fex {n : nat} (φ : form pa_sig n) (h : sigma1 φ)
    : {ψ : form pa_sig (S n) & (delta1 ψ * qequiv φ (fex ψ))%type}.
  Proof.
    destruct h as [[|k] [χ [hχ e]]]; destruct e.
    - refine (fshift χ; (delta1_fsubst _ _ hχ, _)). split; apply nd_impI.
      + refine (nd_exI tzero _). rewrite finst_fshift. exact (nd_ax h0).
      + exact (nd_exE (nd_ax h0) (nd_ax h0)).
    - exact (sigma1_prefix k χ hχ).
  Qed.

  (** Lemma 32 for closed formulas, in Q. *)
  Corollary tprv_sigma1_fex (φ : form pa_sig 0) (h : sigma1 φ)
    : {ψ : form pa_sig 1 & (delta1 ψ * (tprv robinson (fimp φ (fex ψ))
                                       * tprv robinson (fimp (fex ψ) φ)))%type}.
  Proof.
    destruct (sigma1_fex φ h) as [ψ [hψ [d d']]].
    exact (ψ; (hψ, (tprv_of_nd d, tprv_of_nd d'))).
  Qed.

End Prefix.
