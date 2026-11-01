(** Peano arithmetic, as Robinson's [Q] with the induction schema, is
    consistent: Gentzen's theorem, by cut elimination in [PA_ω]. An
    instance of induction, [A(0) → ∀x.(A(x) → A(Sx)) → ∀x.A(x)] under
    a closing substitution, is derived without cuts. For each numeral
    [m] the inductive iterate [⊢ A(m̄), ¬A(0), ∃x.(A(x) ∧ ¬A(Sx))]
    comes by induction on [m] at the finite height [ind_ht r m]
    ([pw_ind_iterate]): the step takes the witness [m] for the
    existential and pairs the previous iterate with excluded middle
    for [A(m+1)]. The ω-rule over all [m] gives [∀x.A(x)] at height
    [ω], and three disjunction rules the instance ([pw_induction]). The
    parameters of the schema are closed by further ω-rules
    ([pw_nalls_cnf]), every axiom of [PA] is derivable in [PA_ω]
    ([pw_peano_axiom]), and [pw_theory_consistent] of [Logic/PAOmegaQ]
    gives [peano_consistent_pw].

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 3.5: Definition
    21, the induction schema, p. 36; Definition 22, the inductive
    iterate, Definition 23, its use for the ω-rule, and Definition 24,
    the inductive chain, pp. 36-37; Examples 16-18, pp. 37-38, and the
    height bound [α + 4m + 1] and Theorem 17 ([PA_Consistent]), p. 38.
    Their ω-rule ranges over closed terms, so an iterate at the
    numeral [m] is moved to a term of value [m] by a cut with
    [LEM_term]; here the ω-rule ranges over numerals and no cut is
    needed. Their iterate is built through the chain [C(m)] of
    negated steps, one per number, because their sequents are single
    formulas; here a sequent is a list holding the existential
    [∃x.(A(x) ∧ ¬A(Sx))] once, and each step instantiates it at a new
    witness.

    Contents:
    1. The inductive iterate in [PA_ω]
    2. The induction schema and Peano arithmetic
    3. Consistency

    Layer: Logic.
    Dependencies: Syntax, NaturalDeduction, TarskiSound, TarskiOpen,
    Robinson, RobinsonLeibniz, CantorNormalForm, CantorArith, ArithNnf,
    PAOmega, PAOmegaLem, PAOmegaRules, PAOmegaQ; TypeTheory Binding,
    Substitution; Hierarchy Fin, List; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiSound TarskiOpen.
From Quince.Logic Require Import Robinson RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorArith ArithNnf PAOmega.
From Quince.Logic Require Import PAOmegaLem PAOmegaRules PAOmegaQ.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The inductive iterate in [PA_ω] *)

(** The height of the iterate at [m], for a formula of rank [r]. *)
Fixpoint ind_ht (r m : nat) : nat
  := match m with
     | 0 => r + r
     | S m => S (S (ind_ht r m))
     end.

Example ind_ht_two : ind_ht 1 2 = 6 := idpath.

Lemma ind_ht_ge (r m : nat) : r + r <= ind_ht r m.
Proof.
  induction m as [|m IH]; [exact (leq_refl _)|exact (leq_succ_r (leq_succ_r IH))].
Qed.

Lemma fin_ht_succ (h : nat) : fin_ht (S h) = cnf_fin h.
Proof.
  induction h as [|h IH]; [reflexivity|].
  change (cnf_succ (fin_ht (S h)) = cnf_fin (S h)); rewrite IH.
  unfold cnf_succ; rewrite cnf_add_fin, nat_add_zero_r; reflexivity.
Qed.

Lemma fin_ht_lt_omega (h : nat) : cnf_lt (fin_ht h) cnf_omega.
Proof.
  destruct h as [|h]; [reflexivity|rewrite fin_ht_succ; reflexivity].
Qed.

(** [ω + 4], the height of an instance of induction. *)
Definition ind_top : cnf := cnf_succ (cnf_succ (cnf_succ (cnf_succ cnf_omega))).

Example ind_top_omega : cnf_lt cnf_omega ind_top := idpath.

Section Iterate.

  Context `{Funext}.

  (** [⊢ A(m̄), ¬A(0), ∃x.(A(x) ∧ ¬A'(x))], where [A'(k̄)] is
      [A(k+1)]: the step is the witness [m] with the previous iterate
      and excluded middle for [A(m+1)]. *)
  Lemma pw_ind_iterate (A A' : nform 1) (hA : forall m, ninst A' m = ninst A (S m))
    (Δ : list (nform 0)) (m : nat)
    : pw 0 (fin_ht (ind_ht (nrank A) m))
        (ninst A m :: nneg (ninst A 0) :: nneg (nall (nor (nneg A) A')) :: Δ).
  Proof.
    induction m as [|m IH].
    - change (pw 0 (fin_ht (nrank A + nrank A))
                (ninst A 0 :: nneg (ninst A 0) :: nneg (nall (nor (nneg A) A')) :: Δ)).
      rewrite <- (nrank_ninst A 0); refine (pw_ax (ninst A 0) _ _);
        [exact (inl idpath)|exact (inr (inl idpath))].
    - refine (pw_ex (Γ := _ :: _ :: _ :: _) (nneg (nor (nneg A) A')) m
                (fin_ht (S (ind_ht (nrank A) m))) (inr (inr (inl idpath))) (cnf_lt_succ _) _).
      rewrite ninst_nneg.
      refine (pw_and (Γ := _ :: _) (nneg (ninst (nneg A) m)) (nneg (ninst A' m))
                (fin_ht (ind_ht (nrank A) m)) (fin_ht (ind_ht (nrank A) m)) (inl idpath)
                (cnf_lt_succ _) _ (cnf_lt_succ _) _).
      + rewrite ninst_nneg, nneg_nneg.
        refine (pw_weaken IH _).
        intros B [p|j]; [exact (inl p)|exact (inr (inr (inr j)))].
      + rewrite hA.
        refine (pw_up (leq_refl 0) (ind_ht_ge _ m) _).
        rewrite <- (nrank_ninst A (S m)); refine (pw_ax (ninst A (S m)) _ _);
          [exact (inr (inr (inl idpath)))|exact (inl idpath)].
  Qed.

  (** [¬A(0) ∨ (¬∀x.(¬A(x) ∨ A'(x)) ∨ ∀x.A(x))], by the ω-rule over
      the iterates. *)
  Lemma pw_induction (A A' : nform 1) (hA : forall m, ninst A' m = ninst A (S m))
    (Δ : list (nform 0))
    : pw 0 ind_top (nor (nneg (ninst A 0)) (nor (nneg (nall (nor (nneg A) A'))) (nall A)) :: Δ).
  Proof.
    refine (pw_orl (Γ := _ :: _) _ _ _ (inl idpath) (cnf_lt_succ _) _).
    refine (pw_orr (Γ := _ :: _ :: _) _ _ _ (inr (inl idpath)) (cnf_lt_succ _) _).
    refine (pw_orl (Γ := _ :: _ :: _ :: _) _ _ _ (inl idpath) (cnf_lt_succ _) _).
    refine (pw_orr (Γ := _ :: _ :: _ :: _ :: _) _ _ _ (inr (inl idpath)) (cnf_lt_succ _) _).
    refine (pw_all (Γ := _ :: _ :: _ :: _ :: _ :: _) A (fun m => fin_ht (ind_ht (nrank A) m))
              (inl idpath) (fun m => fin_ht_lt_omega _) _).
    intro m; refine (pw_weaken (pw_ind_iterate A A' hA Δ m) _).
    intros B [p|[p|[p|j]]].
    - exact (inl p).
    - exact (inr (inr (inr (inr (inl p))))).
    - exact (inr (inr (inl p))).
    - exact (inr (inr (inr (inr (inr (inr j)))))).
  Qed.

End Iterate.

(** The ω-rule [n] times over a derivation at any height. *)
Fixpoint nalls_ht (n : nat) (α : cnf) : cnf
  := match n with
     | 0 => α
     | S n => nalls_ht n (cnf_succ α)
     end.

Example nalls_ht_one : nalls_ht 1 cnf_omega = cnf_succ cnf_omega := idpath.

Section Closure.

  Context `{Funext}.

  Lemma pw_nalls_cnf {ρ n : nat} (B : nform n) (Δ : list (nform 0)) (α : cnf)
    : (forall σ : Fin n -> term pa_sig 0, pw ρ α (nsubst B σ :: Δ))
      -> pw ρ (nalls_ht n α) (nalls n B :: Δ).
  Proof.
    revert B α; induction n as [|n IH]; intros B α F.
    - exact (transport (fun X => pw ρ _ (X :: Δ)) (nsubst_var B) (F tvar)).
    - refine (IH (nall B) (cnf_succ α) _); intro σ.
      refine (pw_all (Γ := _ :: Δ) (nsubst B (lift_sub 1 σ)) (fun _ => α) (inl idpath)
                (fun _ => cnf_lt_succ _) _).
      intro k.
      refine (pw_weaken (transport (fun X => pw ρ _ (X :: Δ)) (nsubst_nsubst _ _ _)^ (F _))
                (seq_incl_cons _ (seq_incl_tl _ _))).
  Qed.

End Closure.

(** * 2. The induction schema and Peano arithmetic *)

(** The induction variable, the last bound, replaced by its successor. *)
Definition succ_sub {n : nat} : Fin (S n) -> term pa_sig (S n)
  := fun i => match i with
              | inl j => tvar (inl j : Fin (S n))
              | inr _ => tsucc v0
              end.

Example succ_sub_var0 : succ_sub (n := 0) var0 = tsucc v0 := idpath.

(** [φ(0) → ∀x.(φ(x) → φ(Sx)) → ∀x.φ(x)], with the other free
    variables of [φ] as parameters. *)
Definition pa_ind {n : nat} (φ : form pa_sig (S n)) : form pa_sig n
  := fimp (fsubst φ (inst_sub tzero)) (fimp (fall (fimp φ (fsubst φ succ_sub))) (fall φ)).

Example pa_ind_concl (φ : form pa_sig 1)
  : {ψ : form pa_sig 0 & {χ : form pa_sig 0 & pa_ind φ = fimp ψ (fimp χ (fall φ))}}
  := (_; (_; idpath)).

(** [PA]: the axioms of [Q] and the universal closure of every
    instance of induction. *)
Definition peano : theory
  := fun φ => hor (robinson φ)
       (hexists (fun nψ : {n : nat & form pa_sig (S n)} => fall_close nψ.1 (pa_ind nψ.2) = φ)).

Example peano_ind (φ : form pa_sig 1) : peano (pa_ind φ)
  := tr (inr (tr ((0; φ); idpath))).

(** * 3. Consistency *)

Section Peano.

  Context `{Funext}.

  Lemma ntr_fall_close (n : nat) (ψ : form pa_sig n) : ntr (fall_close n ψ) = nalls n (ntr ψ).
  Proof.
    revert ψ; induction n as [|n IH]; intro ψ; [reflexivity|exact (IH (fall ψ))].
  Qed.

  (** An instance of induction under a closing substitution: [A(0)]
      and [A'(k̄)] are the instances [ninst A 0] and [ninst A (S k)] of
      the translated formula [A] up to paths. *)
  Lemma pw_pa_ind {n : nat} (φ : form pa_sig (S n)) (σ : Fin n -> term pa_sig 0)
    (Δ : list (nform 0))
    : pw 0 ind_top (nsubst (ntr (pa_ind φ)) σ :: Δ).
  Proof.
    rewrite <- ntr_fsubst.
    change (pw 0 ind_top
              (nor (nneg (ntr (fsubst (fsubst φ (inst_sub tzero)) σ)))
                 (nor (nneg (nall (nor (nneg (ntr (fsubst φ (lift_sub 1 σ))))
                                     (ntr (fsubst (fsubst φ succ_sub) (lift_sub 1 σ))))))
                    (nall (ntr (fsubst φ (lift_sub 1 σ))))) :: Δ)).
    assert (h0 : ntr (fsubst (fsubst φ (inst_sub tzero)) σ)
                 = ninst (ntr (fsubst φ (lift_sub 1 σ))) 0).
    { unfold ninst; rewrite !ntr_fsubst, !nsubst_nsubst; apply nsubst_ext;
        intros [j|[]]; cbn.
      - exact (subst_lift_inst σ tzero j)^.
      - exact (subst_tzero σ). }
    assert (hA : forall m, ninst (ntr (fsubst (fsubst φ succ_sub) (lift_sub 1 σ))) m
                           = ninst (ntr (fsubst φ (lift_sub 1 σ))) (S m)).
    { intro m; unfold ninst; rewrite !ntr_fsubst, !nsubst_nsubst; apply nsubst_ext;
        intros [j|[]]; cbn.
      - exact (subst_lift_inst σ (num m) j @ (subst_lift_inst σ (tsucc (num m)) j)^).
      - reflexivity. }
    rewrite h0; exact (pw_induction _ _ hA Δ).
  Qed.

  (** Every axiom of [PA] is derivable in [PA_ω]: those of [Q] at a
      finite height, an instance of induction at [ω + 4 + n] for [n]
      parameters. *)
  Lemma pw_peano_axiom (φ : form pa_sig 0) : peano φ -> merely (pw_derivable (ntr φ)).
  Proof.
    intro r; strip_truncations; destruct r as [r|r]; strip_truncations.
    - destruct r as [a p]; destruct p.
      destruct (pw_q_axiom a nil) as [h d]; exact (tr (0; (fin_ht h; d))).
    - destruct r as [[n ψ] p]; destruct p; cbn.
      rewrite ntr_fall_close.
      exact (tr (0; (nalls_ht n ind_top; pw_nalls_cnf _ nil _ (fun σ => pw_pa_ind ψ σ nil)))).
  Qed.

  (** Gentzen's theorem: Peano arithmetic is consistent. *)
  Theorem peano_consistent_pw : tprv peano fbot -> Empty.
  Proof.
    exact (pw_theory_consistent peano pw_peano_axiom).
  Qed.

End Peano.
