(** Σ₁-completeness of Q as stated (Fact 33), for every closed Σ₁
    formula, in both flavours of derivability. The source takes [⊢] for
    the intuitionistic and the classical system alike (p. 30:9), and
    proves Fact 33 by soundness in ℕ: from [ℕ ⊨ ∃ψ] a witness [n], and
    [Q ⊢ ¬ψ(n̄)], the other half of [ψ]'s [Δ₁] property, is refuted by
    soundness.

    In the intuitionistic flavour that proof goes through with no
    hypothesis: Q's axioms hold in ℕ ([nsat_q_axiom]), so Q's
    intuitionistic derivations do ([robinson_sound_intu]). [Δ₁] and
    [Σ₁] are Definition 23 with [⊢] intuitionistic ([delta1i],
    [sigma1i]), and Fact 33 holds for every closed [sigma1i] formula
    ([sigma1i_complete_closed]). A matrix [Δ₁] in that sense is [Δ₁]
    classically too ([delta1_of_delta1i]), and the classical
    derivation follows ([sigma1_complete_delta1i]).

    In the classical flavour Q's derivations reach ℕ only through the
    Gödel–Gentzen translation ([robinson_sound_ggn]), and truth of [ψ]
    in ℕ gives truth of [ggn ψ] for every [ψ] under excluded middle
    ([nat_stable_lem]), which is the classical soundness the source's
    proof uses. So Fact 33 holds for every closed [sigma1] formula
    under excluded middle ([sigma1_complete_lem]); without it,
    [Logic/SigmaCompleteness] asks the matrix to be stable.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, Definition 23, p. 30:10, and Fact 33, p. 30:12.

    Contents:
    1. Intuitionistic derivability from a theory
    2. Q is sound in ℕ, intuitionistically
    3. [Δ₁] and [Σ₁], intuitionistically
    4. Fact 33, intuitionistically
    5. Fact 33, classically, under excluded middle

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinBlocks List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiSound TarskiFull Robinson
  RobinsonModel RobinsonChurch SigmaCompleteness.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Intuitionistic derivability from a theory *)

(** Intuitionistically derivable from finitely many members of [T]. *)
Definition iprv (T : theory) (φ : form pa_sig 0) : HProp
  := Build_HProp (merely {Γ : list (form pa_sig 0)
                          & ((forall ψ, InList ψ Γ -> T ψ) * nd intu Γ φ)%type}).

Example iprv_robinson_refl : iprv robinson (q_axiom q_refl_ax)
  := tr ((q_axiom q_refl_ax :: nil);
         (fun ψ i => match i with
                     | inl p => tr (q_refl_ax; p)
                     | inr e => Empty_rec e
                     end,
          nd_ax (inlist_here _ nil))).

Lemma iprv_tprv (T : theory) {φ : form pa_sig 0} : iprv T φ -> tprv T φ.
Proof.
  apply Trunc_functor. intros [Γ [h d]]. exact (Γ; (h, nd_intu_clas d)).
Qed.

Lemma iprv_exI (T : theory) {φ : form pa_sig 1} (t : term pa_sig 0)
  : iprv T (finst φ t) -> iprv T (fex φ).
Proof.
  apply Trunc_functor. intros [Γ [h d]]. exact (Γ; (h, nd_exI t d)).
Qed.

Lemma iprv_fexs `{Funext} (T : theory) (k : nat) {n : nat} (ψ : form pa_sig (k + n))
  (τ : Fin n -> term pa_sig 0) (w : Fin k -> term pa_sig 0)
  : iprv T (fsubst ψ (fin_app k n w τ)) -> iprv T (fsubst (fexs k ψ) τ).
Proof.
  revert ψ w. induction k as [|k IH]; intros ψ w p.
  - exact p.
  - refine (IH (fex ψ) (fun i => w (inl i)) _). cbn [fsubst].
    refine (iprv_exI T (w (inr tt)) _). unfold finst. rewrite fsubst_fsubst.
    refine (transport (fun φ => iprv T φ) (fsubst_ext ψ _ _ _) p).
    intros [x | []]; cbn [lift_sub].
    + rewrite subst_rename. exact (subst_var _)^.
    + reflexivity.
Qed.

(** * 2. Q is sound in ℕ, intuitionistically *)

(** Each axiom of Q holds in ℕ, untranslated. *)
Lemma nsat_q_axiom (a : q_ax) (ρ : Fin 0 -> nat) : nsat (q_axiom a) ρ.
Proof.
  destruct a; cbn.
  - intro x. exact idpath.
  - intros x y p. exact p^.
  - intros x y z p q. exact (p @ q).
  - intros x y p. exact (ap S p).
  - intros w x y z p q. exact (ap011 nat_add p q).
  - intros w x y z p q. exact (ap011 nat_mul p q).
  - intros x y p. exact (ap nat_pred p).
  - intros x p. exact (transport (fun j => match j with 0 => Empty | S _ => Unit end) p tt).
  - intro x. exact idpath.
  - intros x y. exact idpath.
  - intro x. exact idpath.
  - intros x y. exact idpath.
  - intro x. destruct x as [|x].
    + exact (tr (inl idpath)).
    + exact (tr (inr (tr (x; idpath)))).
Qed.

Section Sound.

  Context `{Funext}.

  Lemma ishprop_nsat {m : nat} (φ : form pa_sig m) (ρ : Fin m -> nat) : IsHProp (nsat φ ρ).
  Proof.
    exact (ishprop_tsat nat_model (Build_HProp Empty) φ ρ).
  Qed.

  (** What Q derives intuitionistically holds in ℕ. *)
  Theorem robinson_sound_intu (φ : form pa_sig 0) (p : iprv robinson φ) (ρ : Fin 0 -> nat)
    : nsat φ ρ.
  Proof.
    pose proof (ishprop_nsat φ ρ). strip_truncations. destruct p as [Γ [hΓ d]].
    pose proof (inlist_merely_choice (fun ψ => {a : q_ax & q_axiom a = ψ}) Γ hΓ) as hc.
    strip_truncations.
    refine (tarski_sound_intu nat_model (Build_HProp Empty) (standard_texploding _ _ idmap)
              d ρ _).
    intros ψ i. destruct (hc ψ i) as [a q]. destruct q. exact (nsat_q_axiom a ρ).
  Qed.

  (** Q is consistent, intuitionistically. *)
  Corollary robinson_consistent_intu : iprv robinson fbot -> Empty.
  Proof.
    intro p. exact (robinson_sound_intu fbot p (fun i => Empty_rec i)).
  Qed.

End Sound.

(** * 3. [Δ₁] and [Σ₁], intuitionistically *)

(** Definition 23 with [⊢] intuitionistic: Q proves or refutes every
    closed instance. *)
Definition delta1i {n : nat} (φ : form pa_sig n) : Type
  := forall σ : Fin n -> term pa_sig 0,
       hor (iprv robinson (fsubst φ σ)) (iprv robinson (fneg (fsubst φ σ))).

Example delta1i_fbot : delta1i (n := 0) fbot
  := fun σ => tr (inr (tr (nil; (fun ψ i => Empty_rec i, nd_impI (nd_ax (inlist_here _ nil)))))).

(** Definition 23, the [Σ₁] half, with [⊢] intuitionistic. *)
Definition sigma1i {n : nat} (φ : form pa_sig n) : Type
  := {k : nat & {ψ : form pa_sig (k + n) & (delta1i ψ * (fexs k ψ = φ))%type}}.

Definition sigma1i_delta1i {n : nat} (φ : form pa_sig n) (h : delta1i φ) : sigma1i φ
  := (0; (φ; (h, idpath))).

Example sigma1i_fbot : sigma1i (n := 0) fbot := sigma1i_delta1i fbot delta1i_fbot.

(** Intuitionistic [Δ₁] is classical [Δ₁]. *)
Lemma delta1_of_delta1i {n : nat} (φ : form pa_sig n) (h : delta1i φ) : delta1 φ.
Proof.
  intro σ. pose proof (h σ) as hσ. strip_truncations. apply tr. destruct hσ as [p | p].
  - exact (inl (iprv_tprv _ p)).
  - exact (inr (iprv_tprv _ p)).
Qed.

Section Fact33.

  Context `{Funext}.

  (** * 4. Fact 33, intuitionistically *)

  (** Fact 33 for the intuitionistic flavour, with the [Σ₁] formula given
      by its matrix. *)
  Theorem sigma1i_complete (k : nat) (ψ : form pa_sig (k + 0)) (hd : delta1i ψ)
    (ρ : Fin 0 -> nat)
    : nsat (fexs k ψ) ρ -> iprv robinson (fexs k ψ).
  Proof.
    intro s. pose proof (nsat_fexs k ψ ρ s) as h. strip_truncations. destruct h as [w h].
    pose (σ := fin_app k 0 (fun i => num (w i)) tvar).
    rewrite <- (fsubst_var (fexs k ψ)).
    refine (iprv_fexs robinson k ψ tvar (fun i => num (w i)) _).
    pose proof (hd σ) as hq. strip_truncations. destruct hq as [q | q]; [exact q |].
    apply Empty_rec. refine (robinson_sound_intu _ q ρ _).
    apply (snd (nsat_fsubst _ σ ρ)).
    exact (transport (nsat ψ) (path_forall _ _ (fun x => (teval_fin_app_num k w ρ x)^)) h).
  Qed.

  (** Fact 33 as stated, intuitionistically: a closed [Σ₁] formula true
      in ℕ is derivable in Q. *)
  Corollary sigma1i_complete_closed (φ : form pa_sig 0) (h : sigma1i φ) (ρ : Fin 0 -> nat)
    : nsat φ ρ -> iprv robinson φ.
  Proof.
    destruct h as [k [ψ [hd e]]]. destruct e. exact (sigma1i_complete k ψ hd ρ).
  Qed.

  (** The classical derivation, for a matrix [Δ₁] intuitionistically. *)
  Corollary sigma1_complete_delta1i (φ : form pa_sig 0) (h : sigma1i φ) (ρ : Fin 0 -> nat)
    : nsat φ ρ -> tprv robinson φ.
  Proof.
    intro s. exact (iprv_tprv _ (sigma1i_complete_closed φ h ρ s)).
  Qed.

  (** * 5. Fact 33, classically, under excluded middle *)

  Context `{ExcludedMiddle}.

  (** Every formula's truth in ℕ is stable. *)
  Lemma nat_stable_lem {m : nat} (φ : form pa_sig m) : nat_stable φ.
  Proof.
    intros ρ s. exact (snd (tsat_ggn nat_model (Build_HProp Empty) idmap φ ρ) s).
  Qed.

  (** Fact 33 as stated, classically: a closed [Σ₁] formula true in ℕ
      is derivable in Q. *)
  Theorem sigma1_complete_lem (φ : form pa_sig 0) (h : sigma1 φ) (ρ : Fin 0 -> nat)
    : nsat φ ρ -> tprv robinson φ.
  Proof.
    destruct h as [k [ψ [hd e]]].
    exact (sigma1_complete_stable φ k ψ hd (nat_stable_lem ψ) e ρ).
  Qed.

End Fact33.
