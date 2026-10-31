(** Σ₁-completeness of Q for stable matrices (Fact 33). A closed
    formula [∃ … ∃ ψ] with [ψ] a [Δ₁] formula is derivable in Q when
    it holds in ℕ, provided [ψ]'s truth in ℕ is stable: whenever [ψ]
    holds, so does its Gödel–Gentzen translation [ggn ψ]
    ([sigma1_complete]). Every positive formula, built from [⊥], atoms,
    [∧], [∨] and [∃], is stable ([nat_stable_positive]).

    The source's proof takes witnesses in ℕ, and refutes [Q ⊢ ¬ψ(n̄)] by
    soundness. Here Q's derivations are classical and reach ℕ only
    through [ggn] ([robinson_sound_ggn]), and constructively [ψ] need
    not imply [ggn ψ] in ℕ; that is the stability hypothesis. The
    witnesses are taken one quantifier at a time, so Lemma 32 is not
    used.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, Fact 33, p. 30:12.

    Contents:
    1. Substitution in the standard model
    2. Stable formulas
    3. Witnesses for a block of existential quantifiers
    4. Fact 33

    Layer: Logic.
    Dependencies: Logic RobinsonChurch, RobinsonModel, Robinson,
    TarskiFull, TarskiModel, TarskiSound, KripkeModel, NegativeFragment,
    NaturalDeduction, Syntax; TypeTheory Binding, Substitution;
    Hierarchy FinSets, FinSnoc, FinBlocks; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction KripkeModel TarskiModel
  TarskiSound TarskiFull NegativeFragment Robinson RobinsonModel RobinsonChurch.

Local Open Scope nat_scope.

(** Truth in ℕ, with [⊥] read as [Empty]. *)
Definition nsat {m : nat} (φ : form pa_sig m) (ρ : Fin m -> nat) : Type
  := tsat nat_model (Build_HProp Empty) φ ρ.

Example nsat_feq : nsat (m := 0) (feq (num 2) (tplus (num 1) (num 1))) (fun i => Empty_rec i)
  := idpath.

(** Truth in ℕ implies the truth of the Gödel–Gentzen translation. *)
Definition nat_stable {m : nat} (φ : form pa_sig m) : Type
  := forall ρ, nsat φ ρ -> nsat (ggn φ) ρ.

(** Built from [⊥], atoms, [∧], [∨] and [∃]. *)
Fixpoint fpositive {m : nat} (φ : form pa_sig m) : Type
  := match φ with
     | fbot _ => Unit
     | fatom _ _ _ => Unit
     | fand _ φ ψ => fpositive φ * fpositive ψ
     | forr _ φ ψ => fpositive φ * fpositive ψ
     | fex _ φ => fpositive φ
     | _ => Empty
     end.

Example fpositive_ex_eq : fpositive (fex (n := 0) (forr (feq v0 tzero) fbot)) := (tt, tt).

Example nat_stable_bot : nat_stable (m := 0) fbot := fun _ s => s.

Section Sigma.

  Context `{Funext}.

  (** * 1. Substitution in the standard model *)

  Lemma nsat_fsubst {l m : nat} (φ : form pa_sig l) (σ : Fin l -> term pa_sig m)
    (ρ : Fin m -> nat)
    : nsat (fsubst φ σ) ρ <-> nsat φ (fun x => teval nat_model (Build_HProp Empty) (σ x) ρ).
  Proof.
    pose (ex := standard_texploding nat_model (Build_HProp Empty) idmap).
    unfold nsat. refine (iff_compose (tsat_kforce _ _ ex (fsubst φ σ) ρ) _).
    refine (iff_compose (kforce_fsubst (tarski_kripke nat_model (Build_HProp Empty)) φ σ tt ρ) _).
    exact (iff_inverse (tsat_kforce _ _ ex φ _)).
  Qed.

  (** * 2. Stable formulas *)

  Theorem nat_stable_positive {m : nat} (φ : form pa_sig m) (h : fpositive φ) : nat_stable φ.
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros ρ s; cbn in h |- *.
    - exact s.
    - intro k. exact (k s).
    - destruct h.
    - exact (IHφ (fst h) ρ (fst s), IHψ (snd h) ρ (snd s)).
    - intros [nφ nψ]. strip_truncations. destruct s as [s | s].
      + exact (nφ (IHφ (fst h) ρ s)).
      + exact (nψ (IHψ (snd h) ρ s)).
    - destruct h.
    - intro k. strip_truncations. destruct s as [d s]. exact (k d (IH h _ s)).
  Qed.

  (** * 3. Witnesses for a block of existential quantifiers *)

  (** The innermost quantifier binds the last variable, so a block of
      [k] witnesses comes first in [fin_app]. *)
  Lemma nsat_fexs (k : nat) {n : nat} (ψ : form pa_sig (k + n)) (ρ : Fin n -> nat)
    : nsat (fexs k ψ) ρ -> merely {w : Fin k -> nat & nsat ψ (fin_app k n w ρ)}.
  Proof.
    revert ψ. induction k as [|k IH]; intros ψ s.
    - exact (tr ((fun i => Empty_rec i); s)).
    - pose proof (IH (fex ψ) s) as h. strip_truncations. destruct h as [w h].
      strip_truncations. destruct h as [d h].
      apply tr. exists (fin_snoc w d). exact h.
  Qed.

  Lemma tprv_exI (T : theory) {φ : form pa_sig 1} (t : term pa_sig 0)
    : tprv T (finst φ t) -> tprv T (fex φ).
  Proof.
    exact (tprv_rule1 T (fun Γ => nd_exI t)).
  Qed.

  Lemma tprv_fexs (T : theory) (k : nat) {n : nat} (ψ : form pa_sig (k + n))
    (τ : Fin n -> term pa_sig 0) (w : Fin k -> term pa_sig 0)
    : tprv T (fsubst ψ (fin_app k n w τ)) -> tprv T (fsubst (fexs k ψ) τ).
  Proof.
    revert ψ w. induction k as [|k IH]; intros ψ w p.
    - exact p.
    - refine (IH (fex ψ) (fun i => w (inl i)) _). cbn [fsubst].
      refine (tprv_exI T (w (inr tt)) _). unfold finst. rewrite fsubst_fsubst.
      refine (transport (fun φ => tprv T φ) (fsubst_ext ψ _ _ _) p).
      intros [x | []]; cbn [lift_sub].
      + rewrite subst_rename. exact (subst_var _)^.
      + reflexivity.
  Qed.

  (** Numerals for the witnesses denote the witnesses. *)
  Lemma teval_fin_app_num (k : nat) (w : Fin k -> nat) (ρ : Fin 0 -> nat) (x : Fin (k + 0))
    : teval nat_model (Build_HProp Empty) (fin_app k 0 (fun i => num (w i)) tvar x) ρ
      = fin_app k 0 w ρ x.
  Proof.
    induction k as [|k IH].
    - destruct x.
    - destruct x as [x | []].
      + exact (IH (fun i => w (inl i)) x).
      + exact (teval_num _ _ _).
  Qed.

  (** * 4. Fact 33 *)

  (** Fact 33, for a [Σ₁] formula given by its [Δ₁] matrix [ψ], whose
      truth in ℕ is stable. *)
  Theorem sigma1_complete (k : nat) (ψ : form pa_sig (k + 0)) (hd : delta1 ψ)
    (hs : nat_stable ψ) (ρ : Fin 0 -> nat)
    : nsat (fexs k ψ) ρ -> tprv robinson (fexs k ψ).
  Proof.
    intro s. pose proof (nsat_fexs k ψ ρ s) as h. strip_truncations. destruct h as [w h].
    pose (σ := fin_app k 0 (fun i => num (w i)) tvar).
    rewrite <- (fsubst_var (fexs k ψ)).
    refine (tprv_fexs robinson k ψ tvar (fun i => num (w i)) _).
    pose proof (hd σ) as hq. strip_truncations. destruct hq as [q | q]; [exact q |].
    apply Empty_rec. pose proof (robinson_sound_ggn _ q ρ) as r. strip_truncations.
    refine (r _). change (nsat (ggn (fsubst ψ σ)) ρ). rewrite ggn_fsubst.
    apply (snd (nsat_fsubst _ σ ρ)). apply hs.
    refine (transport (nsat ψ) (path_forall _ _ (fun x => (teval_fin_app_num k w ρ x)^)) h).
  Qed.

  (** Fact 33 for a [Σ₁] formula and a stable matrix. *)
  Corollary sigma1_complete_stable (φ : form pa_sig 0) (k : nat) (ψ : form pa_sig (k + 0))
    (hd : delta1 ψ) (hs : nat_stable ψ) (e : fexs k ψ = φ) (ρ : Fin 0 -> nat)
    : nsat φ ρ -> tprv robinson φ.
  Proof.
    destruct e. exact (sigma1_complete k ψ hd hs ρ).
  Qed.

  (** Fact 33 for a [Σ₁] formula with a positive matrix. *)
  Corollary sigma1_complete_positive (k : nat) (ψ : form pa_sig (k + 0)) (hd : delta1 ψ)
    (hp : fpositive ψ) (ρ : Fin 0 -> nat)
    : nsat (fexs k ψ) ρ -> tprv robinson (fexs k ψ).
  Proof.
    exact (sigma1_complete k ψ hd (nat_stable_positive ψ hp) ρ).
  Qed.

End Sigma.
