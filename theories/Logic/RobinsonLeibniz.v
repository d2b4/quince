(** Equals for equals in Q, and closed terms evaluated. From a context
    containing Q's axioms, equal terms substituted into a term give
    equal terms ([qd_term_cong]), and into a formula give formulas
    each implying the other ([qd_fsubst_imp], [qd_finst]). Q adds and
    multiplies numerals ([qd_num_plus], [qd_num_mult]), proves every
    closed term equal to the numeral of its value in ℕ
    ([qd_teval_closed]), and refutes an equation between distinct
    numerals ([qd_num_neq]). So Q proves or refutes every equation
    between closed terms, and an equation is a [Δ₁] formula
    ([delta1_feq]); [Δ₁] formulas are closed under [¬], [∧], [∨] and
    [→] ([delta1_fneg] to [delta1_fimp]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, proof of Lemma 32, p. 30:12, whose [Δ₁] half
    reasons in Q about terms and bounded quantifiers.

    Contents:
    1. Weakening and shifting
    2. Equals for equals
    3. Numerals and closed terms
    4. Closed equations decided
    5. [Δ₁] formulas closed under the connectives

    Layer: Logic.
    Dependencies: Logic RobinsonOpen, RobinsonChurch, RobinsonModel,
    Robinson, TarskiModel, Syntax, NaturalDeduction; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiModel Robinson
  RobinsonModel RobinsonChurch RobinsonOpen.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** The value in ℕ of a closed term. *)
Definition tval (t : term pa_sig 0) : nat
  := teval nat_model (Build_HProp Empty) t (fun x => Empty_rec x).

Example tval_two_times_three : tval (tmult (num 2) (tplus (num 1) (num 2))) = 6 := idpath.

Section Leibniz.

  Context `{Funext}.

  (** * 1. Weakening and shifting *)

  Definition ndw {n : nat} {Γ : list (form pa_sig n)} {φ : form pa_sig n}
    (ψ : form pa_sig n) (d : nd clas Γ φ) : nd clas (ψ :: Γ) φ
    := nd_weaken clas d (ψ :: Γ) (fun χ i => inr i).

  Example ndw_weaken {n : nat} (Γ : list (form pa_sig n)) (φ : form pa_sig n)
    (d : nd clas Γ φ) : ndw fbot d = nd_weaken clas d (fbot :: Γ) (fun χ i => inr i)
    := idpath.

  Lemma nd_shift_feq {n : nat} {Γ : list (form pa_sig n)} {a b : term pa_sig n}
    (d : nd clas Γ (feq a b))
    : nd clas (ctx_shift Γ) (feq (rename a fin_incl) (rename b fin_incl)).
  Proof.
    pose proof (nd_subst clas d (fun x => tvar (fin_incl x))) as e.
    rewrite fsubst_feq, <- !rename_as_subst in e. exact e.
  Qed.

  (** The four shapes of a term of [pa_sig]. *)
  Lemma top_zero_eta {n : nat} (f : Fin 0 -> term pa_sig n)
    : top (Sg := term_sig pa_sig) pa_zero f = tzero.
  Proof.
    unfold tzero. apply ap. apply path_forall. intros [].
  Qed.

  Lemma top_succ_eta {n : nat} (f : Fin 1 -> term pa_sig n)
    : top (Sg := term_sig pa_sig) pa_succ f = tsucc (f (inr tt)).
  Proof.
    unfold tsucc. apply ap. apply path_forall. intros [[] | []]. reflexivity.
  Qed.

  Lemma top_plus_eta {n : nat} (f : Fin 2 -> term pa_sig n)
    : top (Sg := term_sig pa_sig) pa_plus f = tplus (f (inl (inr tt))) (f (inr tt)).
  Proof.
    unfold tplus. apply ap. apply path_forall. intros [[[] | []] | []]; reflexivity.
  Qed.

  Lemma top_mult_eta {n : nat} (f : Fin 2 -> term pa_sig n)
    : top (Sg := term_sig pa_sig) pa_mult f = tmult (f (inl (inr tt))) (f (inr tt)).
  Proof.
    unfold tmult. apply ap. apply path_forall. intros [[[] | []] | []]; reflexivity.
  Qed.

  (** * 2. Equals for equals *)

  Lemma qd_term_cong {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    {m : nat} (t : term pa_sig m) (σ τ : Fin m -> term pa_sig n)
    (h : forall x, nd clas Γ (feq (σ x) (τ x)))
    : nd clas Γ (feq (subst t σ) (subst t τ)).
  Proof.
    induction t as [m x | m c ts IH].
    - exact (h x).
    - destruct c; cbn.
      + rewrite !top_zero_eta. exact (qd_refl hQ _).
      + rewrite !top_succ_eta. exact (qd_succ_cong hQ (IH _ σ τ h)).
      + rewrite !top_plus_eta. exact (qd_plus_cong hQ (IH _ σ τ h) (IH _ σ τ h)).
      + rewrite !top_mult_eta. exact (qd_mult_cong hQ (IH _ σ τ h) (IH _ σ τ h)).
  Qed.

  Lemma fatom_eq_eta {n : nat} (f : Fin 2 -> term pa_sig n)
    : fatom (Sg := pa_sig) pa_eq f = feq (f (inl (inr tt))) (f (inr tt)).
  Proof.
    unfold feq. apply ap. apply path_forall. intros [[[] | []] | []]; reflexivity.
  Qed.

  (** Substitutions of equal terms give formulas each implying the
      other; only one direction is stated, the other being the same
      with the substitutions exchanged. *)
  Theorem qd_fsubst_imp {m : nat} (φ : form pa_sig m)
    : forall {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
        (σ τ : Fin m -> term pa_sig n) (h : forall x, nd clas Γ (feq (σ x) (τ x))),
      nd clas Γ (fimp (fsubst φ σ) (fsubst φ τ)).
  Proof.
    induction φ as [m | m P ts | m φ1 IH1 φ2 IH2 | m φ1 IH1 φ2 IH2 | m φ1 IH1 φ2 IH2
                   | m φ IH | m φ IH];
      intros n Γ hQ σ τ h; cbn [fsubst].
    - exact (nd_impI (nd_ax (inlist_here _ _))).
    - destruct P. rewrite !fatom_eq_eta. apply nd_impI.
      pose (hQ' := qin_cons (feq (subst (ts (inl (inr tt))) σ) (subst (ts (inr tt)) σ)) hQ).
      refine (qd_trans hQ' (qd_trans hQ' (qd_sym hQ' _) (nd_ax (inlist_here _ _))) _);
        apply ndw, (qd_term_cong hQ); exact h.
    - apply nd_impI, nd_impI.
      refine (nd_impE (ndw _ (ndw _ (IH2 _ _ hQ σ τ h))) _).
      refine (nd_impE (nd_ax (inlist_there _ (inlist_here _ _))) _).
      refine (nd_impE (ndw _ (ndw _ (IH1 _ _ hQ τ σ (fun x => qd_sym hQ (h x))))) _).
      exact (nd_ax (inlist_here _ _)).
    - apply nd_impI, nd_andI.
      + exact (nd_impE (ndw _ (IH1 _ _ hQ σ τ h)) (nd_andE1 (nd_ax (inlist_here _ _)))).
      + exact (nd_impE (ndw _ (IH2 _ _ hQ σ τ h)) (nd_andE2 (nd_ax (inlist_here _ _)))).
    - apply nd_impI. refine (nd_orE (nd_ax (inlist_here _ _)) _ _).
      + exact (nd_orI1 (nd_impE (ndw _ (ndw _ (IH1 _ _ hQ σ τ h))) (nd_ax (inlist_here _ _)))).
      + exact (nd_orI2 (nd_impE (ndw _ (ndw _ (IH2 _ _ hQ σ τ h))) (nd_ax (inlist_here _ _)))).
    - apply nd_impI, nd_allI.
      pose (hQ' := qin_shift (qin_cons (fall (fsubst φ (lift_sub 1 σ))) hQ)).
      refine (nd_impE (IH _ _ hQ' (lift_sub 1 σ) (lift_sub 1 τ) _) _).
      + intros [x | []].
        * exact (nd_shift_feq (ndw _ (h x))).
        * exact (qd_refl hQ' _).
      + refine (transport (nd clas _) (finst_lift_fshift _) _).
        exact (nd_allE (tvar var0) (nd_ax (inlist_here _ _))).
    - apply nd_impI. refine (nd_exE (nd_ax (inlist_here _ _)) _).
      pose (hQ' := qin_cons (fsubst φ (lift_sub 1 σ))
                     (qin_shift (qin_cons (fex (fsubst φ (lift_sub 1 σ))) hQ))).
      refine (nd_exI (tvar var0) _).
      refine (transport (nd clas _) (finst_lift_fshift _)^ _).
      refine (nd_impE (IH _ _ hQ' (lift_sub 1 σ) (lift_sub 1 τ) _) (nd_ax (inlist_here _ _))).
      intros [x | []].
      + exact (ndw _ (nd_shift_feq (ndw _ (h x)))).
      + exact (qd_refl hQ' _).
  Qed.

  (** Equals instantiated for the innermost variable. *)
  Corollary qd_finst {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    (φ : form pa_sig (S n)) {s t : term pa_sig n}
    : nd clas Γ (feq s t) -> nd clas Γ (finst φ s) -> nd clas Γ (finst φ t).
  Proof.
    intro e. apply nd_impE. apply (qd_fsubst_imp φ hQ). intros [x | []].
    - exact (qd_refl hQ _).
    - exact e.
  Qed.

  (** * 3. Numerals and closed terms *)

  Context {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ).

  Lemma qd_num_plus (a b : nat) : nd clas Γ (feq (tplus (num a) (num b)) (num (a + b))).
  Proof.
    induction a as [|a IH].
    - exact (qd_plus_zero hQ _).
    - exact (qd_trans hQ (qd_plus_succ hQ _ _) (qd_succ_cong hQ IH)).
  Qed.

  Lemma qd_num_mult (a b : nat) : nd clas Γ (feq (tmult (num a) (num b)) (num (a * b))).
  Proof.
    induction a as [|a IH].
    - exact (qd_mult_zero hQ _).
    - refine (qd_trans hQ (qd_mult_succ hQ _ _) _).
      exact (qd_trans hQ (qd_plus_cong hQ (qd_refl hQ _) IH) (qd_num_plus _ _)).
  Qed.

  (** A term with numerals for its variables is equal to the numeral
      of its value. *)
  Lemma qd_teval {m : nat} (t : term pa_sig m) (ρ : Fin m -> nat)
    : nd clas Γ (feq (subst t (fun x => num (ρ x)))
                     (num (teval nat_model (Build_HProp Empty) t ρ))).
  Proof.
    induction t as [m x | m c ts IH].
    - exact (qd_refl hQ _).
    - destruct c; cbn.
      + rewrite top_zero_eta. exact (qd_refl hQ _).
      + rewrite top_succ_eta. exact (qd_succ_cong hQ (IH _ ρ)).
      + rewrite top_plus_eta.
        exact (qd_trans hQ (qd_plus_cong hQ (IH _ ρ) (IH _ ρ)) (qd_num_plus _ _)).
      + rewrite top_mult_eta.
        exact (qd_trans hQ (qd_mult_cong hQ (IH _ ρ) (IH _ ρ)) (qd_num_mult _ _)).
  Qed.

  Lemma subst_closed (t : term pa_sig 0) (σ : Fin 0 -> term pa_sig n)
    : subst t σ = subst t (fun x => num (Empty_rec x)).
  Proof.
    apply subst_ext. intros [].
  Qed.

  Lemma qd_num_neq (a b : nat) (ne : a <> b)
    : nd clas Γ (fneg (feq (num a) (num b))).
  Proof.
    revert b ne. induction a as [|a IH]; intros [|b] ne.
    - exact (Empty_rec (ne idpath)).
    - apply nd_impI.
      refine (nd_impE (qd_succ_zero (qin_cons _ hQ) (num b)) _).
      exact (qd_sym (qin_cons _ hQ) (nd_ax (inlist_here _ _))).
    - exact (qd_succ_zero hQ (num a)).
    - apply nd_impI. refine (nd_impE (ndw _ (IH b (fun e => ne (ap S e)))) _).
      exact (qd_succ_inj (qin_cons _ hQ) (nd_ax (inlist_here _ _))).
  Qed.

End Leibniz.

(** * 4. Closed equations decided *)

Section Closed.

  Context `{Funext}.

  (** A closed term, at any scope, is equal to the numeral of its value. *)
  Lemma qd_teval_closed {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    (t : term pa_sig 0) : nd clas Γ (feq (subst t (fun x => Empty_rec x)) (num (tval t))).
  Proof.
    rewrite subst_closed. exact (qd_teval hQ t _).
  Qed.

  Lemma subst_empty (t : term pa_sig 0) : subst t (fun x => Empty_rec x) = t.
  Proof.
    refine (_ @ subst_var t). apply subst_ext. intros [].
  Qed.

  (** Q proves or refutes an equation between closed terms. *)
  Lemma q_decide_feq (s t : term pa_sig 0)
    : tprv robinson (feq s t) + tprv robinson (fneg (feq s t)).
  Proof.
    pose proof (qd_teval_closed (qin_qctx 0) s) as ds.
    pose proof (qd_teval_closed (qin_qctx 0) t) as dt.
    rewrite subst_empty in ds, dt.
    destruct (dec_paths (tval s) (tval t)) as [e | ne].
    - left. apply tprv_of_nd. rewrite e in ds.
      exact (qd_trans (qin_qctx 0) ds (qd_sym (qin_qctx 0) dt)).
    - right. apply tprv_of_nd. apply nd_impI.
      pose (hQ := qin_cons (feq s t) (qin_qctx 0)).
      refine (nd_impE (ndw _ (qd_num_neq (qin_qctx 0) _ _ ne)) _).
      refine (qd_trans hQ (qd_sym hQ (ndw _ ds)) _).
      exact (qd_trans hQ (nd_ax (inlist_here _ _)) (ndw _ dt)).
  Qed.

  (** An equation is a [Δ₁] formula. *)
  Theorem delta1_feq {n : nat} (s t : term pa_sig n) : delta1 (feq s t).
  Proof.
    intro σ. rewrite fsubst_feq. apply tr. exact (q_decide_feq _ _).
  Qed.

  (** * 5. [Δ₁] formulas closed under the connectives *)

  Lemma tprv_nil1 {A C : form pa_sig 0} (d : nd clas (A :: nil) C)
    : tprv robinson A -> tprv robinson C.
  Proof.
    exact (tprv_mp robinson (tprv_nil robinson (nd_impI d))).
  Qed.

  Lemma tprv_nil2 {A B C : form pa_sig 0} (d : nd clas (B :: A :: nil) C)
    : tprv robinson A -> tprv robinson B -> tprv robinson C.
  Proof.
    intros a b. exact (tprv_mp robinson (tprv_mp robinson
                         (tprv_nil robinson (nd_impI (nd_impI d))) a) b).
  Qed.

  Local Notation h0 := (inlist_here _ _).
  Local Notation h1 := (inlist_there _ (inlist_here _ _)).
  Local Notation h2 := (inlist_there _ (inlist_there _ (inlist_here _ _))).
  Local Notation h3 := (inlist_there _ (inlist_there _ (inlist_there _ (inlist_here _ _)))).

  Lemma delta1_fneg {n : nat} (φ : form pa_sig n) (h : delta1 φ) : delta1 (fneg φ).
  Proof.
    intro σ. pose proof (h σ) as c. strip_truncations. apply tr. destruct c as [a | a].
    - right. refine (tprv_nil1 _ a). apply nd_impI. exact (nd_impE (nd_ax h0) (nd_ax h1)).
    - left. exact a.
  Qed.

  Lemma delta1_fand {n : nat} (φ ψ : form pa_sig n) (hφ : delta1 φ) (hψ : delta1 ψ)
    : delta1 (fand φ ψ).
  Proof.
    intro σ. pose proof (hφ σ) as c. pose proof (hψ σ) as c'. strip_truncations.
    apply tr. destruct c as [a | a].
    - destruct c' as [b | b].
      + left. exact (tprv_nil2 (nd_andI (nd_ax h1) (nd_ax h0)) a b).
      + right. refine (tprv_nil1 _ b). apply nd_impI.
        exact (nd_impE (nd_ax h1) (nd_andE2 (nd_ax h0))).
    - right. refine (tprv_nil1 _ a). apply nd_impI.
      exact (nd_impE (nd_ax h1) (nd_andE1 (nd_ax h0))).
  Qed.

  Lemma delta1_forr {n : nat} (φ ψ : form pa_sig n) (hφ : delta1 φ) (hψ : delta1 ψ)
    : delta1 (forr φ ψ).
  Proof.
    intro σ. pose proof (hφ σ) as c. pose proof (hψ σ) as c'. strip_truncations.
    apply tr. destruct c as [a | a].
    - left. exact (tprv_nil1 (nd_orI1 (nd_ax h0)) a).
    - destruct c' as [b | b].
      + left. exact (tprv_nil1 (nd_orI2 (nd_ax h0)) b).
      + right. refine (tprv_nil2 _ a b). apply nd_impI.
        refine (nd_orE (nd_ax h0) _ _).
        * exact (nd_impE (nd_ax h3) (nd_ax h0)).
        * exact (nd_impE (nd_ax h2) (nd_ax h0)).
  Qed.

  Lemma delta1_fimp {n : nat} (φ ψ : form pa_sig n) (hφ : delta1 φ) (hψ : delta1 ψ)
    : delta1 (fimp φ ψ).
  Proof.
    intro σ. pose proof (hφ σ) as c. pose proof (hψ σ) as c'. strip_truncations.
    apply tr. destruct c' as [b | b].
    - left. exact (tprv_nil1 (nd_impI (nd_ax h1)) b).
    - destruct c as [a | a].
      + right. refine (tprv_nil2 _ a b). apply nd_impI.
        exact (nd_impE (nd_ax h1) (nd_impE (nd_ax h0) (nd_ax h2))).
      + left. refine (tprv_nil1 _ a). apply nd_impI, nd_botE.
        exact (nd_impE (nd_ax h1) (nd_ax h0)).
  Qed.

End Closed.
