(** Bounded quantifiers in Q. From [n̄ = x + k], Q derives that [x] is
    one of the numerals [0̄, …, n̄], by cases on [x] ([qd_bound_l]);
    from [n̄ = k + y] it derives the same of [y], by cases on [k]
    ([qd_bound_r]), since Q does not know addition commutative. So an
    existential bounded by a term in either form, over a [Δ₁] formula,
    is [Δ₁] ([delta1_fbex_l], [delta1_fbex_r]): a closed instance is
    decided by the finitely many instances below the bound's value.
    [Δ₁] is stable under substitution ([delta1_fsubst]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, proof of Lemma 32, p. 30:12, whose [ψ(z)] bounds
    one variable by [∃k. z ≡ x ⊕ k] and the other by [∃k. z ≡ k ⊕ y],
    and which leaves the decidability of bounded quantifiers in Q to
    the reader.

    Contents:
    1. Closed derivations at every scope
    2. Bounds as case distinctions
    3. A finite search
    4. Bounded existentials [Δ₁]

    Layer: Logic.
    Dependencies: Logic RobinsonLeibniz, RobinsonOpen, RobinsonChurch,
    Robinson, Syntax, NaturalDeduction, ContextIncl, TarskiSound; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List, ListLength; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction ContextIncl TarskiSound Robinson
  RobinsonChurch RobinsonOpen RobinsonLeibniz.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** A term shifted under two binders. *)
Definition tsh2 {n : nat} (t : term pa_sig n) : term pa_sig (S (S n))
  := rename t (fun x => fin_incl (fin_incl x)).

(** [∃x. (∃k. t = x + k) ∧ χ(x)]. *)
Definition fbex_l {n : nat} (t : term pa_sig n) (χ : form pa_sig (S n)) : form pa_sig n
  := fex (fand (fex (feq (tsh2 t) (tplus v1 v0))) χ).

(** [∃y. (∃k. t = k + y) ∧ χ(y)]. *)
Definition fbex_r {n : nat} (t : term pa_sig n) (χ : form pa_sig (S n)) : form pa_sig n
  := fex (fand (fex (feq (tsh2 t) (tplus v0 v1))) χ).

Example tsh2_var : tsh2 (n := 1) v0 = tvar (fin_incl (fin_incl var0)) := idpath.

Example fbex_l_bot : fbex_l (n := 1) v0 fbot
  = fex (fand (fex (feq (tvar (fin_incl (fin_incl var0))) (tplus v1 v0))) fbot)
  := idpath.

Example fbex_r_bot : fbex_r (n := 1) v0 fbot
  = fex (fand (fex (feq (tvar (fin_incl (fin_incl var0))) (tplus v0 v1))) fbot)
  := idpath.

Section Bounded.

  Context `{Funext}.

  (** * 1. Closed derivations at every scope *)

  Lemma rename_num (k : nat) {m n : nat} (ρ : Fin m -> Fin n)
    : rename (num k) ρ = num k.
  Proof.
    rewrite rename_as_subst. exact (subst_num k _).
  Qed.

  Lemma rename_tplus {m n : nat} (s t : term pa_sig m) (ρ : Fin m -> Fin n)
    : rename (tplus s t) ρ = tplus (rename s ρ) (rename t ρ).
  Proof.
    rewrite !rename_as_subst. exact (subst_tplus _ _ _).
  Qed.

  (** A derivation in Q, merely from its axioms. *)
  Lemma nd_of_tprv {φ : form pa_sig 0} (d : tprv robinson φ)
    : merely (nd clas (qctx 0) φ).
  Proof.
    strip_truncations. destruct d as [A [hA d]].
    assert (hi : merely (ctx_incl A (qctx 0))).
    { clear d. induction A as [|ψ A IH].
      - exact (tr (fun χ i => Empty_rec i)).
      - pose proof (hA ψ (inlist_here _ _)) as hψ.
        pose proof (IH (fun χ i => hA χ (inlist_there _ i))) as hA'.
        strip_truncations. destruct hψ as [a e]. apply tr.
        intros χ [j | j].
        + destruct j, e.
          exact (transport (fun φ => InList φ (qctx 0)) (fclose_closed _)
                   (inlist_map _ _ _ (q_axs_in a))).
        + exact (hA' χ j). }
    strip_truncations. exact (tr (nd_weaken clas d _ hi)).
  Qed.

  (** A closed derivation from Q's axioms, at any scope. *)
  Definition qd_closed {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    {φ : form pa_sig 0} (d : nd clas (qctx 0) φ) : nd clas Γ (fclose φ)
    := nd_weaken clas (transport (fun Δ => nd clas Δ (fclose φ)) (qctx_subst _)
                         (nd_subst clas d (fun x => Empty_rec x))) Γ hQ.

  Example qd_closed_qctx {φ : form pa_sig 0} (d : nd clas (qctx 0) φ)
    : qd_closed (qin_qctx 1) d
      = nd_weaken clas (transport (fun Δ => nd clas Δ (fclose φ)) (qctx_subst _)
                          (nd_subst clas d (fun x => Empty_rec x))) _ (ctx_incl_refl _)
    := idpath.

  (** * 2. Bounds as case distinctions *)

  Definition nd_shift {n : nat} {Γ : list (form pa_sig n)} {φ : form pa_sig n}
    (d : nd clas Γ φ) : nd clas (ctx_shift Γ) (fshift φ)
    := nd_subst clas d (fun x => tvar (fin_incl x)).

  Example nd_shift_bot {n : nat} {Γ : list (form pa_sig n)} (d : nd clas Γ fbot)
    : nd_shift d = nd_subst clas d (fun x => tvar (fin_incl x)) := idpath.

  (** A hypothesis [y = ī ⇒ C], shifted. *)
  Lemma nd_shift_case {n : nat} {Γ : list (form pa_sig n)} {y : term pa_sig n}
    {C : form pa_sig n} {i : nat} (d : nd clas Γ (fimp (feq y (num i)) C))
    : nd clas (ctx_shift Γ) (fimp (feq (rename y fin_incl) (num i)) (fshift C)).
  Proof.
    pose proof (nd_shift d) as e. unfold fshift in e. cbn [fsubst] in e.
    rewrite fsubst_feq, subst_num, <- rename_as_subst in e. exact e.
  Qed.

  (** [n̄ = t + y] with [t = 0] gives [y = n̄]. *)
  Lemma qd_bound_zero {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    {N : nat} {k y : term pa_sig n}
    (ek : nd clas Γ (feq k tzero)) (e : nd clas Γ (feq (num N) (tplus k y)))
    : nd clas Γ (feq y (num N)).
  Proof.
    apply (qd_sym hQ). refine (qd_trans hQ e _).
    exact (qd_trans hQ (qd_plus_cong hQ ek (qd_refl hQ y)) (qd_plus_zero hQ y)).
  Qed.

  (** An equation, weakened and shifted under the binder of a case. *)
  Lemma nd_shift_eq_plus {n : nat} {Γ : list (form pa_sig n)} (φ : form pa_sig n)
    (ψ : form pa_sig (S n))
    {N : nat} {k y : term pa_sig n} (e : nd clas Γ (feq (num N) (tplus k y)))
    : nd clas (ψ :: ctx_shift (φ :: Γ))
        (feq (num N) (tplus (rename k fin_incl) (rename y fin_incl))).
  Proof.
    pose proof (nd_shift_feq (ndw φ e)) as e'.
    rewrite rename_num, rename_tplus in e'. exact (ndw _ e').
  Qed.

  Lemma qd_bound_r (N : nat) : forall {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
      (k y : term pa_sig n) (C : form pa_sig n),
    nd clas Γ (feq (num N) (tplus k y)) ->
    (forall i, i <= N -> nd clas Γ (fimp (feq y (num i)) C)) -> nd clas Γ C.
  Proof.
    induction N as [|M IH]; intros n Γ hQ k y C e h;
      refine (nd_orE (qd_cases hQ k) _ _).
    1,3: pose (hQ1 := qin_cons (feq k tzero) hQ);
      refine (nd_impE (ndw _ (h _ (leq_refl _))) _);
      exact (qd_bound_zero hQ1 (nd_ax (inlist_here _ _)) (ndw _ e)).
    all: refine (nd_exE (nd_ax (inlist_here _ _)) _);
      pose (hQ3 := qin_cons (feq (rename k fin_incl) (tsucc v0))
                     (qin_shift (qin_cons (fex (feq (rename k fin_incl) (tsucc v0))) hQ)));
      pose proof (qd_trans hQ3 (nd_shift_eq_plus _ _ e)
                    (qd_trans hQ3 (qd_plus_cong hQ3 (nd_ax (inlist_here _ _)) (qd_refl hQ3 _))
                       (qd_plus_succ hQ3 _ _))) as e4.
    - exact (nd_botE (nd_impE (qd_succ_zero hQ3 _) (qd_sym hQ3 e4))).
    - refine (IH _ _ hQ3 v0 (rename y fin_incl) (fshift C) (qd_succ_inj hQ3 e4) _).
      intros i l. exact (ndw _ (nd_shift_case (ndw _ (h i (leq_succ_r l))))).
  Qed.

  Lemma qd_bound_l (N : nat) : forall {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
      (x k : term pa_sig n) (C : form pa_sig n),
    nd clas Γ (feq (num N) (tplus x k)) ->
    (forall i, i <= N -> nd clas Γ (fimp (feq x (num i)) C)) -> nd clas Γ C.
  Proof.
    induction N as [|M IH]; intros n Γ hQ x k C e h;
      refine (nd_orE (qd_cases hQ x) _ _).
    1,3: exact (nd_impE (ndw _ (h 0 (leq_zero_l _))) (nd_ax (inlist_here _ _))).
    all: refine (nd_exE (nd_ax (inlist_here _ _)) _);
      pose (hQ3 := qin_cons (feq (rename x fin_incl) (tsucc v0))
                     (qin_shift (qin_cons (fex (feq (rename x fin_incl) (tsucc v0))) hQ)));
      pose proof (qd_trans hQ3 (nd_shift_eq_plus _ _ e)
                    (qd_trans hQ3 (qd_plus_cong hQ3 (nd_ax (inlist_here _ _)) (qd_refl hQ3 _))
                       (qd_plus_succ hQ3 _ _))) as e4.
    - exact (nd_botE (nd_impE (qd_succ_zero hQ3 _) (qd_sym hQ3 e4))).
    - refine (IH _ _ hQ3 v0 (rename k fin_incl) (fshift C) (qd_succ_inj hQ3 e4) _).
      intros i l. apply nd_impI. pose (hQ4 := qin_cons (feq v0 (num i)) hQ3).
      refine (nd_impE (ndw _ (ndw _ (nd_shift_case (ndw _ (h i.+1 (leq_succ l)))))) _).
      exact (qd_trans hQ4 (nd_ax (inlist_there _ (inlist_here _ _)))
               (qd_succ_cong hQ4 (nd_ax (inlist_here _ _)))).
  Qed.

  (** * 3. A finite search *)

  Lemma hor_bounded_search {P Q : nat -> Type} (N : nat)
    (h : forall i, i <= N -> hor (P i) (Q i))
    : hor {i : nat & ((i <= N) * P i)%type} (forall i, i <= N -> Q i).
  Proof.
    induction N as [|M IH].
    - pose proof (h 0 (leq_refl 0)) as c. strip_truncations. apply tr.
      destruct c as [p | q].
      + left. exact (0; (leq_refl 0, p)).
      + right. intros i l. exact (transport Q (path_zero_leq_zero_r i l)^ q).
    - pose proof (IH (fun i l => h i (leq_succ_r l))) as c.
      pose proof (h M.+1 (leq_refl _)) as c'. strip_truncations. apply tr.
      destruct c as [[i [l p]] | q].
      + left. exact (i; (leq_succ_r l, p)).
      + destruct c' as [p | q'].
        * left. exact (M.+1; (leq_refl _, p)).
        * right. intros i l. destruct (leq_succ_dichotomy l) as [e | l'].
          -- exact (transport Q e^ q').
          -- exact (q i l').
  Qed.

  (** * 4. Bounded existentials [Δ₁] *)

  Lemma delta1_fsubst {m n : nat} (φ : form pa_sig m) (τ : Fin m -> term pa_sig n)
    (h : delta1 φ) : delta1 (fsubst φ τ).
  Proof.
    intro σ. rewrite fsubst_fsubst. exact (h _).
  Qed.

  Lemma subst_tsh2 {m n : nat} (t : term pa_sig m) (σ : Fin m -> term pa_sig n)
    : subst (tsh2 t) (lift_sub 1 (lift_sub 1 σ)) = tsh2 (subst t σ).
  Proof.
    unfold tsh2. rewrite subst_rename, rename_subst. apply subst_ext. intro x.
    exact (rename_rename _ _ _).
  Qed.

  Lemma fsubst_fbex_l {m n : nat} (t : term pa_sig m) (χ : form pa_sig (S m))
    (σ : Fin m -> term pa_sig n)
    : fsubst (fbex_l t χ) σ = fbex_l (subst t σ) (fsubst χ (lift_sub 1 σ)).
  Proof.
    unfold fbex_l. cbn [fsubst]. rewrite fsubst_feq, subst_tplus, subst_tsh2.
    reflexivity.
  Qed.

  Lemma fsubst_fbex_r {m n : nat} (t : term pa_sig m) (χ : form pa_sig (S m))
    (σ : Fin m -> term pa_sig n)
    : fsubst (fbex_r t χ) σ = fbex_r (subst t σ) (fsubst χ (lift_sub 1 σ)).
  Proof.
    unfold fbex_r. cbn [fsubst]. rewrite fsubst_feq, subst_tplus, subst_tsh2.
    reflexivity.
  Qed.

  (** Closed terms at any scope. *)
  Lemma tsh2_closed (t : term pa_sig 0) : tsh2 t = subst t (fun x => Empty_rec x).
  Proof.
    unfold tsh2. rewrite rename_as_subst. apply subst_ext. intros [].
  Qed.

  Lemma subst_close {m n : nat} (t : term pa_sig 0) (τ : Fin m -> term pa_sig n)
    : subst (subst t (fun x => Empty_rec x)) τ = subst t (fun x => Empty_rec x).
  Proof.
    rewrite subst_subst. apply subst_ext. intros [].
  Qed.

  Lemma finst_closed (χ : form pa_sig 1) (t : term pa_sig 0) {n : nat}
    : fclose (n := n) (finst χ t) = fsubst χ (fun _ => subst t (fun x => Empty_rec x)).
  Proof.
    unfold fclose, finst. rewrite fsubst_fsubst. apply fsubst_ext. intros [[] | []].
    reflexivity.
  Qed.

  (** A closed instance of a [Δ₁] formula, decided by derivations. *)
  Lemma delta1_decide_inst {n : nat} {χ : form pa_sig (S n)} (h : delta1 χ)
    (σ : Fin n -> term pa_sig 0) (t : term pa_sig 0)
    : hor (nd clas (qctx 0) (finst (fsubst χ (lift_sub 1 σ)) t))
          (nd clas (qctx 0) (fneg (finst (fsubst χ (lift_sub 1 σ)) t))).
  Proof.
    pose proof (h (fun v => match v with inl w => σ w | inr _ => t end)) as c.
    assert (e : finst (fsubst χ (lift_sub 1 σ)) t
                = fsubst χ (fun v => match v with inl w => σ w | inr _ => t end)).
    { unfold finst. rewrite fsubst_fsubst. apply fsubst_ext. intros [w | []].
      - cbn. rewrite subst_rename. refine (_ @ subst_var _). apply subst_ext. intros [].
      - reflexivity. }
    rewrite e. strip_truncations. destruct c as [a | a].
    - exact (Trunc_functor (-1) inl (nd_of_tprv a)).
    - exact (Trunc_functor (-1) inr (nd_of_tprv a)).
  Qed.

  Local Notation h0 := (inlist_here _ _).
  Local Notation h2 := (inlist_there _ (inlist_there _ (inlist_here _ _))).

  Theorem delta1_fbex_l {n : nat} (t : term pa_sig n) (χ : form pa_sig (S n))
    (h : delta1 χ) : delta1 (fbex_l t χ).
  Proof.
    intro σ. rewrite fsubst_fbex_l.
    pose proof (hor_bounded_search (tval (subst t σ))
                  (fun i _ => delta1_decide_inst h σ (num i))) as c.
    strip_truncations. apply tr. unfold fbex_l.
    generalize dependent (fsubst χ (lift_sub 1 σ)). generalize (subst t σ).
    intros T X c. destruct c as [[i [l d]] | r].
    - left. apply tprv_of_nd. refine (nd_exI (num i) _).
      unfold finst at 1. cbn [fsubst].
      rewrite fsubst_feq, subst_tplus, tsh2_closed, subst_close.
      refine (nd_andI (nd_exI (num (tval T - i)) _) d).
      unfold finst. rewrite fsubst_feq, subst_tplus, subst_close.
      cbn [subst lift_sub inst_sub v0 v1 var0 var1 fin_incl].
      rewrite rename_num, subst_num.
      refine (qd_trans (qin_qctx 0) (qd_teval_closed (qin_qctx 0) T) (qd_sym (qin_qctx 0) _)).
      refine (transport (fun k => nd clas _ (feq _ (num k))) (nat_add_sub_r_cancel l) _).
      exact (qd_num_plus (qin_qctx 0) _ _).
    - right. apply tprv_of_nd. apply nd_impI.
      refine (nd_exE (nd_ax h0) _). refine (nd_exE (nd_andE1 (nd_ax h0)) _).
      pose (hQ2 := qin_cons (feq (tsh2 T) (tplus v1 v0))
                     (qin_shift (qin_cons (fand (fex (feq (tsh2 T) (tplus v1 v0))) X)
                        (qin_shift (qin_cons (fbex_l T X) (qin_qctx 0)))))).
      refine (qd_bound_l (tval T) hQ2 v1 v0 _ _ _).
      { refine (qd_trans hQ2 (qd_sym hQ2 (qd_teval_closed hQ2 T)) _).
        exact (transport (fun s => nd clas _ (feq s _)) (tsh2_closed T) (nd_ax h0)). }
      intros i l. apply nd_impI. pose (hQ3 := qin_cons (feq v1 (num i)) hQ2).
      pose proof ((qd_closed hQ3 (r i l)) : nd clas _ (fneg (fclose (finst X (num i)))))
        as dr.
      rewrite finst_closed, subst_num in dr. refine (nd_impE dr _).
      refine (nd_impE (qd_fsubst_imp X hQ3 (fun x => tvar (fin_incl x)) (fun _ => num i) _) _).
      + intros [[] | []]. exact (nd_ax h0).
      + exact (nd_andE2 (nd_ax h2)).
  Qed.

  Theorem delta1_fbex_r {n : nat} (t : term pa_sig n) (χ : form pa_sig (S n))
    (h : delta1 χ) : delta1 (fbex_r t χ).
  Proof.
    intro σ. rewrite fsubst_fbex_r.
    pose proof (hor_bounded_search (tval (subst t σ))
                  (fun i _ => delta1_decide_inst h σ (num i))) as c.
    strip_truncations. apply tr. unfold fbex_r.
    generalize dependent (fsubst χ (lift_sub 1 σ)). generalize (subst t σ).
    intros T X c. destruct c as [[i [l d]] | r].
    - left. apply tprv_of_nd. refine (nd_exI (num i) _).
      unfold finst at 1. cbn [fsubst].
      rewrite fsubst_feq, subst_tplus, tsh2_closed, subst_close.
      refine (nd_andI (nd_exI (num (tval T - i)) _) d).
      unfold finst. rewrite fsubst_feq, subst_tplus, subst_close.
      cbn [subst lift_sub inst_sub v0 v1 var0 var1 fin_incl].
      rewrite rename_num, subst_num.
      refine (qd_trans (qin_qctx 0) (qd_teval_closed (qin_qctx 0) T) (qd_sym (qin_qctx 0) _)).
      refine (transport (fun k => nd clas _ (feq _ (num k))) (nat_add_sub_l_cancel l) _).
      exact (qd_num_plus (qin_qctx 0) _ _).
    - right. apply tprv_of_nd. apply nd_impI.
      refine (nd_exE (nd_ax h0) _). refine (nd_exE (nd_andE1 (nd_ax h0)) _).
      pose (hQ2 := qin_cons (feq (tsh2 T) (tplus v0 v1))
                     (qin_shift (qin_cons (fand (fex (feq (tsh2 T) (tplus v0 v1))) X)
                        (qin_shift (qin_cons (fbex_r T X) (qin_qctx 0)))))).
      refine (qd_bound_r (tval T) hQ2 v0 v1 _ _ _).
      { refine (qd_trans hQ2 (qd_sym hQ2 (qd_teval_closed hQ2 T)) _).
        exact (transport (fun s => nd clas _ (feq s _)) (tsh2_closed T) (nd_ax h0)). }
      intros i l. apply nd_impI. pose (hQ3 := qin_cons (feq v1 (num i)) hQ2).
      pose proof ((qd_closed hQ3 (r i l)) : nd clas _ (fneg (fclose (finst X (num i)))))
        as dr.
      rewrite finst_closed, subst_num in dr. refine (nd_impE dr _).
      refine (nd_impE (qd_fsubst_imp X hQ3 (fun x => tvar (fin_incl x)) (fun _ => num i) _) _).
      + intros [[] | []]. exact (nd_ax h0).
      + exact (nd_andE2 (nd_ax h2)).
  Qed.

End Bounded.
