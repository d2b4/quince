(** Q's order against a numeral. [fle a b] is [∃d. b = a + d]. For
    every term [z], Q derives [z ≤ n̄] or [n̄ ≤ z] ([qd_fle_total]), by
    induction on [n] and cases on [z]. A bound [a + b ≤ n̄] on a sum is
    a case distinction over numerals [a = ī], [b = j̄] with [i, j ≤ n]
    ([qd_fle_sum_cases]), from the bounds of [RobinsonBounded]. [fle]
    respects Q's equality ([qd_fle_cong]). These are the order facts
    of the refinement in the proof of Fact 34.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, proof of Fact 34, pp. 30:12-30:13, which uses
    that Q derives [y ⊕ k ≤ y' ⊕ k'] or [y' ⊕ k' ≤ y ⊕ k] and leaves
    the derivation to the reader.

    Contents:
    1. The order formula
    2. Totality against a numeral
    3. A bounded sum as a case distinction

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, Robinson, RobinsonOpen,
    RobinsonLeibniz, RobinsonBounded, RobinsonMerge; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonOpen RobinsonLeibniz
  RobinsonBounded RobinsonMerge.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The order formula *)

(** [a ≤ b], as [∃d. b = a + d]. *)
Definition fle {n : nat} (a b : term pa_sig n) : form pa_sig n
  := fex (feq (rename b fin_incl) (tplus (rename a fin_incl) v0)).

Example fle_zero : fle (n := 1) v0 tzero = fex (feq (rename tzero fin_incl) (tplus (rename v0 fin_incl) v0))
  := idpath.

Section Order.

  Context `{Funext}.

  Lemma fsubst_fle {m n : nat} (a b : term pa_sig m) (σ : Fin m -> term pa_sig n)
    : fsubst (fle a b) σ = fle (subst a σ) (subst b σ).
  Proof.
    unfold fle. cbn [fsubst]. rewrite fsubst_feq, subst_tplus, !subst_rename, !rename_subst.
    reflexivity.
  Qed.

  Lemma fshift_fle {n : nat} (a b : term pa_sig n)
    : fshift (fle a b) = fle (rename a fin_incl) (rename b fin_incl).
  Proof.
    unfold fshift. rewrite fsubst_fle, !rename_as_subst. reflexivity.
  Qed.

  (** [b = a + d] gives [a ≤ b]. *)
  Lemma qd_fle_intro {n : nat} {Γ : list (form pa_sig n)} (a b d : term pa_sig n)
    (e : nd clas Γ (feq b (tplus a d))) : nd clas Γ (fle a b).
  Proof.
    refine (nd_exI d _). unfold finst. rewrite fsubst_feq, subst_tplus, !subst_rename_inst. exact e.
  Qed.

  Lemma qd_fle_cong {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ) {a a' b b' : term pa_sig n}
    (ea : nd clas Γ (feq a a')) (eb : nd clas Γ (feq b b')) (h : nd clas Γ (fle a b))
    : nd clas Γ (fle a' b').
  Proof.
    refine (nd_exE h _). rewrite fshift_fle.
    match goal with |- nd clas (?A :: ?G) _ =>
      assert (hQ1 : qin (A :: G)) by exact (qin_cons A (qin_shift hQ));
      pose proof (nd_ax (inlist_here A G) : nd clas (A :: G) A) as e
    end.
    apply (qd_fle_intro _ _ v0).
    refine (qd_trans hQ1 (qd_sym hQ1 (ndw _ (nd_shift_feq eb))) (qd_trans hQ1 e _)).
    exact (qd_plus_cong hQ1 (ndw _ (nd_shift_feq ea)) (qd_refl hQ1 _)).
  Qed.

  (** * 2. Totality against a numeral *)

  (** [z ≤ N̄ ∨ N̄ ≤ z]: for [N = 0], [z = 0 + z]; otherwise [z = 0],
      or [z = S w] and the case of [w] against [N - 1]. *)
  Lemma qd_fle_total (N : nat) : forall {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    (z : term pa_sig n), nd clas Γ (forr (fle z (num N)) (fle (num N) z)).
  Proof.
    induction N as [| M IH]; intros n Γ hQ z.
    - apply nd_orI2. apply (qd_fle_intro _ _ z). exact (qd_sym hQ (qd_plus_zero hQ z)).
    - refine (nd_orE (qd_cases hQ z) _ _).
      + pose (hQ1 := qin_cons (feq z tzero) hQ).
        apply nd_orI1. apply (qd_fle_intro _ _ (num (S M))). apply (qd_sym hQ1).
        exact (qd_trans hQ1 (qd_plus_cong hQ1 (nd_ax (inlist_here _ _)) (qd_refl hQ1 _))
                 (qd_plus_zero hQ1 _)).
      + refine (nd_exE (nd_ax (inlist_here _ _)) _).
        change (fshift (forr ?A ?B)) with (forr (fshift A) (fshift B)).
        rewrite !fshift_fle, !rename_num.
        set (z' := rename z fin_incl).
        set (Γ3 := feq z' (tsucc v0) :: ctx_shift (fex (feq z' (tsucc v0)) :: Γ)).
        pose (hQ3 := qin_cons (feq z' (tsucc v0)) (qin_shift (qin_cons (fex (feq z' (tsucc v0))) hQ))).
        assert (hz : forall φ ψ, nd clas (ψ :: ctx_shift (φ :: Γ3))
                                   (feq (rename z' fin_incl) (tsucc (rename v0 fin_incl)))).
        { intros φ ψ.
          pose proof (nd_shift_feq (ndw φ (nd_ax (inlist_here (feq z' (tsucc v0)) _) : nd clas Γ3 _)))
            as e.
          rewrite (rename_as_subst (tsucc v0)), subst_tsucc, <- rename_as_subst in e.
          exact (ndw ψ e). }
        refine (nd_orE (IH _ _ hQ3 v0) _ _).
        * refine (nd_exE (nd_ax (inlist_here _ _)) _).
          change (fshift (forr ?A ?B)) with (forr (fshift A) (fshift B)).
          rewrite !fshift_fle, !rename_num.
          match goal with |- nd clas (?A :: ?G) _ =>
            assert (hQ5 : qin (A :: G)) by exact (qin_cons A (qin_shift (qin_cons _ hQ3)));
            pose proof (nd_ax (inlist_here A G) : nd clas (A :: G) A) as hd
          end.
          apply nd_orI1. apply (qd_fle_intro _ _ v0).
          refine (qd_trans hQ5 (qd_succ_cong hQ5 hd) _). apply (qd_sym hQ5).
          exact (qd_trans hQ5 (qd_plus_cong hQ5 (hz _ _) (qd_refl hQ5 _)) (qd_plus_succ hQ5 _ _)).
        * refine (nd_exE (nd_ax (inlist_here _ _)) _).
          change (fshift (forr ?A ?B)) with (forr (fshift A) (fshift B)).
          rewrite !fshift_fle, !rename_num.
          match goal with |- nd clas (?A :: ?G) _ =>
            assert (hQ5 : qin (A :: G)) by exact (qin_cons A (qin_shift (qin_cons _ hQ3)));
            pose proof (nd_ax (inlist_here A G) : nd clas (A :: G) A) as hd
          end.
          apply nd_orI2. apply (qd_fle_intro _ _ v0).
          refine (qd_trans hQ5 (hz _ _) _). refine (qd_trans hQ5 (qd_succ_cong hQ5 hd) _).
          exact (qd_sym hQ5 (qd_plus_succ hQ5 _ _)).
  Qed.

  (** * 3. A bounded sum as a case distinction *)

  (** From [a + b ≤ N̄], Q derives [C] once it derives [C] from
      [a = ī] and [b = j̄] for all [i, j ≤ N]: the sum is some [m̄],
      [m ≤ N], and then [a] and [b] are numerals up to [m]. *)
  Lemma qd_fle_sum_cases (N : nat) {n : nat} {Γ : list (form pa_sig n)} (hQ : qin Γ)
    (a b : term pa_sig n) (C : form pa_sig n)
    (h : nd clas Γ (fle (tplus a b) (num N)))
    (hc : forall i j, i <= N -> j <= N -> nd clas Γ (fimp (feq a (num i)) (fimp (feq b (num j)) C)))
    : nd clas Γ C.
  Proof.
    refine (nd_exE h _). rewrite rename_num, rename_tplus.
    match goal with |- nd clas (?A :: ?G) _ =>
      assert (hQ1 : qin (A :: G)) by exact (qin_cons A (qin_shift hQ));
      pose proof (nd_ax (inlist_here A G) : nd clas (A :: G) A) as e;
      assert (hc' : forall i j, i <= N -> j <= N -> nd clas (A :: G)
        (fimp (feq (rename a fin_incl) (num i)) (fimp (feq (rename b fin_incl) (num j)) (fshift C))))
    end.
    { intros i j li lj. pose proof (nd_shift (hc i j li lj)) as d. unfold fshift in d |- *.
      cbn [fsubst] in d. rewrite !fsubst_feq, !subst_num, <- !rename_as_subst in d. exact (ndw _ d). }
    refine (qd_bound_l N hQ1 _ v0 _ e _). intros m lm. apply nd_impI.
    pose (hQ2 := qin_cons (feq (tplus (rename a fin_incl) (rename b fin_incl)) (num m)) hQ1).
    pose proof (qd_sym hQ2 (nd_ax (inlist_here _ _))) as em.
    refine (qd_bound_l m hQ2 _ _ _ em _). intros i li. apply nd_impI.
    pose (hQ3 := qin_cons (feq (rename a fin_incl) (num i)) hQ2).
    refine (qd_bound_r m hQ3 _ _ _ (ndw _ em) _). intros j lj.
    exact (nd_impE (ndw _ (ndw _ (hc' i j (leq_trans li lm) (leq_trans lj lm))))
             (nd_ax (inlist_here _ _))).
  Qed.

End Order.
