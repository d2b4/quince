(** Averages over random signs. The sign space on [m] coordinates is
    [Fin m -> Bool] with every sign vector of mass [(1/2)^m], and a
    signed sum is [Σ_j σ_j a_j]. An average over [m + 1] signs averages
    over the last one, so the exponential moment of a signed sum is the
    product of [cosh (λ a_j)] and at most [exp (λ² Σ_j a_j² / 2)]. On
    any finite probability space, [exp (E g) ≤ E (exp g)] (Jensen's
    inequality for [exp]). These are the steps of Massart's lemma that
    Learning/SignMassart assembles.

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the proof of Lemma
    26.8 (Massart), p. 380, read on the rendered page. The book's
    cosh bound [(e^x + e^{-x}) / 2 ≤ e^{x²/2}] (its Lemma A.6) is
    [HoeffdingBound.hoeffding_real] at [p = 1/2], and so needs
    [ExcludedMiddle]. Jensen's inequality comes from the tangent line of
    [exp] at the mean.

    Contents:
    1. Signs and the sign space
    2. The exponential moment of a signed sum
    3. Jensen's inequality for exp

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp HoeffdingBound.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum
  FiniteSumRing FiniteSumTypes ListSum.
From Quince.Probability Require Import FiniteSpace Expectation.

Local Open Scope hierarchy_scope.

(** * 1. Signs and the sign space *)

(** The real sign [1] or [-1] of a boolean. *)
Definition rsign (b : Bool) : R := if b then 1 else - (1 : R).

Example rsign_false : rsign false = - (1 : R) := idpath.

(** The signed sum [Σ_j σ_j a_j]. *)
Definition signed_sum {m : nat} (s : Fin m -> Bool) (a : Fin m -> R) : R
  := sum_fin m (fun j => rsign (s j) * a j).

Example signed_sum_one (a : Fin 1 -> R)
  : signed_sum (fun _ => false) a = 0 + - (1 : R) * a (inr tt)
  := idpath.

(** A sign vector on [m] coordinates extended by a last sign. *)
Definition sign_ext {m : nat} (t : Fin m -> Bool) (b : Bool) : Fin (S m) -> Bool
  := fun k => match k with inl k => t k | inr _ => b end.

Example sign_ext_last (t : Fin 2 -> Bool) : sign_ext t true (inr tt) = true
  := idpath.

Definition equiv_sign_ext `{Funext} (m : nat)
  : (Fin m -> Bool) * Bool <~> (Fin (S m) -> Bool)
  := equiv_adjointify (fun tb => sign_ext (fst tb) (snd tb))
       (fun s => (fun k => s (inl k), s (inr tt)))
       (fun s => path_forall _ _
          (fun k => match k as k return sign_ext _ _ k = s k with
                    | inl k => idpath
                    | inr tt => idpath
                    end))
       (fun tb => idpath).

Example equiv_sign_ext_last `{Funext} (t : Fin 2 -> Bool)
  : equiv_sign_ext 2 (t, false) (inr tt) = false
  := idpath.

(** A sum over sign vectors on [m + 1] coordinates, by the last sign. *)
Lemma fsum_sign_succ `{ua : Univalence} `{Funext} (m : nat) (g : (Fin (S m) -> Bool) -> R)
  : fsum g = fsum (fun t : Fin m -> Bool => g (sign_ext t true) + g (sign_ext t false)).
Proof.
  refine ((fsum_equiv (equiv_sign_ext m) g)^ @ _).
  refine (fsum_prod _ @ _).
  apply fsum_ext; intro t. exact (fsum_bool _).
Qed.

(** The mass of one sign vector. *)
Definition sign_mass `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : R := pow (/ 2) m.

Example sign_mass_one `{lem : ExcludedMiddle} `{ua : Univalence} : sign_mass 1 = / 2 * 1 := idpath.

Lemma sign_mass_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : 0 ≤ sign_mass m.
Proof.
  exact (pow_le _ m (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))).
Qed.

Lemma sign_mass_sum `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (m : nat)
  : fsum (fun _ : Fin m -> Bool => sign_mass m) = 1.
Proof.
  induction m as [| m IH].
  - exact (fsum_contr _).
  - refine (fsum_sign_succ m _ @ _ @ IH). apply fsum_ext; intro t.
    unfold sign_mass; cbn. cfield_paths. repeat split; positivity.
Qed.

(** The uniform signs on [m] coordinates. *)
Definition sign_space `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (m : nat) : FinProbSpace
  := Build_FinProbSpace (Fin m -> Bool) _ (fun _ => sign_mass m)
       {| fin_mass_nonneg := fun _ => sign_mass_nonneg m ;
          fin_mass_sum := sign_mass_sum m |}.

Example sign_space_mass `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (s : Fin 3 -> Bool)
  : fp_mass (sign_space 3) s = sign_mass 3
  := idpath.

(** An average over [m + 1] signs averages over the last sign. *)
Lemma expect_sign_succ `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (m : nat) (g : (Fin (S m) -> Bool) -> R)
  : expect (sign_space (S m)) g
    = expect (sign_space m) (fun t => (g (sign_ext t true) + g (sign_ext t false)) / 2).
Proof.
  unfold expect. refine (fsum_sign_succ m _ @ _). apply fsum_ext; intro t.
  cbn. unfold sign_mass. cfield_paths. repeat split; positivity.
Qed.

(** * 2. The exponential moment of a signed sum *)

(** [cosh x ≤ e^{x²/2}]: Hoeffding's lemma for a fair sign. *)
Lemma cosh_le_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : (exp x + exp (- x)) / 2 ≤ exp (x * x / 2).
Proof.
  assert (h0 : 0 ≤ / (2 : R)) by exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)).
  assert (h1 : / (2 : R) ≤ 1) by linarith.
  pose proof (hoeffding_real (/ 2) h0 h1 (2 * x)) as h.
  assert (e1 : - (/ 2 * (2 * x)) = - x) by (cfield_paths; repeat split; positivity).
  assert (e2 : (1 - / 2) * (2 * x) = x) by (cfield_paths; repeat split; positivity).
  assert (e3 : 2 * x * (2 * x) / (2 * 4) = x * x / 2).
  { cfield_paths. repeat split; positivity. }
  rewrite e1, e2, e3 in h.
  refine (Rle_rewrite_l _ h). cfield_paths. repeat split; positivity.
Qed.

(** [E_σ e^{λ Σ_j σ_j a_j} ≤ e^{λ² Σ_j a_j² / 2}]. *)
Lemma sign_mgf `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (m : nat) (a : Fin m -> R) (lam : R)
  : expect (sign_space m) (fun s => exp (lam * signed_sum s a))
    ≤ exp (lam * lam * sum_fin m (fun j => a j * a j) / 2).
Proof.
  revert a. induction m as [| m IH]; intro a.
  - refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_refl (exp 0)))).
    + refine ((expect_const (sign_space 0) (exp 0))^ @ _).
      apply ap, path_forall; intro s. apply ap.
      change (signed_sum s a) with (0 : R). cring_paths.
    + apply ap. change (sum_fin 0 (fun j => a j * a j)) with (0 : R).
      cfield_paths. repeat split; positivity.
  - rewrite expect_sign_succ.
    set (a' := fun k => a (inl k)). set (al := a (inr tt)).
    set (E := exp (lam * lam * (al * al) / 2)).
    assert (hE : 0 ≤ E) by exact (Rlt_le_incl _ _ (exp_pos _)).
    refine (Rle_trans _ (expect (sign_space m) (fun t => E * exp (lam * signed_sum t a'))) _ _ _).
    { apply expect_le; intro t.
      change (signed_sum (sign_ext t true) a) with (signed_sum t a' + rsign true * al).
      change (signed_sum (sign_ext t false) a) with (signed_sum t a' + rsign false * al).
      cbn [rsign].
      assert (e : (exp (lam * (signed_sum t a' + 1 * al))
                   + exp (lam * (signed_sum t a' + - (1 : R) * al))) / 2
                  = exp (lam * signed_sum t a') * ((exp (lam * al) + exp (- (lam * al))) / 2)).
      { assert (e1 : lam * (signed_sum t a' + 1 * al) = lam * signed_sum t a' + lam * al)
          by cring_paths.
        assert (e2 : lam * (signed_sum t a' + - (1 : R) * al)
                     = lam * signed_sum t a' + - (lam * al)) by cring_paths.
        rewrite e1, e2, !exp_plus. cfield_paths. repeat split; positivity. }
      rewrite e, (Rmult_comm E).
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (exp_pos _)) |].
      refine (Rle_rewrite_r _ (cosh_le_exp (lam * al))). unfold E. apply ap. cring_paths. }
    rewrite expect_scal.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hE (IH a')) _).
    refine (Rle_rewrite_r _ (Rle_refl _)). unfold E. rewrite <- exp_plus. apply ap.
    change (sum_fin m.+1 (fun j => a j * a j))
      with (sum_fin m (fun j => a' j * a' j) + al * al).
    cfield_paths. repeat split; positivity.
Qed.

(** * 3. Jensen's inequality for exp *)

(** [e^{E g} ≤ E e^g], from the tangent line of [exp] at [E g]. *)
Lemma exp_expect_le `{lem : ExcludedMiddle} `{ua : Univalence}
  {P : FinProbSpace} (g : fp_outcome P -> R)
  : exp (expect P g) ≤ expect P (fun w => exp (g w)).
Proof.
  set (mu := expect P g).
  refine (Rle_trans _ (expect P (fun w => exp mu * (g w + (1 - mu)))) _ _
            (expect_le _ _ _ (fun w => Rle_rewrite_l _ (exp_tangent mu (g w))))).
  2: cring_paths.
  refine (Rle_rewrite_r _ (Rle_refl _)).
  rewrite expect_scal, expect_plus, expect_const. unfold mu. cring_paths.
Qed.

(** An expectation of a finite sum is the sum of the expectations. *)
Lemma expect_fsum `{ua : Univalence}
  {P : FinProbSpace} {I : Type} `{Finite I} (f : I -> fp_outcome P -> R)
  : expect P (fun w => fsum (fun i => f i w)) = fsum (fun i => expect P (f i)).
Proof.
  unfold expect. refine (fsum_ext _ _ (fun w => (fsum_mult_r _ _)) @ _).
  exact (fsum_swap _).
Qed.
