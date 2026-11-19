(** The Rademacher complexity of networks with Frobenius-bounded
    matrices: Golowich, Rakhlin and Shamir's Theorem 1. On a sample
    [x₁, ..., xₙ ∈ R^{w₀}], the real-valued networks
    [x ↦ w · σ(W_k σ(... σ(W_1 x)))] with layer widths [w₀, ..., w_k],
    [‖W_j‖_F ≤ M_j] for [j < k] and [‖w‖ ≤ M_k] ([frob_outputs]) satisfy
    [URad ≤ ∏_{j ≤ k} M_j (√(2 ln 2 (k + 1)) + 1) √(Σ_i ‖x_i‖²)]
    ([urad_frob_outputs]); [k + 1] is the paper's depth [d], the number
    of matrices. The bound does not depend on the widths.

    The proof is the paper's. For [λ > 0], Jensen's inequality puts the
    complexity under [(1/λ) ln E sup exp (λ M_k ‖Σ σᵢ zᵢ‖)] over the
    last hidden layer [z]; [FrobeniusPeel.gnrad_peel] with
    [g = exp (a ·)] peels one hidden layer at a time, each with a factor
    [2] inside the logarithm ([hidden_peel]); and
    [SignBoundedDiff.grs_tail] chooses [λ].

    Original, following Golowich, Rakhlin and Shamir, "Size-independent
    sample complexity of neural networks", arXiv 1712.06541v5,
    Theorem 1, p. 7, and its proof, pp. 7-8, read on the rendered
    pages. Here the widths are fixed by a sequence [wd], one activation
    [σ] serves all layers where the paper allows [σ_j] satisfying
    Lemma 1, the paper's [2^d] is [2^k], at most [2^{k+1}], and the
    results are under [ExcludedMiddle]. The paper's second inequality,
    for [‖x_i‖ ≤ B] with [√m] in the denominator, is not stated.

    Contents:
    1. The networks
    2. Bounds on the hidden layers
    3. Peeling the hidden layers inside [exp]
    4. The theorem

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations
  Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp Ln Sqrt Young ConvexFunction.
From Quince.Combinatorics Require Import FiniteSumRing ListSum.
From Quince.Probability Require Import Expectation.
From Quince.Learning Require Import SignAverage RademacherSet RademacherLinear
  SignBoundedDiff.
From Quince.DeepLearning Require Import FrobeniusLayer FrobeniusPeel.

Local Open Scope hierarchy_scope.

(** * 1. The networks *)

Section Network.

  Context `{Funext} {n : nat} (sigma : R -> R) (Mf : nat -> R) (wd : nat -> nat)
    (X : Fin n -> fvec (R := R) (wd O)).

  (** The outputs of hidden layer [k] on the sample: layer [0] is the
      sample, layer [k + 1] is [σ(W z)] for [z] in layer [k] and
      [‖W‖_F ≤ M_k]. *)
  Fixpoint hidden_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : (Fin n -> fvec (R := R) (wd k)) -> HProp
    := match k as k0 return (Fin n -> fvec (R := R) (wd k0)) -> HProp with
       | O => fun z => merely (z = X)
       | S k' => layer_set (d := wd k') (h := wd (S k')) sigma (Mf k') (hidden_class k')
       end.

  Example hidden_class_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : hidden_class O = fun z => merely (z = X) := idpath.

  (** The networks with [k] hidden layers and a last row [w], [‖w‖ ≤ M_k]. *)
  Definition frob_outputs `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : (Fin n -> R) -> HProp
    := fun a => merely {w : fvec (R := R) (wd k) & {z : Fin n -> fvec (R := R) (wd k) &
         ((inner_norm dot w ≤ Mf k) * hidden_class k z * (a = fun i => dot w (z i)))%type}}.

  Example frob_outputs_zero `{lem : ExcludedMiddle} `{ua : Univalence} (hM : 0 ≤ Mf O)
    : frob_outputs O (fun i => dot 0 (X i)).
  Proof.
    refine (tr (0; (X; (_, tr idpath, idpath)))).
    rewrite (inner_norm_zero _ (IsInnerProduct0 := isinnerproduct_dot)). exact hM.
  Qed.

  (** [∏_{j < k} M_j]. *)
  Fixpoint mprod (k : nat) : R
    := match k with
       | O => 1
       | S k' => Mf k' * mprod k'
       end.

  Example mprod_two : mprod 2 = Mf 1 * (Mf 0 * 1) := idpath.

End Network.

(** * 2. Bounds on the hidden layers *)

Section Hidden.

  Context `{Funext} {n : nat} (sigma : R -> R) (Mf : nat -> R) (wd : nat -> nat)
    (X : Fin n -> fvec (R := R) (wd O)) (hM : forall j, 0 ≤ Mf j).

  Local Notation hid := (hidden_class sigma Mf wd X).

  Lemma mprod_nonneg `{ua : Univalence} (k : nat) : 0 ≤ mprod Mf k.
  Proof.
    induction k as [| k IH]; cbn;
      [exact (Rlt_le_incl _ _ Rlt_0_1) | exact (Rmult_le_pos _ _ (hM k) IH)].
  Qed.

  (** Every output of layer [k] has norm at most [∏_{j < k} M_j Σ_i ‖x_i‖]. *)
  Lemma hidden_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hsa : forall y, Rabs (sigma y) ≤ Rabs y)
      (k : nat) (z : Fin n -> fvec (R := R) (wd k)) (hz : hid k z) (i : Fin n)
    : inner_norm dot (z i) ≤ mprod Mf k * sum_fin n (fun i' => inner_norm dot (X i')).
  Proof.
    revert z hz i. induction k as [| k IH]; intros z hz i.
    - cbn in hz. strip_truncations. rewrite hz. cbn.
      refine (Rle_trans _ _ _ (sum_fin_term_le _ (fun i' => inner_norm dot (X i'))
                                 (fun i' => inner_norm_nonneg _ _) i) (Rle_of_eq _ _ _)).
      cring_paths.
    - cbn in hz.
      refine (Rle_trans _ _ _ (layer_set_bounded sigma hsa (Mf k) (hM k) (hid k) _ IH z hz i)
                (Rle_of_eq _ _ _)).
      cbn. cring_paths.
  Qed.

  Lemma hidden_inhabited `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : merely {z : Fin n -> fvec (R := R) (wd k) & hid k z}.
  Proof.
    induction k as [| k IH].
    - exact (tr (X; tr idpath)).
    - strip_truncations. destruct IH as [z hz].
      apply tr. refine (_; _).
      exact (layer_set_zero (h := wd (S k)) sigma (Mf k) (hM k) (hid k) z hz).
  Qed.

End Hidden.

(** * 3. Peeling the hidden layers inside [exp] *)

(** [t ↦ exp (a t)] is convex. *)
Lemma convex_exp_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) : IsConvexOn ⊤ (fun t => exp (a * t)).
Proof.
  intros x y t _ _ h0 h1. cbn.
  assert (e : a * (t * x + (1 - t) * y) = t * (a * x) + (1 - t) * (a * y)) by cring_paths.
  rewrite e. exact (convex_exp (a * x) (a * y) t tt tt h0 h1).
Qed.

Section Peel.

  Context `{Funext} {n : nat} (sigma : R -> R) (Mf : nat -> R) (wd : nat -> nat)
    (X : Fin n -> fvec (R := R) (wd O)) (hhom : forall c y, 0 ≤ c -> sigma (c * y) = c * sigma y)
    (hM : forall j, 0 ≤ Mf j).

  Local Notation hid := (hidden_class sigma Mf wd X).
  Local Notation sp := (signed_point n (wd O) X).

  Lemma sigma_hom_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlip : forall y z, Rabs (sigma y - sigma z) ≤ Rabs (y - z))
      (y : R) : Rabs (sigma y) ≤ Rabs y.
  Proof.
    pose proof (hlip y 0) as l. rewrite (sigma_zero sigma hhom) in l.
    rewrite (ap Rabs (ltac:(cring_paths) : sigma y - 0 = sigma y)),
      (ap Rabs (ltac:(cring_paths) : y - 0 = y)) in l. exact l.
  Qed.

  (** [E sup_{z ∈ layer k} exp (a ‖Σ σᵢ zᵢ‖) ≤ 2^k E exp (a ∏_{j < k} M_j ‖Σ σᵢ xᵢ‖)]. *)
  Theorem hidden_peel `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlip : forall y z, Rabs (sigma y - sigma z) ≤ Rabs (y - z))
      (k : nat) (a : R) (ha : 0 ≤ a) (r : R)
    (hr : IsGNRad (d := wd k) (fun t => exp (a * t)) (hid k) r)
    : r ≤ pow 2 k * expect (sign_space n) (fun s => exp (a * mprod Mf k * inner_norm dot (sp s))).
  Proof.
    revert a ha r hr. induction k as [| k IH]; intros a ha r hr.
    - pose proof (gnrad_unique _ _ r _ hr (gnrad_single (fun t => exp (a * t)) X)) as e.
      rewrite e. apply Rle_of_eq.
      refine (_ @ (Rmult_1_l _)^). apply ap, path_forall. intro s. apply ap.
      change (mprod Mf 0) with (1 : R). cring_paths.
    - change (IsGNRad (d := wd (S k)) (fun t => exp (a * t))
                (layer_set (d := wd k) sigma (Mf k) (hid k)) r) in hr.
      assert (hmono : forall c, 0 ≤ c -> forall y z, y ≤ z -> exp (c * y) ≤ exp (c * z))
        by (intros c hc y z l; exact (exp_le _ _ (Rmult_le_compat_l _ _ _ hc l))).
      (* The complexity of layer [k] inside [t ↦ exp (a M_k t)]. *)
      destruct (gnrad_exists (fun t => exp (a * (Mf k * t)))
                  (fun y z l => hmono a ha _ _ (Rmult_le_compat_l _ _ _ (hM k) l))
                  (hid k) _ (hidden_bounded sigma Mf wd X hM (sigma_hom_abs_le hlip) k)
                  (hidden_inhabited sigma Mf wd X hM k)) as [r' hr'].
      pose proof (gnrad_peel (fun t => exp (a * t)) (fun y => Rlt_le_incl _ _ (exp_pos _))
                    (convex_exp_scale a) (hmono a ha) sigma hhom hlip (Mf k) (hM k) (hid k) _
                    (hidden_bounded sigma Mf wd X hM (sigma_hom_abs_le hlip) k)
                    (hidden_inhabited sigma Mf wd X hM k) r r' hr hr') as h1.
      assert (ef : (fun t => exp (a * (Mf k * t))) = (fun t => exp (a * Mf k * t)))
        by (apply path_forall; intro t; apply ap; cring_paths).
      rewrite ef in hr'.
      pose proof (IH (a * Mf k) (Rmult_le_pos _ _ ha (hM k)) r' hr') as h2.
      assert (eE : expect (sign_space n)
                     (fun s => exp (a * Mf k * mprod Mf k * inner_norm dot (sp s)))
                   = expect (sign_space n)
                       (fun s => exp (a * mprod Mf (S k) * inner_norm dot (sp s)))).
      { apply ap, path_forall. intro s. apply ap.
        change (mprod Mf (S k)) with (Mf k * mprod Mf k). cring_paths. }
      rewrite eE in h2.
      change (pow 2 (S k)) with (2 * pow 2 k).
      refine (Rle_trans _ _ _ h1 _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rlt_0_2) h2)
                (Rle_of_eq _ _ _)).
      cring_paths.
  Qed.

End Peel.

(** * 4. The theorem *)

Section Main.

  Context `{Funext} {n : nat} (sigma : R -> R) (Mf : nat -> R) (wd : nat -> nat)
    (X : Fin n -> fvec (R := R) (wd O)) (hhom : forall c y, 0 ≤ c -> sigma (c * y) = c * sigma y)
    (hM : forall j, 0 ≤ Mf j).

  Local Notation hid := (hidden_class sigma Mf wd X).
  Local Notation sp := (signed_point n (wd O) X).

  (** Golowich, Rakhlin and Shamir's Theorem 1, for [k + 1] matrices:
      [URad ≤ ∏_{j ≤ k} M_j (√(2 ln 2 (k + 1)) + 1) √(Σ_i ‖x_i‖²)]. *)
  Theorem urad_frob_outputs `{lem : ExcludedMiddle} `{ua : Univalence}
      (hlip : forall y z, Rabs (sigma y - sigma z) ≤ Rabs (y - z))
      (k : nat) (r : R) (hr : IsURad (frob_outputs sigma Mf wd X k) r)
    : r ≤ mprod Mf (S k) * (sqrt (2 * ln 2 * INR (S k)) + 1)
          * sqrt (sum_fin n (fun i => dot (X i) (X i))).
  Proof.
    refine (grs_tail X (S k) _ (mprod Mf (S k)) (mprod_nonneg Mf hM (S k)) r _).
    intros lam hl.
    destruct hr as [Sup [hS e]].
    set (a := lam * Mf k).
    assert (ha : 0 ≤ a) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hl) (hM k)).
    assert (hmono : forall y z, y ≤ z -> exp (a * y) ≤ exp (a * z))
      by (intros y z l; exact (exp_le _ _ (Rmult_le_compat_l _ _ _ ha l))).
    (* [E sup exp (λ M_k ‖Σ σᵢ zᵢ‖)] over the last hidden layer. *)
    destruct (gnrad_exists (fun t => exp (a * t)) hmono (hid k) _
                (hidden_bounded sigma Mf wd X hM (sigma_hom_abs_le sigma hhom hlip) k)
                (hidden_inhabited sigma Mf wd X hM k)) as [rho hrho].
    pose proof (hidden_peel sigma Mf wd X hhom hM hlip k a ha rho hrho) as hp.
    destruct hrho as [T [hT eT]].
    assert (hil : 0 ≤ / lam) by exact (Rlt_le_incl _ _ (Rinv_pos _ hl)).
    pose proof (Rlt_neq _ hl) as hl0.
    assert (eil : forall t, / lam * (lam * t) = t).
    { intro t. transitivity ((lam * / lam) * t); [cring_paths |].
      rewrite (Rinv_l _ hl0). cring_paths. }
    (* [exp (λ sup_{w, z} w · Σ σᵢ zᵢ) ≤ sup_z exp (λ M_k ‖Σ σᵢ zᵢ‖)]. *)
    assert (key : forall s, exp (lam * Sup s) ≤ T s).
    { intro s.
      assert (hTpos : 0 < T s).
      { pose proof (hidden_inhabited sigma Mf wd X hM k) as hz0. strip_truncations.
        destruct hz0 as [z hz].
        exact (Rlt_le_trans _ _ _ (exp_pos _) (fst (hT s) _ (tr (z; (hz, idpath))))). }
      assert (hSle : Sup s ≤ / lam * ln (T s)).
      { apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [u [hu et]].
        strip_truncations. destruct hu as [w [z [[hw hz] eu]]]. rewrite et, eu.
        rewrite (signed_sum_dot n (wd k) z w s).
        set (N := inner_norm dot (signed_point n (wd k) z s)).
        assert (h1 : dot w (signed_point n (wd k) z s) ≤ Mf k * N).
        { refine (Rle_trans _ _ _ (inner_le_norm _ w _ (IsInnerProduct0 := isinnerproduct_dot)) _).
          exact (Rmult_le_compat_r _ _ _ (inner_norm_nonneg _ _) hw). }
        assert (h2 : exp (a * N) ≤ T s) by exact (fst (hT s) _ (tr (z; (hz, idpath)))).
        assert (h3 : lam * dot w (signed_point n (wd k) z s) ≤ ln (T s)).
        { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl) h1) _).
          refine (Rle_trans _ (a * N) _ (Rle_of_eq _ _ _) _); [unfold a; cring_paths |].
          rewrite <- (ln_exp (a * N)). exact (ln_le _ _ (exp_pos _) h2). }
        rewrite <- (eil (dot w (signed_point n (wd k) z s))).
        exact (Rmult_le_compat_l _ _ _ hil h3). }
      rewrite <- (exp_ln (T s) hTpos). apply exp_le.
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl) hSle)
                (Rle_of_eq _ _ _)).
      transitivity ((lam * / lam) * ln (T s)); [cring_paths |].
      rewrite (Rinv_l _ hl0). cring_paths. }
    set (E := expect (sign_space n)
                (fun s => exp (lam * (mprod Mf (S k) * inner_norm dot (sp s))))).
    assert (eE : expect (sign_space n) (fun s => exp (a * mprod Mf k * inner_norm dot (sp s)))
                 = E).
    { unfold E. apply ap, path_forall. intro s. apply ap. unfold a.
      change (mprod Mf (S k)) with (Mf k * mprod Mf k). cring_paths. }
    assert (hE : 0 < E) by exact (Rlt_le_trans _ _ _ (exp_pos _) (exp_expect_le _)).
    (* Jensen: [exp (λ E sup) ≤ E exp (λ sup) ≤ 2^k E]. *)
    assert (hexp : exp (lam * r) ≤ pow 2 k * E).
    { rewrite e, <- expect_scal. refine (Rle_trans _ _ _ (exp_expect_le _) _).
      refine (Rle_trans _ _ _ (expect_le (sign_space n) _ _ key) _).
      rewrite <- eT, <- eE. exact hp. }
    assert (hp2 : 0 < pow 2 k) by exact (pow_lt _ _ Rlt_0_2).
    assert (hlr : lam * r ≤ INR k * ln 2 + ln E).
    { rewrite <- (ln_exp (lam * r)).
      refine (Rle_trans _ _ _ (ln_le _ _ (exp_pos _) hexp) (Rle_of_eq _ _ _)).
      rewrite (ln_mult _ _ hp2 hE), (ln_pow _ _ Rlt_0_2). reflexivity. }
    assert (hln2 : 0 < ln 2).
    { rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 | linarith]. }
    change (INR (S k)) with (1 + INR k).
    assert (hk : INR k * ln 2 ≤ (1 + INR k) * ln 2).
    { assert (e1 : (1 + INR k) * ln 2 = ln 2 + INR k * ln 2) by cring_paths. rewrite e1. linarith. }
    rewrite <- (eil r).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hil
                               (Rle_trans _ _ _ hlr (Rplus_le_compat_r _ _ _ hk)))
              (Rle_of_eq _ _ _)).
    cring_paths.
  Qed.

End Main.
