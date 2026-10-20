(** Gradient domination for softmax policies of an MDP, in the
    coordinates of SoftmaxGradient's gradient. For an optimal rule [σ]
    on listed actions and start weights [μ > 0] summing to 1, the
    non-uniform Łojasiewicz inequality reads
    [δ(θ) ≤ Σ_x |g(x, σ x)| / ((1 - γ) μ(x) π_θ(σ x | x))], as
    [g(x, σ x)] is the advantage of [σ x] times [π_θ(σ x | x)] times the
    visits to [x], which are at least [μ(x)]. With [μ ≥ m],
    [π_θ(σ x | x) ≥ c] and [(Σ_x |a_x|)² ≤ n Σ_x a_x²] over the [n]
    states, [δ(θ)² ≤ n G / ((1 - γ) m c)²]. No new definitions, so no
    examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 8 (page 6); the inequality here is weighted by
    [1/μ(x)]; nothing copied.

    Contents:
    1. A sum of absolute values squared
    2. Gradient domination in the gradient's coordinates

    Layer: MDP.
    Dependencies: SoftmaxGap, SoftmaxGradient, SoftmaxDirection,
    SoftmaxDomination, SoftmaxPartial, SoftmaxPolicy, BanditSoftmax,
    StochasticPolicy, BellmanResidual, BellmanPolicy, BellmanOptimal,
    Mdp, Pmf, PmfExpectation; Analysis Exp, Derivatives; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle, Archimedean; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField; HoTT
    Basics, Types, Spaces.List, Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.Finite.Fin Spaces.Finite.Finite
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Derivatives.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanOptimal
  BellmanResidual StochasticPolicy SoftmaxPolicy SoftmaxPartial SoftmaxDomination BanditSoftmax
  SoftmaxDirection SoftmaxGradient SoftmaxGap.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** * 1. A sum of absolute values squared *)

(** [(Σ_x |a_x|)² ≤ n Σ_x a_x²] over [n] states. *)
Lemma fsum_abs_sq `{Funext} {X : Type} `{Finite X} (a : X -> R)
  : fsum (fun x => Rabs (a x)) * fsum (fun x => Rabs (a x))
    ≤ fsum (fun _ : X => 1) * fsum (fun x => a x * a x).
Proof.
  set (S := fsum (fun x => a x * a x)).
  assert (sq : forall x, Rabs (a x) * Rabs (a x) = a x * a x).
  { intros x. rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr (a x))). }
  assert (pair : forall x y, Rabs (a x) * Rabs (a y) ≤ (a x * a x + a y * a y) / 2).
  { intros x y. pose proof (Rle_0_sqr (Rabs (a x) - Rabs (a y))) as h.
    assert (e : (Rabs (a x) - Rabs (a y)) * (Rabs (a x) - Rabs (a y))
                = a x * a x + a y * a y - 2 * (Rabs (a x) * Rabs (a y))).
    { rewrite <- (sq x), <- (sq y). ring_paths. }
    rewrite e in h. clear e.
    set (q := Rabs (a x) * Rabs (a y)) in *. set (u := a x * a x) in *. set (v := a y * a y) in *.
    assert (e2 : (u + v) / 2 = u / 2 + v / 2) by ring_paths.
    assert (e3 : u = 2 * (u / 2)).
    { field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
    assert (e4 : v = 2 * (v / 2)).
    { field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
    rewrite e2. rewrite e3, e4 in h. clearbody q u v. linarith. }
  transitivity (fsum (fun x => fsum (fun y => (a x * a x + a y * a y) / 2))).
  - rewrite fsum_mult_r. apply fsum_le. intros x.
    rewrite fsum_mult_l. apply fsum_le. intros y. exact (pair x y).
  - refine (Rle_rewrite_r _ (Rle_refl _)).
    transitivity (fsum (fun x => fsum (fun _ : X => 1) * (a x * a x / 2) + S / 2)).
    + apply fsum_ext. intros x.
      transitivity (fsum (fun y => a x * a x / 2 * 1 + / 2 * (a y * a y))).
      * apply fsum_ext. intros y. ring_paths.
      * rewrite fsum_plus, <- fsum_mult_l, <- fsum_mult_l. unfold S. ring_paths.
    + rewrite fsum_plus, <- fsum_mult_l, <- fsum_mult_r.
      transitivity (fsum (fun _ : X => 1) * (/ 2 * S) + fsum (fun _ : X => 1) * (S / 2)).
      * assert (k : fsum (fun _ : X => S / 2) = fsum (fun _ : X => 1) * (S / 2))
          by (rewrite fsum_mult_r; apply fsum_ext; intros; ring_paths).
        rewrite k. unfold S. ring_paths.
      * field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

(** * 2. Gradient domination in the gradient's coordinates *)

Section Lojasiewicz.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ : forall x, 0 < μ x)
    (hμ1 : fsum μ = 1) (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s))
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x).

  Local Notation ι := (/ (1 - γ)).
  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation J := (softmax_objective t reward acts ne γ hγ0 hγ1 μ).
  Local Notation g θ := (softmax_grad t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation G θ := (grad_sq t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation n := (fsum (fun _ : X => 1)).
  Local Notation V θ := (pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1).
  Local Notation Q θ := (pol_q t reward acts (softmax acts ne θ) γ hγ0 hγ1).

  Local Notation gap := (softmax_gap t reward acts ne γ hγ0 hγ1 μ σ).
  Local Notation hμ0 s := (Rlt_le_incl _ _ (hμ s)).

  Context (θ : forall s, A s -> R).

  Local Notation p := (softmax_weight acts θ).

  Lemma visits_ge_start (x : X) : μ x ≤ softmax_visits t acts ne γ hγ0 hγ1 μ θ x.
  Proof.
    set (Dθ := disc_expect (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule).
    assert (nn : forall s, 0 ≤ μ s * Dθ s (fun y => if dec_paths x y then 1 else 0)).
    { intros s. apply Rmult_le_pos; [exact (hμ0 s) |].
      refine (Rle_trans _ _ _ _ (disc_expect_ge_start _ γ hγ0 hγ1 _ s _ _)).
      - destruct (dec_paths x s); linarith.
      - intros y. destruct (dec_paths x y); linarith. }
    refine (Rle_trans _ _ _ _ (fsum_term_le _ nn x)).
    pose proof (disc_expect_ge_start (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule x
                  (fun y => if dec_paths x y then 1 else 0)) as d.
    cbn beta in d. destruct (dec_paths x x) as [q | q]; [| destruct (q idpath)].
    pose proof (d (fun y => ltac:(destruct (dec_paths x y); linarith))) as d1.
    refine (transport (fun z => z ≤ _) (Rmult_1_r (μ x)) (Rmult_le_compat_l _ _ _ (hμ0 x) d1)).
  Qed.

  Lemma advantage_le_grad (x : X)
    : Rabs (Q θ x (σ x) - V θ x) ≤ Rabs (g θ x (σ x)) * / (μ x * p x (σ x)).
  Proof.
    assert (hp : 0 < p x (σ x)).
    { unfold softmax_weight.
      exact (Rmult_lt_0_compat _ _ (exp_pos _) (Rinv_pos _ (softmax_Z_pos acts ne θ x))). }
    assert (hmp : 0 < μ x * p x (σ x)) by exact (Rmult_lt_0_compat _ _ (hμ x) hp).
    pose proof (visits_ge_start x) as hv.
    unfold softmax_grad.
    set (Vis := softmax_visits t acts ne γ hγ0 hγ1 μ θ x) in *.
    set (a := Rabs (Q θ x (σ x) - V θ x)).
    assert (ha : 0 ≤ a) by apply Rabs_pos.
    rewrite (Rabs_mult Vis), (Rabs_mult (p x (σ x))), (Rabs_pos_eq Vis)
      by (pose proof (hμ x); linarith).
    rewrite (Rabs_pos_eq (p x (σ x))) by exact (Rlt_le_incl _ _ hp). fold a.
    assert (k : μ x * p x (σ x) * a ≤ Vis * (p x (σ x) * a)).
    { pose proof (Rmult_le_compat_r (p x (σ x) * a) _ _
                    (Rmult_le_pos _ _ (Rlt_le_incl _ _ hp) ha) hv) as h1.
      refine (Rle_rewrite_l _ h1). ring_paths. }
    refine (transport (fun z => z ≤ _) _
              (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hmp)) k)).
    transitivity (a * ((μ x * p x (σ x)) * / (μ x * p x (σ x)))); [ring_paths |].
    rewrite (Rdiv_self _ (Rlt_neq _ hmp)). ring_paths.
  Qed.

  Context (m c : R) (hm : 0 < m) (hc : 0 < c) (hμm : forall x, m ≤ μ x)
    (hpc : forall x, c ≤ p x (σ x)).

  Theorem gap_le_grad
    : gap θ ≤ ι * / (m * c) * fsum (fun x => Rabs (g θ x (σ x))).
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg. pose proof (Rinv_pos _ hg) as hi.
    assert (hmc : 0 < m * c) by exact (Rmult_lt_0_compat _ _ hm hc).
    set (Bs := fsum (fun x => Rabs (Q θ x (σ x) - V θ x))).
    assert (step : forall s, μ s * (Vσ s - V θ s) ≤ μ s * (Bs * ι)).
    { intros s. apply Rmult_le_compat_l; [exact (hμ0 s) |].
      rewrite (value_gap t reward acts ne γ hγ0 hγ1 θ σ s). refine (Rle_trans _ _ _ (Rle_abs _) _).
      apply disc_expect_abs_bound. intros x.
      exact (fsum_term_le (fun y => Rabs (Q θ y (σ y) - V θ y)) (fun y => Rabs_pos _) x). }
    rewrite softmax_gap_sum. refine (Rle_trans _ _ _ (fsum_le _ _ step) _).
    rewrite <- fsum_mult_r, hμ1.
    assert (hB : Bs ≤ / (m * c) * fsum (fun x => Rabs (g θ x (σ x)))).
    { rewrite fsum_mult_l. apply fsum_le. intros x.
      refine (Rle_trans _ _ _ (advantage_le_grad x) _).
      assert (hinv : / (μ x * p x (σ x)) ≤ / (m * c)).
      { apply Rinv_le_contravar; [exact hmc |].
        pose proof (Rmult_le_compat_r c _ _ (Rlt_le_incl _ _ hc) (hμm x)) as h1.
        pose proof (Rmult_le_compat_l (μ x) _ _ (hμ0 x) (hpc x)) as h2.
        linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (g θ x (σ x))) hinv) as k.
      refine (Rle_rewrite_r _ k). ring_paths. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) hB) as k.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ k)); ring_paths.
  Qed.

  Lemma grad_sigma_sq : fsum (fun x => g θ x (σ x) * g θ x (σ x)) ≤ G θ.
  Proof.
    apply fsum_le. intros x.
    exact (list_sum_map_inlist (acts x) (fun a => g θ x a * g θ x a) (fun a => Rle_0_sqr _)
             (σ x) (hσ x)).
  Qed.

  (** The Łojasiewicz inequality squared: [(δ (1 - γ) m c)² ≤ n G]. *)
  Theorem gap_sq_le
    : (gap θ * ((1 - γ) * (m * c))) * (gap θ * ((1 - γ) * (m * c))) ≤ n * G θ.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    assert (hmc : 0 < m * c) by exact (Rmult_lt_0_compat _ _ hm hc).
    assert (hk : 0 < (1 - γ) * (m * c)) by exact (Rmult_lt_0_compat _ _ hg hmc).
    pose proof gap_le_grad as h.
    pose proof (fsum_abs_sq (fun x => g θ x (σ x))) as q3. cbv beta in q3.
    set (S1 := fsum (fun x => Rabs (g θ x (σ x)))) in *.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hk) h) as h'.
    assert (e : ι * / (m * c) * S1 * ((1 - γ) * (m * c)) = S1).
    { field_paths.
      split; [exact (Rlt_Req_neq' _ hc) |].
      split; [exact (Rlt_Req_neq' _ hm) | exact (Rlt_Req_neq' _ hg)]. }
    rewrite e in h'.
    set (d := gap θ * ((1 - γ) * (m * c))) in *.
    assert (hd : 0 ≤ d)
      by exact (Rmult_le_pos _ _
                  (fst (softmax_gap_bounds t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ hμ1 σ hopt θ))
                  (Rlt_le_incl _ _ hk)).
    pose proof (Rmult_le_compat_l _ _ _ hd h') as q1.
    pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ hd h') h') as q2.
    assert (hn : 0 ≤ n) by (apply fsum_nonneg; intros; exact (Rlt_le_incl _ _ Rlt_0_1)).
    pose proof (Rmult_le_compat_l _ _ _ hn grad_sigma_sq) as q4.
    set (GG := G θ) in *. set (S2 := fsum (fun x => g θ x (σ x) * g θ x (σ x))) in *.
    clearbody S1 d GG S2. clear e h. linarith.
  Qed.

End Lojasiewicz.
