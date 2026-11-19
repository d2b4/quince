(** Majorants of power series in several variables. A family [A]
    majorises [a] when [|a_α| ≤ A_α] for every [α] ([mps_majorises]):
    Gantumur's (28) divided by [α!], which by (25) needs no function.
    Sums and Cauchy products of majorants majorise sums and products; a
    majorant that converges at a point [y] with [y_i ≥ 0] makes [a]
    converge absolutely wherever [|x_i| ≤ y_i], with the sum of [a]
    bounded by the sum of [A] at [y] ([mps_majorises_cv]); and a
    non-negative family converging at [(s, ..., s)] to [K] has
    [A_α s^|α| ≤ K] ([mps_coef_bound]).

    The majorant of one linear form: for [v : nat -> R] and weights
    [λ], [(mlin v λ)_α = v_|α| (|α|! / α!) λ^α] has part of degree [d]
    equal to [v_d (λ_1 x_1 + ... + λ_n x_n)^d] ([mhom_mlin], by the
    multinomial theorem). With [v_k = M / r^k] and every [λ_i ≥ 1] it
    majorises any [a] with [|a_α| r^|α| ≤ M] ([mlin_majorises]), and its
    sum is [M r / (r - (λ_1 x_1 + ... + λ_n x_n))] ([mlin_geom_sum]). With
    [λ = 1] this is the third function of Gantumur's Exercise 14, (30).

    Original, following Gantumur, MATH 580 Lecture Notes 2 (2011),
    (28)–(29), p. 7, and Exercise 14, (30), p. 8, and
    docs/hints/05-analysis.md (Power series (c), forms F5 and F6, route
    step 7).

    Contents:
    1. Majorants
    2. Convergence from a majorant
    3. The majorant of one linear form

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum Archimedean.
From Quince.Combinatorics Require Import ListSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries GeometricSeries PowLimit
  MultiIndex Multinomial MultiPowerSeries MultiCauchyProduct.
Local Open Scope hierarchy_scope.

(** * 1. Majorants *)

Definition mps_majorises `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (A a : (Fin n -> nat) -> R) : Type
  := forall α, Rabs (a α) ≤ A α.

Example mps_majorises_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a : (Fin n -> nat) -> R)
  : mps_majorises (fun α => Rabs (a α)) a
  := fun α => Rle_refl _.

Lemma mps_majorises_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (A a : (Fin n -> nat) -> R) (h : mps_majorises A a) α
  : 0 ≤ A α.
Proof. exact (Rle_trans _ _ _ (Rabs_pos _) (h α)). Qed.

Lemma mps_majorises_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (A a B b : (Fin n -> nat) -> R)
  (ha : mps_majorises A a) (hb : mps_majorises B b)
  : mps_majorises (fun α => A α + B α) (fun α => a α + b α).
Proof.
  intros α. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
  pose proof (ha α). pose proof (hb α). linarith.
Qed.

Lemma mconv_le `{ua : Univalence} (n : nat) (a A b B : (Fin n -> nat) -> R)
  (ha0 : forall α, 0 ≤ a α) (ha : forall α, a α ≤ A α)
  (hb0 : forall β, 0 ≤ b β) (hb : forall β, b β ≤ B β) (g : Fin n -> nat)
  : mconv n a b g ≤ mconv n A B g.
Proof.
  revert a A b B ha0 ha hb0 hb g; induction n as [| n IH]; intros a A b B ha0 ha hb0 hb g.
  - change (a g * b g ≤ A g * B g).
    refine (Rle_trans _ (A g * b g) _ _ _).
    + apply Rmult_le_compat_r; [apply hb0 | apply ha].
    + apply Rmult_le_compat_l; [exact (Rle_trans _ _ _ (ha0 g) (ha g)) | apply hb].
  - apply sum_Rle; intros j _. apply IH; intros; [apply ha0 | apply ha | apply hb0 | apply hb].
Qed.

Lemma mps_majorises_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (A a B b : (Fin n -> nat) -> R)
  (ha : mps_majorises A a) (hb : mps_majorises B b)
  : mps_majorises (mconv n A B) (mconv n a b).
Proof.
  intros γ. refine (Rle_trans _ _ _ (mconv_abs_le n a b γ) _).
  apply mconv_le; intros; [apply Rabs_pos | apply ha | apply Rabs_pos | apply hb].
Qed.

(** * 2. Convergence from a majorant *)

Section FromMajorant.

  Lemma mhom_majorises_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (A a : (Fin n -> nat) -> R) (hA : mps_majorises A a) (y : Fin n -> R)
      (x : Fin n -> R) (hx : forall i, Rabs (x i) ≤ y i) (d : nat)
    : mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i)) ≤ mhom A d y.
  Proof.
    apply msum_le; intros α.
    refine (Rle_trans _ (A α * mpow (fun i => Rabs (x i)) α) _ _ _).
    - apply Rmult_le_compat_r; [apply mpow_nonneg; intros i; apply Rabs_pos | apply hA].
    - apply Rmult_le_compat_l; [exact (mps_majorises_nonneg A a hA α) |].
      apply mpow_le; [intros i; apply Rabs_pos | exact hx].
  Qed.

  (** F5: absolute convergence, with the sum of the majorant as bound. *)
  Theorem mps_majorises_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (A a : (Fin n -> nat) -> R) (hA : mps_majorises A a) (y : Fin n -> R) (S : R)
      (hS : mps_sum A y S) (x : Fin n -> R) (hx : forall i, Rabs (x i) ≤ y i)
    : {s : R & (infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) s
                * (s ≤ S))%type}.
  Proof.
    destruct (sum_cv_compare _ _ (fun d => transport (fun t => t ≤ _)
                (Rabs_right _ (mhom_abs_nonneg a d x))^ (mhom_majorises_le A a hA y x hx d)) _ hS) as [s hs].
    exists s. split; [exact hs |].
    exact (infinite_sum_le _ _ _ _ (mhom_majorises_le A a hA y x hx) hs hS).
  Qed.

  Theorem mps_majorises_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (A a : (Fin n -> nat) -> R) (hA : mps_majorises A a) (y : Fin n -> R) (S : R)
      (hS : mps_sum A y S) (x : Fin n -> R) (hx : forall i, Rabs (x i) ≤ y i)
      (t : R) (ht : mps_sum a x t) : Rabs t ≤ S.
  Proof.
    destruct (mps_majorises_cv A a hA y S hS x hx) as [s [hs le]].
    destruct (sum_cv_compare (fun d => Rabs (mhom a d x)) _
                (fun d => transport (fun u => u ≤ _) (Rabs_Rabsolu _)^ (mhom_abs_le a d x)) s hs)
      as [l hl].
    pose proof (sum_abs_le _ _ _ ht hl).
    pose proof (infinite_sum_le _ _ _ _ (fun d => mhom_abs_le a d x) hl hs). linarith.
  Qed.

End FromMajorant.

Lemma sum_f_R0_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) (hf : forall i, 0 ≤ f i) (d k : nat) (hk : (k <= d)%nat)
  : f k ≤ sum_f_R0 f d.
Proof.
  induction d as [| d IH].
  - rewrite (path_zero_leq_zero_r k hk). change (f 0%nat ≤ 0 + f 0%nat). linarith.
  - rewrite tech5. destruct (leq_succ_dichotomy hk) as [e | l].
    + rewrite e. pose proof (cond_pos_sum f d hf). linarith.
    + pose proof (IH l). pose proof (hf (S d)). linarith.
Qed.

Section CoefficientBound.

  (** One term of a non-negative sum over one degree is at most the sum. *)
  Lemma msum_single_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (n : nat) (F : (Fin n -> nat) -> R) (hF : forall β, 0 ≤ F β)
    (α : Fin n -> nat)
    : F α ≤ msum n (mdeg α) F.
  Proof.
    revert F hF α; induction n as [| n IH]; intros F hF α.
    - assert (e : α = fun i => Empty_rec i) by (apply path_forall; intros []).
      rewrite e. exact (Rle_refl _).
    - change (mdeg α) with (mdeg (fun i => α (inl i)) + α (inr tt))%nat. rewrite msum_succ.
      refine (Rle_trans _ _ _ _ (sum_f_R0_term_le _ _ _ (α (inr tt)) (leq_add_l _ _))).
      + rewrite nat_add_sub_cancel_r.
        refine (transport (fun β => F β ≤ _) (fin_snoc_eta α) _).
        exact (IH (fun β => F (fin_snoc β (α (inr tt)))) (fun _ => hF _) (fun i => α (inl i))).
      + intros k. apply msum_nonneg. intros; apply hF.
  Qed.

  (** A non-negative family whose series converges at [(s, ..., s)] to
      [K] has [A_α s^|α| ≤ K]: Gantumur's (29) read off a majorant. *)
  Theorem mps_coef_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (A : (Fin n -> nat) -> R) (hA : forall α, 0 ≤ A α)
    (s : R) (hs : 0 ≤ s) (K : R) (hK : mps_sum A (fun _ => s) K) (α : Fin n -> nat)
    : A α * pow s (mdeg α) ≤ K.
  Proof.
    rewrite <- mpow_const.
    refine (Rle_trans _ (mhom A (mdeg α) (fun _ => s)) _ _ _).
    - apply (msum_single_le n (fun β => A β * mpow (fun _ => s) β)).
      intros β. apply Rmult_le_pos; [apply hA | apply mpow_nonneg; intros; exact hs].
    - assert (h0 : forall d, 0 ≤ mhom A d (fun _ => s)).
      { intros d. apply msum_nonneg; intros β.
        apply Rmult_le_pos; [apply hA | apply mpow_nonneg; intros; exact hs]. }
      refine (Rle_trans _ _ _ (sum_f_R0_term_le _ h0 (mdeg α) (mdeg α) (leq_refl _)) _).
      exact (sum_range_le_lim _ h0 K hK (S (mdeg α))).
  Qed.

End CoefficientBound.

(** * 3. The majorant of one linear form *)

(** [(mlin v λ)_α = v_|α| (|α|! / α!) λ^α]. *)
Definition mlin {n : nat} (v : nat -> R) (lam : Fin n -> R) (α : Fin n -> nat) : R
  := v (mdeg α) * INR (mnom n α) * mpow lam α.

(** At [α = (1, 1)]: [v_2 · 2 · λ_1 λ_2], up to the factors [1]. *)
Example mlin_one_one (v : nat -> R) (lam : Fin 2 -> R)
  : mlin v lam (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 1%nat)
    = v 2%nat * INR 2 * ((1 * pow (lam (inl (inr tt))) 1) * pow (lam (inr tt)) 1)
  := idpath.

Lemma mhom_mlin `{ua : Univalence} {n : nat} (v : nat -> R) (lam x : Fin n -> R) (d : nat)
  : mhom (mlin v lam) d x = v d * pow (sum_fin n (fun i => lam i * x i)) d.
Proof.
  rewrite <- msum_multinomial, <- msum_scal. apply msum_ext; intros α hα.
  unfold mlin. rewrite hα, mpow_mult. cring_paths.
Qed.

Lemma mpow_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (lam : Fin n -> R) (h : forall i, 1 ≤ lam i) (α : Fin n -> nat)
  : 1 ≤ mpow lam α.
Proof.
  refine (Rle_trans _ (mpow (fun _ => 1) α) _ _ _).
  - rewrite mpow_const, pow_1_l. exact (Rle_refl _).
  - apply mpow_le; [intros; change (0 ≤ 1); linarith | exact h].
Qed.

Theorem mlin_majorises `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
  (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (lam : Fin n -> R)
  (hlam : forall i, 1 ≤ lam i)
  : mps_majorises (mlin (fun k => M / pow r k) lam) a.
Proof.
  intros α. unfold mlin.
  pose proof (pow_lt r (mdeg α) hr) as P.
  assert (pn : pow r (mdeg α) <> 0). { intros e. rewrite e in P. linarith. }
  assert (e : Rabs (a α) = (Rabs (a α) * pow r (mdeg α)) / pow r (mdeg α)).
  { cfield_paths. exact pn. }
  assert (b : Rabs (a α) ≤ M / pow r (mdeg α)).
  { rewrite e. apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos, P | apply hM]. }
  assert (c0 : 0 ≤ M / pow r (mdeg α)) by exact (Rle_trans _ _ _ (Rabs_pos _) b).
  pose proof (mnom_ge_1 n α) as X. pose proof (mpow_ge_1 lam hlam α) as X0.
  refine (Rle_trans _ _ _ b _).
  refine (Rle_trans _ (M / pow r (mdeg α) * INR (mnom n α)) _ _ _).
  - pose proof (Rmult_le_compat_l _ 1 (INR (mnom n α)) c0 X). linarith.
  - assert (c1 : 0 ≤ M / pow r (mdeg α) * INR (mnom n α))
      by (apply Rmult_le_pos; [exact c0 | apply INR_nonneg]).
    pose proof (Rmult_le_compat_l _ 1 (mpow lam α) c1 X0). linarith.
Qed.

(** F6: the sum [M r / (r - (λ_1 x_1 + ... + λ_n x_n))]. *)
Theorem mlin_geom_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (r M : R) (hr : 0 < r) (lam x : Fin n -> R)
  (hx : Rabs (sum_fin n (fun i => lam i * x i)) < r)
  : mps_sum (mlin (fun k => M / pow r k) lam) x
      (M * r / (r - sum_fin n (fun i => lam i * x i))).
Proof.
  set (L := sum_fin n (fun i => lam i * x i)) in *.
  assert (rn : r <> 0). { intros e. rewrite e in hr. linarith. }
  assert (q1 : Rabs (L / r) < 1).
  { change (L / r) with (L * / r).
    rewrite Rabs_mult, (Rabs_right (/ r) (Rlt_le_incl _ _ (Rinv_pos _ hr))).
    assert (e : Rabs L * / r = 1 - (r - Rabs L) * / r). { cfield_paths. exact rn. }
    rewrite e. pose proof (Rmult_lt_0_compat _ _ (Rlt_minus_pos _ _ hx) (Rinv_pos _ hr)).
    linarith. }
  assert (Ln : r - L <> 0). { intros e. pose proof (Rle_abs L). linarith. }
  assert (e : M * r / (r - L) = M * / (1 - L / r)).
  { cfield_paths. refine (Ln, (rn, _)). intros p. apply Ln.
    assert (e : r - L = r * (1 - L / r)) by (cfield_paths; exact rn).
    rewrite e, p. cring_paths. }
  rewrite e. unfold mps_sum.
  refine (infinite_sum_ext _ _ _ _ (infinite_sum_scal M _ _ (GP_infinite _ q1))).
  intros d. rewrite mhom_mlin, <- (pow_mult_inv L r hr d).
  change (pow (sum_fin n (fun i => lam i * x i)) d) with (pow L d).
  cfield_paths. intros p. pose proof (pow_lt r d hr) as X. rewrite p in X. linarith.
Qed.
