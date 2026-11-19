(** Cochran's theorem, the laws: for [Y = μ + Z], [Z] a vector of
    independent standard normals, and symmetric [d × d] matrices
    [A₀, …, A_{k-1}] with [Σ Aᵢ = I] and [Σ rank Aᵢ = d], each quadratic
    form [YᵀAᵢY] has the noncentral law [χ²_{rᵢ}(μᵀAᵢμ)], [rᵢ = rank Aᵢ]
    ([cochran_law]): its law is [nc_chi2 rᵢ m] for every [m] in [R^{rᵢ}]
    with [|m|² = μᵀAᵢμ], and there is such an [m]
    ([cochran_noncentrality]).

    CochranBasis gives one orthogonal [Q] and labels [b] with
    [Aᵢ = Q Dᵢ Qᵀ], [Dᵢ] the diagonal of the indicator of [b⁻¹(i)], whose
    size is [rank Aᵢ]. GaussianOrthogonal replaces [Y] by [μ + Q Z], at
    which [YᵀAᵢY = Σ_{b j = i} (Zⱼ + νⱼ)²], [ν = Qᵀμ]. Combinatorics'
    [sub_enum] lists [b⁻¹(i)] as [e : Fin rᵢ -> Fin d], turning the sum
    into [Σ_t (Z_{e t} + ν_{e t})²] ([sum_fin_sub_enum]); the sequence
    [t ↦ Z_{e t}], continued past [rᵢ] by [Z_{d + t}] ([cochran_index]),
    is again independent (Probability/IndependentReindex), so
    NoncentralChiSquared's [nc_chi2_law] gives the law, with
    [m = ν ∘ e] and [|m|² = μᵀAᵢμ] ([cochran_noncentral_sum]).

    This is the step (d3e2) of the route of docs/hints/22-statistics.md
    to Gentle, *Theory of Statistics* (the author's PDF ©2000–2025),
    Theorem 5.13, p. 432; the converse is a later row. Gentle's [Y] is
    any vector with the law [N_d(μ, I_d)]; here it is [μ + Z], and the
    general [Y] is map row (d3e4).

    Original.

    Contents:
    1. Sums over a listed fibre
    2. The fibre's coordinates as a sequence
    3. The laws

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinNat Operations Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Combinatorics Require Import ListSum FinSubsets FinSubsetEnum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing MatrixTranspose PairSums.
From Quince.LinearAlgebra Require Import DotProduct Symmetric Semidefinite Householder RankNullity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence NormalDensity
  DensityMeasure LebesgueExpectation IndependentReindex.
From Quince.Statistics Require Import JointDensity GaussianVector GaussianOrthogonal
  NoncentralChiSquared CochranBasis CochranIndependent.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance R_decpaths.

#[local] Instance plus_nat_cochran_law : Plus nat := nat_add.
#[local] Instance zero_nat_cochran_law : Zero nat := O.
#[local] Instance one_nat_cochran_law : One nat := 1%nat.

(** * 1. Sums over a listed fibre *)

(** A sum over the members of [X] is a sum over [Fin] of their count. *)
Lemma sum_fin_sub_enum {A : Type} `{Plus A} `{Zero A} (r0 : forall a : A, a + 0 = a)
  (k : nat) (X : Fin k -> Bool) (f : Fin k -> A)
  : sum_fin k (fun j => if X j then f j else 0)
    = sum_fin (sub_count k X) (fun t => f (sub_enum k X t)).
Proof.
  induction k as [| k IH]; [reflexivity |].
  pose proof (IH (fun j => X (inl j)) (fun j => f (inl j))) as e. clear IH.
  cbn [sum_fin sub_count sub_enum]. destruct (X (inr tt)); cbn [sum_fin].
  - exact (ap (fun a => a + f (inr tt)) e).
  - exact (r0 _ @ e).
Qed.

(** The fibre [b⁻¹(i)] as a map to [Bool]. *)
Definition cochran_fibre {k d : nat} (b : Fin d -> Fin k) (i : Fin k) : Fin d -> Bool
  := fun j => match dec_paths (b j) i with inl _ => true | inr _ => false end.

Example cochran_fibre_at : cochran_fibre (k := 2) (d := 1) (fun _ => inr tt) (inr tt) (inr tt) = true
  := idpath.

Lemma cochran_fibre_count {k d : nat} (b : Fin d -> Fin k) (i : Fin k)
  : sub_count d (cochran_fibre b i) = sum_fin d (fun j => kronecker k (b j) i).
Proof.
  rewrite sub_count_size. unfold subset_size. apply sum_fin_ext. intros j.
  unfold cochran_fibre, kronecker. destruct (dec_paths (b j) i); reflexivity.
Qed.

Lemma kronecker_fibre `{ua : Univalence}
    {k d : nat} (b : Fin d -> Fin k) (i : Fin k) (g : Fin d -> R) (j : Fin d)
  : kronecker k (b j) i * g j = if cochran_fibre b i j then g j else 0.
Proof.
  unfold cochran_fibre, kronecker. destruct (dec_paths (b j) i); cring_paths.
Qed.

(** [μᵀAᵢμ = Σ_t ν_{e t}²], [ν = Qᵀμ]. *)
Lemma cochran_noncentral_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {k d : nat} (A : matrix (R := R) d d)
  (Q : matrix (R := R) d d) (b : Fin d -> Fin k) (i : Fin k)
  (hA : A = matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                       (matrix_transpose Q)))
  (mu : Fin d -> R)
  : quad_form A mu
    = dot (fun t => matrix_apply (matrix_transpose Q) mu (sub_enum d (cochran_fibre b i) t))
          (fun t => matrix_apply (matrix_transpose Q) mu (sub_enum d (cochran_fibre b i) t)).
Proof.
  rewrite hA. change Q with (matrix_transpose (matrix_transpose Q)) at 1.
  rewrite quad_form_congr, quad_form_diag.
  rewrite (sum_fin_ext d _ _ (kronecker_fibre b i _)).
  exact (sum_fin_sub_enum Rplus_0_r d _ _).
Qed.

(** * 2. The fibre's coordinates as a sequence *)

(** [t ↦ e t] below [r], and [t ↦ d + t] past it. *)
Definition cochran_index {d r : nat} (e : Fin r -> Fin d) (t : nat) : nat
  := if dec (t < r)%nat then fin_extend 0%nat r (fun u => fin_to_nat (e u)) t else nat_add d t.

Example cochran_index_past (e : Fin 0 -> Fin 2) : cochran_index e 1 = 3%nat := idpath.

Lemma cochran_index_at {d r : nat} (e : Fin r -> Fin d) (t : Fin r)
  : cochran_index e (fin_to_nat t) = fin_to_nat (e t).
Proof.
  unfold cochran_index. destruct (dec (fin_to_nat t < r)%nat) as [_ | nl].
  - exact (fin_extend_at _ r _ t).
  - destruct (nl (is_bounded_fin_to_nat t)).
Qed.

Lemma cochran_index_inj {d r : nat} (e : Fin r -> Fin d) (inj : forall u u', e u = e u' -> u = u')
  (a a' : nat) : cochran_index e a = cochran_index e a' -> a = a'.
Proof.
  assert (lo : forall u t, fin_to_nat (e u) <> nat_add d t).
  { intros u t q. pose proof (is_bounded_fin_to_nat (e u)) as l. rewrite q in l.
    exact (lt_irrefl _ (leq_trans l (leq_add_r _ _))). }
  unfold cochran_index.
  destruct (dec (a < r)%nat) as [la | na]; destruct (dec (a' < r)%nat) as [la' | na'].
  - destruct (fin_of_lt r a la) as [u p], (fin_of_lt r a' la') as [u' p']. destruct p, p'.
    rewrite !fin_extend_at. intros q. exact (ap fin_to_nat (inj _ _ (fin_to_nat_inj _ _ q))).
  - destruct (fin_of_lt r a la) as [u p]. destruct p. rewrite fin_extend_at. intros q.
    destruct (lo _ _ q).
  - destruct (fin_of_lt r a' la') as [u p]. destruct p. rewrite fin_extend_at. intros q.
    destruct (lo _ _ q^).
  - exact (isinj_nat_add_l d _ _).
Qed.

(** * 3. The laws *)

Section Law.

  (** The law of the form of [Q Dᵢ Qᵀ] at [μ + Z]. *)
  Lemma cochran_fibre_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      {k d : nat} (A : matrix (R := R) d d) (Q : matrix (R := R) d d)
    (hQ : matrix_orthogonal Q) (b : Fin d -> Fin k) (i : Fin k)
    (hA : A = matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                         (matrix_transpose Q)))
    (mu : Fin d -> R) (E : R -> HProp) (mE : is_measurable E)
    : pmeasure P (preimage (fun x => quad_form A (gauss_affine (identity_matrix d) mu Z x)) E)
      = nc_chi2 (sub_count d (cochran_fibre b i))
          (fun t => matrix_apply (matrix_transpose Q) mu (sub_enum d (cochran_fibre b i) t)) E.
  Proof.
    set (e := sub_enum d (cochran_fibre b i)).
    set (nu := matrix_apply (matrix_transpose Q) mu).
    set (sg := cochran_index e).
    assert (hi' : IndependentRVSeq P (fun t => Z (sg t))).
    { exact (independent_seq_inj P Z hi sg
               (cochran_index_inj e (sub_enum_inj d (cochran_fibre b i)))). }
    assert (ef : (fun x => quad_form A (gauss_affine Q mu Z x))
                 = (fun x => sum_fin (sub_count d (cochran_fibre b i))
                               (fun t => (Z (sg (fin_to_nat t)) x + nu (e t))
                                         * (Z (sg (fin_to_nat t)) x + nu (e t))))).
    { apply path_forall. intros x. unfold gauss_affine. rewrite hA, cochran_form_block; [| exact hQ].
      rewrite (sum_fin_ext d _ _ (kronecker_fibre b i _)), (sum_fin_sub_enum Rplus_0_r d _ _).
      apply sum_fin_ext. intros t. unfold sg. rewrite cochran_index_at. reflexivity. }
    unfold pmeasure.
    change (preimage (fun x => quad_form A (gauss_affine (identity_matrix d) mu Z x)) E)
      with (preimage (gauss_affine (identity_matrix d) mu Z) (preimage (quad_form A) E)).
    rewrite <- (gauss_affine_orthogonal_law P Z hm hi hZ Q hQ mu _
                  (measurable_quad_form A E mE)).
    change (preimage (gauss_affine Q mu Z) (preimage (quad_form A) E))
      with (preimage (fun x => quad_form A (gauss_affine Q mu Z x)) E).
    rewrite ef.
    exact (nc_chi2_law P (fun t => Z (sg t)) (fun t => hm (sg t)) hi' (fun t => hZ (sg t)) _ _ E mE).
  Qed.

  Lemma nc_chi2_transport `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat}
      {r r' : nat} (p : r = r') (m : Fin r -> R) (m' : Fin r' -> R)
    (e : dot m m = dot m' m') (E : R -> HProp) (mE : is_measurable E)
    : nc_chi2 r m E = nc_chi2 r' m' E.
  Proof. destruct p. exact (nc_chi2_invariant m m' e E mE). Qed.

  (** Cochran's theorem, the laws (Gentle, Theorem 5.13): [YᵀAᵢY] has the
      law [χ²_{rank Aᵢ}(μᵀAᵢμ)]. *)
  Theorem cochran_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      {k d : nat} (A : Fin k -> matrix (R := R) d d)
    (hs : forall i, matrix_symmetric (A i))
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix d u v)
    (hr : sum_fin k (fun i => matrix_rank (A i)) = d) (mu : Fin d -> R) (i : Fin k)
    (m : Fin (matrix_rank (A i)) -> R) (hl : dot m m = quad_form (A i) mu)
    (E : R -> HProp) (mE : is_measurable E)
    : pmeasure P (preimage (fun x => quad_form (A i) (gauss_affine (identity_matrix d) mu Z x)) E)
      = nc_chi2 (matrix_rank (A i)) m E.
  Proof.
    destruct (cochran_basis A hs hsum hr) as [Q [b [[hQ hA] hk]]].
    rewrite (cochran_fibre_law P Z hm hi hZ (A i) Q hQ b i (hA i) mu E mE).
    apply (nc_chi2_transport (cochran_fibre_count b i @ hk i)); [| exact mE].
    exact ((cochran_noncentral_sum (A i) Q b i (hA i) mu)^ @ hl^).
  Qed.

End Law.

Lemma dot_transport `{Funext} {r r' : nat} (p : r = r') (m : Fin r -> R)
  : dot (transport (fun n => Fin n -> R) p m) (transport (fun n => Fin n -> R) p m) = dot m m.
Proof. destruct p. reflexivity. Qed.

(** The noncentrality [μᵀAᵢμ] is [|m|²] for some [m] in [R^{rank Aᵢ}]. *)
Corollary cochran_noncentrality `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {k d : nat} (A : Fin k -> matrix (R := R) d d)
  (hs : forall i, matrix_symmetric (A i))
  (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix d u v)
  (hr : sum_fin k (fun i => matrix_rank (A i)) = d) (mu : Fin d -> R) (i : Fin k)
  : {m : Fin (matrix_rank (A i)) -> R & dot m m = quad_form (A i) mu}.
Proof.
  destruct (cochran_basis A hs hsum hr) as [Q [b [[hQ hA] hk]]].
  exists (transport (fun n => Fin n -> R) (cochran_fibre_count b i @ hk i)
            (fun t => matrix_apply (matrix_transpose Q) mu (sub_enum d (cochran_fibre b i) t))).
  rewrite dot_transport. exact (cochran_noncentral_sum (A i) Q b i (hA i) mu)^.
Qed.
