(** The largest eigenvalue of a real symmetric matrix as the supremum of
    its Rayleigh quotient. Over [R], the quotients [vᵀ A v / vᵀ v] of a
    square matrix of size [n + 1] are bounded by TraceBounds'
    [vᵀ A v ≤ (1 + tr(Aᵀ A)) |v|²], so [Reals/Completeness] gives their least upper bound [λ], and
    [λ I - A] is positive semidefinite when [A] is symmetric. Elimination
    over [R] (its decidable equality from trichotomy) either finds a
    non-zero kernel vector of [λ I - A], an eigenvector of [A] for [λ],
    or an inverse; an inverse bounds [|v|²] by a multiple [K] of
    [vᵀ (λ I - A) v], so [λ - 1 / (K + 1)] would be a smaller upper
    bound. Hence [λ] is an eigenvalue, the largest one, and the
    maximum of the quotient, attained at its eigenvector. No
    compactness, choice or excluded middle is used: leastness of [λ]
    replaces a maximising sequence.

    Original. The shape follows Axler, *Measure, Integration & Real
    Analysis* (GTM 282, 2020), 10.96 and 10.99, p. 326 ([‖T‖²] in the
    spectrum of [T*T] by an almost-kernel), and the statement is the
    case [k = 1] of Treil, *Linear Algebra Done Wrong*, chapter 7,
    Theorem 4.3, p. 211; the elimination argument is
    docs/hints/11-linear-algebra.md's, not from a text.

    Contents:
    1. The Rayleigh supremum
    2. The eigenvector
    3. The identity matrix

    Layer: LinearAlgebra.
    Dependencies: TraceBounds, Semidefinite, KernelNonzero, Symmetric,
    DotProduct, EuclideanNorm, LinearMap; Reals Axioms, Derived, Order, Completeness;
    Algebra Module, ModuleHom, FreeModule, Matrix, MatrixRing,
    MatrixTranspose, CRingTactic; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Hierarchy FinSets, Operations, Notations, Orders,
    Monoid, Group, Ring, Field, OrderedRing, OrderedField, OrderedSquares,
    CompleteField; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  Monoid Group Ring Field OrderedRing OrderedField OrderedSquares CompleteField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Completeness.
From Quince.LinearAlgebra Require Import LinearMap Symmetric DotProduct EuclideanNorm
  Semidefinite TraceBounds KernelNonzero.

Local Open Scope hierarchy_scope.

(** * 1. The Rayleigh supremum

    The quotients [vᵀ A v / vᵀ v] over [vᵀ v > 0], a proposition on
    [R]; for size [n + 1] it is inhabited at a basis vector. *)

Section Rayleigh.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  Definition rayleigh_set {n : nat} (A : matrix (R := R) n n) (r : R) : HProp
    := Build_HProp (merely {v : fvec n & ((0 < dot v v) * (r = quad_form A v / dot v v))%type}).

  Lemma rayleigh_bound {n : nat} (A : matrix (R := R) n n) : bound (rayleigh_set A).
  Proof.
    apply tr. exists (1 + matrix_trace (gram A)). intros r hr.
    strip_truncations. destruct hr as [v [hs e]]. rewrite e.
    exact (div_le_of_le_mult _ _ _ hs (quad_form_le_trace A v)).
  Qed.

  Lemma rayleigh_inhabited {n : nat} (A : matrix (R := R) (S n) (S n))
    : merely {r : R & rayleigh_set A r}.
  Proof.
    pose (e := fbasis (R := R) (S n) (inr tt)).
    assert (he : 0 < dot e e).
    { unfold e. rewrite dot_fbasis_r. unfold fbasis. rewrite kronecker_refl.
      exact strict_ordered_ring_zero_lt_one. }
    exact (tr (_; tr (e; (he, idpath)))).
  Qed.

  Definition rayleigh_sup {n : nat} (A : matrix (R := R) (S n) (S n)) : R
    := (completeness _ (rayleigh_bound A) (rayleigh_inhabited A)).1.

  Lemma quad_form_le_sup {n : nat} (A : matrix (R := R) (S n) (S n)) (v : fvec (R := R) (S n))
    : quad_form A v ≤ rayleigh_sup A * dot v v.
  Proof.
    destruct (dec_paths (dot v v) 0) as [z | nz].
    - rewrite (dot_self_zero v z). unfold quad_form.
      rewrite dot_zero_l, dot_zero_l, ring_mult_0_r. reflexivity.
    - pose proof (dot_self_pos v (fun z => nz (ap (fun w => dot w w) z @ dot_zero_l _))) as hs.
      apply (le_mult_of_div_le _ _ _ hs).
      exact (fst (completeness _ (rayleigh_bound A) (rayleigh_inhabited A)).2 _
               (tr (v; (hs, idpath)))).
  Qed.

  Lemma rayleigh_sup_least {n : nat} (A : matrix (R := R) (S n) (S n)) (b : R)
    (hb : forall v, quad_form A v ≤ b * dot v v) : rayleigh_sup A ≤ b.
  Proof.
    apply (snd (completeness _ (rayleigh_bound A) (rayleigh_inhabited A)).2).
    intros r hr. strip_truncations. destruct hr as [v [hs e]]. rewrite e.
    exact (div_le_of_le_mult _ _ _ hs (hb v)).
  Qed.

  (** * 2. The eigenvector *)

  Lemma matrix_apply_shift {n : nat} (lam : R) (A : matrix (R := R) n n) (v : fvec n)
    : matrix_apply (scalar lam (identity_matrix n) - A) v = scalar lam v - matrix_apply A v.
  Proof.
    apply path_forall; intro i.
    refine (sum_fin_ext n _ (fun l => lam * (identity_matrix n i l * v l) + - (A i l * v l))
              (fun l => _) @ _).
    - change ((lam * identity_matrix n i l + - A i l) * v l
              = lam * (identity_matrix n i l * v l) + - (A i l * v l)).
      cring_paths.
    - rewrite sum_fin_plus, sum_fin_neg, <- sum_fin_mult_l.
      exact (ap (fun w => lam * w + - matrix_apply A v i) (ap10 (matrix_apply_identity v) i)).
  Qed.

  Lemma quad_form_shift {n : nat} (lam : R) (A : matrix (R := R) n n) (v : fvec n)
    : quad_form (scalar lam (identity_matrix n) - A) v = lam * dot v v - quad_form A v.
  Proof.
    unfold quad_form. rewrite matrix_apply_shift, dot_plus_r, dot_neg_r, dot_scalar_r.
    reflexivity.
  Qed.

  Lemma shift_psd {n : nat} (A : matrix (R := R) (S n) (S n)) (hA : matrix_symmetric A)
    : matrix_psd (scalar (rayleigh_sup A) (identity_matrix (S n)) - A).
  Proof.
    split.
    - apply symmetric_plus; [exact (symmetric_scalar _ _ (symmetric_identity _)) | exact (ap neg hA)].
    - intro v. rewrite (quad_form_shift (rayleigh_sup A) A v).
      exact (sub_nonneg_of_le _ _ (quad_form_le_sup A v)).
  Qed.

  Theorem symmetric_top_eigen {n : nat} (A : matrix (R := R) (S n) (S n))
    (hA : matrix_symmetric A)
    : {u : fvec (S n) & ((u <> 0) * (matrix_apply A u = scalar (rayleigh_sup A) u))%type}.
  Proof.
    pose proof (shift_psd A hA) as hB.
    set (lam := rayleigh_sup A) in *. set (B := scalar lam (identity_matrix (S n)) - A) in *.
    destruct (square_invertible_or_kernel B) as [[C e] | [u [z nu]]].
    2: { exists u. refine (nu, _). unfold B in z. rewrite matrix_apply_shift in z.
         exact (group_eq_of_op_inv (op := plus) _ _ z)^. }
    (* [B] invertible: [|v|² ≤ K q_B(v)], so [λ - 1 / (K + 1)] bounds the quotients. *)
    apply Empty_rec.
    set (K := matrix_trace (gram C) * (1 + matrix_trace (gram B))).
    assert (hK : 0 ≤ K)
      by exact (ordered_ring_mult_nonneg _ _ (trace_gram_nonneg C)
                  (ordered_ring_plus_nonneg _ _ ordered_ring_zero_le_one (trace_gram_nonneg B))).
    assert (hK1 : 0 < K + 1) by exact (plus_nonneg_pos _ _ hK strict_ordered_ring_zero_lt_one).
    set (eps := / (K + 1)).
    assert (heps : 0 < eps) by exact (inv_pos _ hK1).
    assert (hepsK : (K + 1) * eps = 1) by exact (decfield_mult_inv _ (fun q => ne_of_lt _ _ hK1 q^)).
    assert (hb : forall v, quad_form A v ≤ (lam - eps) * dot v v).
    { intro v.
      pose proof (transitivity (inverse_bounded_below B C e v)
                    (mult_le_l (matrix_trace (gram C)) _ _ (trace_gram_nonneg C)
                       (psd_apply_le_quad B hB v))) as h1.
      pose proof (snd hB v) as hd.
      unfold B in h1, hd. rewrite quad_form_shift in h1, hd. fold B in h1.
      apply le_of_sub_nonneg.
      set (s := dot v v) in *. set (q := quad_form A v) in *.
      assert (eq : (lam - eps) * s - q
                   = eps * (K * (lam * s - q) - s) + eps * (lam * s - q)
                     + (1 - (K + 1) * eps) * (lam * s - q)) by cring_paths.
      rewrite eq, hepsK.
      assert (h0 : (1 - 1) * (lam * s - q) = 0) by cring_paths.
      rewrite h0, (monoid_unit_r (op := plus)).
      assert (hK' : K * (lam * s - q)
                    = matrix_trace (gram C) * ((1 + matrix_trace (gram B)) * (lam * s - q)))
        by (unfold K; cring_paths).
      rewrite hK'.
      exact (ordered_ring_plus_nonneg _ _
               (ordered_ring_mult_nonneg _ _ (strict_ordered_ring_lt_le _ _ heps)
                  (sub_nonneg_of_le _ _ h1))
               (ordered_ring_mult_nonneg _ _ (strict_ordered_ring_lt_le _ _ heps) hd)). }
    pose proof (rayleigh_sup_least A _ hb) as hl. fold lam in hl.
    assert (lt : lam - eps < lam).
    { apply lt_of_sub_pos. assert (eq : lam - (lam - eps) = eps) by cring_paths.
      rewrite eq. exact heps. }
    exact (strict_ordered_ring_lt_not_le _ _ lt hl).
  Qed.

  Corollary eigenvalue_le_rayleigh_sup {n : nat} (A : matrix (R := R) (S n) (S n))
    (mu : R) (w : fvec (R := R) (S n)) (hw : w <> 0) (e : matrix_apply A w = scalar mu w)
    : mu ≤ rayleigh_sup A.
  Proof.
    pose proof (quad_form_le_sup A w) as h. unfold quad_form in h. rewrite e, dot_scalar_r in h.
    pose proof (dot_self_pos w hw) as hs.
    apply le_of_sub_nonneg, (nonneg_of_mult_pos_l _ _ hs).
    assert (eq : dot w w * (rayleigh_sup A - mu) = rayleigh_sup A * dot w w - mu * dot w w)
      by cring_paths.
    rewrite eq. exact (sub_nonneg_of_le _ _ h).
  Qed.

  Corollary rayleigh_sup_attained {n : nat} (A : matrix (R := R) (S n) (S n))
    (hA : matrix_symmetric A)
    : {u : fvec (S n) & prod (0 < dot u u) (quad_form A u = rayleigh_sup A * dot u u)}.
  Proof.
    destruct (symmetric_top_eigen A hA) as [u [nu e]].
    exists u. refine (dot_self_pos u nu, _).
    unfold quad_form. rewrite e. exact (dot_scalar_r _ _ _).
  Qed.

End Rayleigh.

(** * 3. The identity matrix

    Every quotient of the identity is [1], so its supremum is [1]. *)

Section Identity.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  Example rayleigh_set_identity (n : nat) : rayleigh_set (identity_matrix (R := R) (S n)) 1.
  Proof.
    pose (e := fbasis (R := R) (S n) (inr tt)).
    assert (he : 0 < dot e e).
    { unfold e. rewrite dot_fbasis_r. unfold fbasis. rewrite kronecker_refl.
      exact strict_ordered_ring_zero_lt_one. }
    refine (tr (e; (he, _))). unfold quad_form. rewrite matrix_apply_identity.
    exact (decfield_mult_inv _ (fun z => ne_of_lt _ _ he z^))^.
  Qed.

  Example rayleigh_sup_identity (n : nat) : rayleigh_sup (identity_matrix (R := R) (S n)) = 1.
  Proof.
    apply (antisymmetry le).
    - apply rayleigh_sup_least; intro v. unfold quad_form.
      rewrite matrix_apply_identity, (monoid_unit_l (op := mult)). reflexivity.
    - refine (eigenvalue_le_rayleigh_sup _ 1 (fbasis (S n) (inr tt)) _ _).
      + intro z. apply (decfield_nontrivial (A := R)). refine (_ @ ap10 z (inr tt)).
        unfold fbasis. exact (kronecker_refl _ _)^.
      + rewrite matrix_apply_identity. exact (scalar_one _)^.
  Qed.

End Identity.
