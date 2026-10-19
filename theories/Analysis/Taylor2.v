(** Taylor's theorem to second order for maps [Rⁿ → R]. Let [f] have
    the gradient [D y] at every [y] near [x], let each partial
    [y ↦ D y j] have the gradient [H y j] there, and let the rows of
    [H] be continuous at [x]. Then
    [f (x + h) = f x + D x · h + ½ hᵀ H(x) h + o(|h|²)]:
    for every [ε > 0] the remainder is at most [ε |h|²] for [h] near
    [0]. The proof restricts to the line [t ↦ x + t h]. There
    [ψ t = D (x + t h) · h] has the derivative [hᵀ H(x + t h) h]
    (Analysis/LineDerivative), within [ε |h|²] of [c = hᵀ H(x) h], so
    Analysis/PartialIncrement's one-variable increment gives
    [|ψ t - ψ 0 - t c| ≤ ε |h|² |t|]; that bounds the derivative of
    [φ t = f (x + t h) - t ψ 0 - t² c / 2], and the increment once more
    gives [|φ 1 - φ 0| ≤ ε |h|²].

    Original; Spivak, *Calculus on Manifolds*, chapter 2, and Apostol,
    *Mathematical Analysis*, chapter 12 (theorem 12.14), for the
    statement.

    Contents:
    1. Quadratic forms of small matrices
    2. Along a line
    3. Taylor's theorem to second order

    Layer: Analysis.
    Dependencies: LineDerivative, ContinuousPartials, PartialIncrement,
    Gradient, DirectionalDerivative, VectorBounds, FrechetDerivative,
    Derivatives; Reals Axioms, Ring, Order, Inequalities, Abs, MinMax;
    Combinatorics ListSum; Algebra Module, FreeModule, Matrix,
    MatrixRing; LinearAlgebra DotProduct, EuclideanNorm, Semidefinite;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, OrderedSquares; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs MinMax.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm Semidefinite.
From Quince.Analysis Require Import Derivatives VectorBounds FrechetDerivative
  DirectionalDerivative Gradient PartialIncrement ContinuousPartials LineDerivative.

Local Open Scope hierarchy_scope.

(** The second-order remainder [f (x + h) - f x - g · h - ½ hᵀ A h]. *)
Definition taylor2_remainder {n : nat} (f : fvec (R := R) n -> R) (x g : fvec n)
  (A : matrix (R := R) n n) `{Funext} (h : fvec n) : R
  := f (x + h) - f x - dot g h - quad_form A h / 2.

Example taylor2_remainder_at `{Funext} {n : nat} (f : fvec (R := R) n -> R) (x g : fvec n)
  (A : matrix (R := R) n n) (h : fvec n)
  : taylor2_remainder f x g A h = f (x + h) - f x - dot g h - dot h (matrix_apply A h) / 2
  := idpath.

(** * 1. Quadratic forms of small matrices *)

Lemma sum_fin_minus (n : nat) (a b : Fin n -> R)
  : sum_fin n a - sum_fin n b = sum_fin n (fun i => a i - b i).
Proof.
  induction n as [| n IH].
  - change (0 - 0 = (0 : R)). ring_paths.
  - change (sum_fin n (fun k => a (inl k)) + a (inr tt) - (sum_fin n (fun k => b (inl k)) + b (inr tt))
            = sum_fin n (fun k => a (inl k) - b (inl k)) + (a (inr tt) - b (inr tt))).
    rewrite <- IH. ring_paths.
Qed.

Section Taylor2.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  Lemma quad_form_minus {n : nat} (A B : matrix (R := R) n n) (h : fvec n)
    : quad_form A h - quad_form B h = quad_form (fun i => A i - B i) h.
  Proof.
    unfold quad_form, dot, matrix_apply. rewrite sum_fin_minus. apply sum_fin_ext; intro i.
    assert (e : sum_fin n (fun l => A i l * h l) - sum_fin n (fun l => B i l * h l)
                = sum_fin n (fun l => (A i - B i) l * h l)).
    { rewrite sum_fin_minus. apply sum_fin_ext; intro l.
      change (A i l * h l - B i l * h l = (A i l - B i l) * h l). ring_paths. }
    rewrite <- e. ring_paths.
  Qed.

  Lemma quad_form_bound {n : nat} (M : matrix (R := R) n n) (h : fvec n) (e : R) (pe : 0 ≤ e)
    (hM : matrix_bound M ≤ e * e)
    : Rabs (quad_form M h) ≤ e * dot h h.
  Proof.
    unfold quad_form. set (u := matrix_apply M h). set (N := dot h h).
    pose proof (dot_self_nonneg h) as pN. change (0 ≤ N) in pN.
    pose proof (cauchy_schwarz h u) as cs. change (dot h u * dot h u ≤ N * dot u u) in cs.
    pose proof (matrix_apply_bound M h) as mb. change (dot u u ≤ matrix_bound M * N) in mb.
    pose proof (Rmult_le_compat_r _ _ _ pN hM) as k1.
    pose proof (Rmult_le_compat_l _ _ _ pN (Rle_trans _ _ _ mb k1)) as k2.
    apply abs_le_of_sq_le. { exact (Rmult_le_pos _ _ pe pN). }
    refine (Rle_rewrite_r _ (Rle_trans _ _ _ cs k2)). ring_paths.
  Qed.

  (** * 2. Along a line *)

  Theorem taylor2_line {n : nat} (f : fvec (R := R) n -> R) (x h : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (c eta : R)
    (hD : forall t, Rabs t ≤ 1 -> HasGradientAt f (line_point x h t) (D (line_point x h t)))
    (hH : forall t, Rabs t ≤ 1
          -> forall j, HasGradientAt (fun y => D y j) (line_point x h t) (H (line_point x h t) j))
    (hb : forall t, Rabs t ≤ 1 -> Rabs (quad_form (H (line_point x h t)) h - c) ≤ eta)
    : Rabs (f (x + h) - f x - dot (D x) h - c / 2) ≤ eta.
  Proof.
    assert (r1 : Rabs 1 = 1) by exact (Rabs_pos_eq _ (Rlt_le_incl _ _ Rlt_0_1)).
    assert (l0 : line_point x h 0 = x) by exact (add_scalar_zero x h).
    assert (l1 : line_point x h 1 = x + h).
    { apply path_forall; intro k. change (x k + 1 * h k = x k + h k). ring_paths. }
    assert (z1 : Rabs 0 ≤ 1).
    { rewrite (Rabs_pos_eq 0 (Rle_refl 0)). exact (Rlt_le_incl _ _ Rlt_0_1). }
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hb 0 z1)) as pη.
    (* [ψ t = D (x + t h) · h] has the derivative [hᵀ H h], within [η] of [c] *)
    set (psi := fun s => dot (D (line_point x h s)) h).
    assert (inner : forall t, Rabs t ≤ 1 -> Rabs (psi t - psi 0 - t * c) ≤ eta * Rabs t).
    { intros t ht.
      exact (segment_increment psi t c eta
               (fun s hs => (quad_form (H (line_point x h s)) h;
                             (line_deriv_grad D H x h s (hH s (Rle_trans _ _ _ hs ht)),
                              hb s (Rle_trans _ _ _ hs ht))))). }
    (* so [φ t = f (x + t h) - t ψ 0 - t² c / 2] has a derivative within [η] of [0] *)
    assert (db : forall s, Rabs s ≤ 1
              -> Rabs (psi s - psi 0 * 1 - c / 2 * (1 * s + s * 1) - 0) ≤ eta).
    { intros s hs.
      refine (Rle_trans _ _ _ (Rle_rewrite_l (ap Rabs _) (inner s hs)) _).
      - field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
      - exact (Rle_rewrite_r (Rmult_1_r eta) (Rmult_le_compat_l _ _ _ pη hs)). }
    pose proof (segment_increment
      (fun s => f (line_point x h s) - psi 0 * s - c / 2 * (s * s)) 1 0 eta
      (fun s hs =>
         let hs' := Rle_rewrite_r r1 hs in
         (psi s - psi 0 * 1 - c / 2 * (1 * s + s * 1);
          (derivable_pt_lim_minus _ _ s _ _
             (derivable_pt_lim_minus _ _ s _ _ (line_deriv f x h _ s (hD s hs'))
                (derivable_pt_lim_scal (psi 0) _ s _ (derivable_pt_lim_id s)))
             (derivable_pt_lim_scal (c / 2) _ s _
                (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_id s) (derivable_pt_lim_id s))),
           db s hs')))) as b.
    rewrite r1, Rmult_1_r in b. cbv beta in b. unfold psi in b. rewrite l0, l1 in b.
    refine (Rle_rewrite_r (Rmult_1_r eta) (Rle_rewrite_l (ap Rabs _) b)).
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  (** * 3. Taylor's theorem to second order *)

  Theorem taylor2 {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> HasGradientAt f (x + k) (D (x + k)))
    (hH : forall k, dot k k < r -> forall j, HasGradientAt (fun y => D y j) (x + k) (H (x + k) j))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    : forall eps, 0 < eps
      -> merely {d : R & prod (0 < d)
           (forall h, dot h h < d -> Rabs (taylor2_remainder f x (D x) (H x) h) ≤ eps * dot h h)}.
  Proof.
    intros eps pe.
    (* every row of [H] within [e' = ε² / (N + 1)] of its value at [x], [N] the dimension *)
    set (N := dot (ones n) (ones n)).
    pose proof (dot_self_nonneg (ones n)) as pN. change (0 ≤ N) in pN.
    assert (pN1 : 0 < N + 1).
    { refine (Rlt_le_trans _ 1 _ Rlt_0_1 _).
      exact (Rle_rewrite_l (Rplus_0_l 1) (Rplus_le_compat _ _ _ _ pN (Rle_refl 1))). }
    pose proof (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ pe pe) pN1) as pe'.
    set (e' := eps * eps / (N + 1)) in *.
    refine (Trunc_functor (-1) _
              (uniform_radius
                 (fun j d => forall k, dot k k < d
                    -> dot (H (x + k) j - H x j) (H (x + k) j - H x j) < e')
                 (fun j d d' _ le Pd k hk => Pd k (Rlt_le_trans _ _ _ hk le))
                 (fun j => hc j e' pe'))).
    intros [d0 [pd0 hd0]]. exists (Rmin r d0). refine (Rmin_pos _ _ pr pd0, fun h hh => _).
    (* the segment from [x] to [x + h] stays in both balls *)
    assert (near : forall t, Rabs t ≤ 1 -> dot (scalar t h) (scalar t h) < Rmin r d0).
    { intros t ht. rewrite dot_scalar_l, dot_scalar_r.
      pose proof (sq_le_of_abs_le _ _ ht) as q. rewrite Rmult_1_r in q.
      pose proof (Rmult_le_compat_r _ _ _ (dot_self_nonneg h) q) as q'. rewrite Rmult_1_l in q'.
      refine (Rle_lt_trans _ _ _ (Rle_rewrite_l _ q') hh). ring_paths. }
    assert (nr : forall t, Rabs t ≤ 1 -> dot (scalar t h) (scalar t h) < r)
      by exact (fun t ht => Rlt_le_trans _ _ _ (near t ht) (Rmin_l r d0)).
    assert (nd : forall t, Rabs t ≤ 1 -> dot (scalar t h) (scalar t h) < d0)
      by exact (fun t ht => Rlt_le_trans _ _ _ (near t ht) (Rmin_r r d0)).
    (* [e' N ≤ e' (N + 1) = ε²] *)
    assert (k1 : e' * N ≤ e' * (N + 1)).
    { refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe') _).
      exact (Rle_rewrite_l (Rplus_0_r N)
               (Rplus_le_compat _ _ _ _ (Rle_refl N) (Rlt_le_incl _ _ Rlt_0_1))). }
    assert (k2 : e' * (N + 1) = eps * eps).
    { unfold e'. field_paths. exact (Rlt_Req_neq' _ pN1). }
    rewrite k2 in k1.
    refine (taylor2_line f x h D H (quad_form (H x) h) (eps * dot h h)
              (fun t ht => hD _ (nr t ht)) (fun t ht => hH _ (nr t ht)) (fun t ht => _)).
    rewrite quad_form_minus. refine (quad_form_bound _ h eps (Rlt_le_incl _ _ pe) _).
    assert (ci : forall i, dot (H (line_point x h t) i - H x i) (H (line_point x h t) i - H x i)
                           ≤ e' * (1 * 1)).
    { intro i. refine (Rle_rewrite_r _ (Rlt_le_incl _ _ (hd0 i _ (nd t ht)))). ring_paths. }
    pose proof (sum_fin_le n _ _ ci) as s.
    rewrite <- (sum_fin_mult_l e' n (fun _ => 1 * 1)) in s.
    exact (Rle_trans _ _ _ s k1).
  Qed.

End Taylor2.
