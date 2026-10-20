(** A map [Rⁿ → R] whose partial derivatives exist near [x] and are
    continuous at [x] has the vector of those partials as its gradient
    at [x]: Spivak's theorem 2-8. Write [D y] for the vector of partials
    at [y]. Given [ε], continuity of [D] at [x]
    (Analysis/FrechetDerivative's [continuous_at_vec]) makes every
    [D y j] within [η] of [D x j] on a ball, and on a ball every box
    [{y | |y j - x j| ≤ |h j|}] lies, so Analysis/PartialIncrement bounds
    the remainder [|f (x + h) - f x - dot (D x) h|] by [η Σ |h j|]. By
    Cauchy-Schwarz against the vector of ones, [(Σ |h j|)² ≤ N |h|²]
    with [N = n], so the squared remainder is at most [η² N |h|²], and
    [η = min 1 (ε / (N + 1))] makes that at most [ε |h|²]. A map into
    [Rᵐ] is handled coordinate by coordinate: a common radius for the
    [m] coordinates comes by induction on [m].

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (theorem
    2-8), for the statement and the argument.

    Contents:
    1. Squares and boxes
    2. The sum of the coordinates against the norm
    3. Continuous partials give the gradient
    4. Maps into [Rᵐ], coordinate by coordinate

    Layer: Analysis.
    Dependencies: PartialIncrement, Gradient, DirectionalDerivative,
    VectorBounds, FrechetDerivative, Derivatives; Reals Axioms, Ring,
    Order, Inequalities, Abs, AbsTriangle, MinMax; Combinatorics
    ListSum, FiniteSumRing; Algebra Module, ModuleHom, FreeModule, Matrix, MatrixRing;
    LinearAlgebra DotProduct, EuclideanNorm; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, Field, OrderedRing, OrderedField,
    OrderedSquares; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives VectorBounds FrechetDerivative
  DirectionalDerivative Gradient PartialIncrement.

Local Open Scope hierarchy_scope.

(** * 1. Squares and boxes *)

Lemma sq_abs (a : R) : a * a = Rabs a * Rabs a.
Proof. exact ((Rabs_pos_eq _ (Rle_0_sqr a))^ @ Rabs_mult a a). Qed.

Lemma sq_le_of_abs_le (a b : R) (h : Rabs a ≤ b) : a * a ≤ b * b.
Proof.
  rewrite sq_abs.
  pose proof (Rabs_pos a) as p.
  exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ p h)
           (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ p h) h)).
Qed.

Lemma sq_le_of_abs_le_abs (a b : R) (h : Rabs a ≤ Rabs b) : a * a ≤ b * b.
Proof. rewrite (sq_abs b). exact (sq_le_of_abs_le a _ h). Qed.

Lemma box_dot_le {n : nat} (x h y : fvec (R := R) n) (hy : in_box x h y)
  : dot (y - x) (y - x) ≤ dot h h.
Proof. exact (sum_fin_le n _ _ (fun j => sq_le_of_abs_le_abs _ _ (hy j))). Qed.

(** * 2. The sum of the coordinates against the norm *)

Definition ones (n : nat) : fvec (R := R) n := fun _ => 1.

Example ones_at (n : nat) (j : Fin n) : ones n j = 1 := idpath.

Lemma abs_sum_sq `{Funext} {n : nat} (h : fvec (R := R) n)
  : sum_fin n (fun j => Rabs (h j)) * sum_fin n (fun j => Rabs (h j))
    ≤ dot (ones n) (ones n) * dot h h.
Proof.
  pose proof (cauchy_schwarz (fun j => Rabs (h j)) (ones n)) as cs.
  assert (e1 : dot (fun j => Rabs (h j)) (ones n) = sum_fin n (fun j => Rabs (h j))).
  { exact (sum_fin_ext n _ _ (fun j => Rmult_1_r _)). }
  assert (e2 : dot (fun j => Rabs (h j)) (fun j => Rabs (h j)) = dot h h).
  { exact (sum_fin_ext n _ _ (fun j => (sq_abs (h j))^)). }
  rewrite e1, e2 in cs. exact (Rle_rewrite_r (Rmult_comm _ _) cs).
Qed.

(** * 3. Continuous partials give the gradient *)

Section ContinuousPartials.

  Context `{ExcludedMiddle} `{Funext}.

  Theorem continuous_partials_gradient {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> forall j, rpartial f (x + k) j (D (x + k) j))
    (hc : continuous_at_vec D x)
    : HasGradientAt f x (D x).
  Proof.
    refine (_, _).
    intros eps pe.
    set (N := dot (ones n) (ones n)).
    pose proof (dot_self_nonneg (ones n)) as pN. change (0 ≤ N) in pN.
    assert (pN1 : 0 < N + 1).
    { refine (Rlt_le_trans _ 1 _ Rlt_0_1 _).
      exact (Rle_rewrite_l (Rplus_0_l 1) (Rplus_le_compat _ _ _ _ pN (Rle_refl 1))). }
    set (eta := Rmin 1 (eps / (N + 1))).
    pose proof (Rmin_pos _ _ Rlt_0_1 (Rdiv_pos _ _ pe pN1)) as pη. change (0 < eta) in pη.
    refine (Trunc_functor (-1) _ (hc (eta * eta) (Rmult_lt_0_compat _ _ pη pη))).
    intros [d [pd hd]].
    exists (Rmin r d). refine (Rmin_pos _ _ pr pd, fun h hh => _).
    (* the box of [h] lies in the ball of radius [min r d] *)
    assert (near : forall y, in_box x h y -> dot (y - x) (y - x) < Rmin r d).
    { intros y hy. exact (Rle_lt_trans _ _ _ (box_dot_le x h y hy) hh). }
    assert (yx : forall y, x + (y - x) = y).
    { intro y. apply path_forall; intro i. change (x i + (y i - x i) = y i). ring_paths. }
    assert (hD' : forall y, in_box x h y -> forall j, rpartial f y j (D y j)).
    { intros y hy j.
      exact (transport (fun w => rpartial f w j (D w j)) (yx y)
               (hD (y - x) (Rlt_le_trans _ _ _ (near y hy) (Rmin_l _ _)) j)). }
    assert (hb : forall y, in_box x h y -> forall j, Rabs (D y j - D x j) ≤ eta).
    { intros y hy j.
      pose proof (hd (y - x) (Rlt_le_trans _ _ _ (near y hy) (Rmin_r _ _))) as q.
      rewrite yx in q.
      pose proof (Rle_lt_trans _ _ _ (coord_sq_le (D y - D x) j) q) as q1.
      change ((D y j - D x j) * (D y j - D x j) < eta * eta) in q1.
      exact (abs_le_of_sq_le _ _ (Rlt_le_incl _ _ pη) (Rlt_le_incl _ _ q1)). }
    (* the remainder is at most [η Σ |h j|], so its square at most [η² N |h|²] *)
    pose proof (partial_increment n f x h (D x) eta D hD' hb) as inc.
    rewrite dot_vec1.
    change ((f (x + h) - f x - dot (D x) h) * (f (x + h) - f x - dot (D x) h) ≤ eps * dot h h).
    set (q := f (x + h) - f x - dot (D x) h) in *.
    set (S := sum_fin n (fun j => Rabs (h j))) in *.
    pose proof (sq_le_of_abs_le _ _ inc) as s1.
    pose proof (abs_sum_sq h) as s2. change (S * S ≤ N * dot h h) in s2.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr eta) s2) as s3.
    assert (e3 : eta * S * (eta * S) = eta * eta * (S * S)) by ring_paths.
    rewrite e3 in s1.
    pose proof (Rle_trans _ _ _ s1 s3) as s4.
    (* [η² N ≤ η N ≤ η (N + 1) ≤ ε] *)
    assert (k : eta * eta * N ≤ eps).
    { pose proof (Rlt_le_incl _ _ pη) as pη'.
      pose proof (Rmult_le_compat_l _ _ _ pη' (Rmin_l 1 (eps / (N + 1)))) as k1.
      change (eta * eta ≤ eta * 1) in k1. rewrite Rmult_1_r in k1.
      pose proof (Rmult_le_compat_r _ _ _ pN k1) as k2.
      assert (k3 : eta * N ≤ eta * (N + 1)).
      { refine (Rmult_le_compat_l _ _ _ pη' _).
        exact (Rle_rewrite_l (Rplus_0_r N)
                 (Rplus_le_compat _ _ _ _ (Rle_refl N) (Rlt_le_incl _ _ Rlt_0_1))). }
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pN1) (Rmin_r 1 (eps / (N + 1))))
        as k4.
      change (eta * (N + 1) ≤ eps / (N + 1) * (N + 1)) in k4.
      assert (k5 : eps / (N + 1) * (N + 1) = eps).
      { field_paths. exact (Rlt_Req_neq' _ pN1). }
      rewrite k5 in k4.
      exact (Rle_trans _ _ _ k2 (Rle_trans _ _ _ k3 k4)). }
    pose proof (Rmult_le_compat_r _ _ _ (dot_self_nonneg h) k) as s5.
    refine (Rle_trans _ _ _ s4 (Rle_rewrite_l _ s5)). ring_paths.
  Qed.

  (** * 4. Maps into [Rᵐ], coordinate by coordinate *)

  (** Finitely many radii have a common one. *)
  Lemma uniform_radius {m : nat} (P : Fin m -> R -> Type)
    (mono : forall i d d', 0 < d' -> d' ≤ d -> P i d -> P i d')
    (hP : forall i, merely {d : R & prod (0 < d) (P i d)})
    : merely {d : R & prod (0 < d) (forall i, P i d)}.
  Proof.
    induction m as [| m IH].
    - apply tr. exists 1. refine (Rlt_0_1, _). intros [].
    - refine (Trunc_rec _ (IH (fun i => P (inl i)) (fun i => mono (inl i))
                             (fun i => hP (inl i)))).
      intros [d1 [p1 h1]].
      refine (Trunc_functor (-1) _ (hP (inr tt))). intros [d2 [p2 h2]].
      pose proof (Rmin_pos _ _ p1 p2) as p.
      exists (Rmin d1 d2). refine (p, _). intros [i | []].
      + exact (mono _ _ _ p (Rmin_l _ _) (h1 i)).
      + exact (mono _ _ _ p (Rmin_r _ _) h2).
  Qed.

  (** A map whose coordinates have the rows of [J] as gradients has the
      derivative [J]. *)
  Theorem deriv_of_coordinates {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (J : matrix (R := R) m n)
    (hf : forall i, HasGradientAt (fun y => f y i) x (J i))
    : HasDerivativeAt f x (matrix_apply J).
  Proof.
    refine (_, _). intros eps pe.
    set (M := dot (ones m) (ones m)).
    pose proof (dot_self_nonneg (ones m)) as pM. change (0 ≤ M) in pM.
    assert (pM1 : 0 < M + 1).
    { refine (Rlt_le_trans _ 1 _ Rlt_0_1 _).
      exact (Rle_rewrite_l (Rplus_0_l 1) (Rplus_le_compat _ _ _ _ pM (Rle_refl 1))). }
    pose proof (Rdiv_pos _ _ pe pM1) as pe'. set (e' := eps / (M + 1)) in *.
    refine (Trunc_functor (-1) _
              (uniform_radius
                 (fun i d => forall h, dot h h < d
                    -> dot (remainder (as_vec1 (fun y => f y i)) x (grad_map (J i)) h)
                           (remainder (as_vec1 (fun y => f y i)) x (grad_map (J i)) h)
                       ≤ e' * dot h h)
                 (fun i d d' _ le Pd h hh => Pd h (Rlt_le_trans _ _ _ hh le))
                 (fun i => snd (hf i) e' pe'))).
    intros [d [pd hd]]. exists d. refine (pd, fun h hh => _).
    set (rr := remainder f x (matrix_apply J) h).
    assert (ci : forall i, rr i * rr i ≤ e' * dot h h * (1 * 1)).
    { intro i. pose proof (hd i h hh) as q. rewrite dot_vec1 in q.
      refine (Rle_rewrite_r _ q). ring_paths. }
    pose proof (sum_fin_le m _ _ ci) as s.
    rewrite <- (sum_fin_mult_l (e' * dot h h) m (fun _ => 1 * 1)) in s.
    change (dot rr rr ≤ e' * dot h h * M) in s.
    refine (Rle_trans _ _ _ s _).
    (* [e' M ≤ e' (M + 1) = ε] *)
    assert (k1 : e' * M ≤ e' * (M + 1)).
    { refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe') _).
      exact (Rle_rewrite_l (Rplus_0_r M)
               (Rplus_le_compat _ _ _ _ (Rle_refl M) (Rlt_le_incl _ _ Rlt_0_1))). }
    assert (k2 : e' * (M + 1) = eps).
    { unfold e'. field_paths. exact (Rlt_Req_neq' _ pM1). }
    rewrite k2 in k1.
    pose proof (Rmult_le_compat_r _ _ _ (dot_self_nonneg h) k1) as k3.
    refine (Rle_rewrite_l _ k3). ring_paths.
  Qed.

  (** Spivak's theorem 2-8: partials that exist near [x] and are
      continuous at [x] give the derivative, the Jacobian of the
      partials at [x]. *)
  Corollary continuous_partials_deriv {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (D : fvec n -> matrix (R := R) m n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r
          -> forall i j, rpartial (fun y => f y i) (x + k) j (D (x + k) i j))
    (hc : forall i, continuous_at_vec (fun y => D y i) x)
    : HasDerivativeAt f x (matrix_apply (D x)).
  Proof.
    apply deriv_of_coordinates. intro i.
    exact (continuous_partials_gradient (fun y => f y i) x (fun y => D y i) r pr
             (fun k hk j => hD k hk i j) (hc i)).
  Qed.

End ContinuousPartials.
