(** Weak limits in an inner product space: [u n ⇀ x] when
    [⟨z, u n⟩ → ⟨z, x⟩] for every [z]. A weak limit is unique, since a
    vector is fixed by its inner products ([inner_ext]); a subsequence
    has the same weak limit; and a bound on the norms passes to the
    weak limit, by testing against the limit itself:
    [‖x‖² = lim ⟨x, u n⟩ ≤ ‖x‖ M]. A dense sequence ([IsDenseSeq]) is
    the separability that weak compactness ([WeakCompact]) asks for.

    Original, following T. Schmidt, "Calculus of Variations", lecture
    notes, Universität Hamburg, version of 2020-03-09, section 2.3,
    p. 30, which works with weak convergence in a reflexive Banach
    space; here the space is an inner product space and a functional is
    [⟨z, -⟩], as Riesz's theorem allows in a Hilbert space.

    Contents:
    1. Weak limits
    2. Uniqueness and subsequences
    3. The norm bound
    4. Dense sequences

    Layer: Differential.
    Dependencies: Topology InnerNorm, LinearFunctional; LinearAlgebra
    InnerProduct, DotProduct, EuclideanNorm; Algebra Module, FreeModule;
    Analysis Sequences, LimitOrder, MonotoneSubsequence; Reals Axioms,
    Derived, Inequalities, Abs; Hierarchy Operations, Notations, Fin;
    HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Hierarchy Require Import Fin.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences LimitOrder MonotoneSubsequence.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm LinearFunctional.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** * 1. Weak limits *)

Section WeakLimit.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition weak_lim (u : nat -> V) (x : V) : Type
    := forall z : V, Un_cv (fun n => ip z (u n)) (ip z x).

  (** A constant sequence converges weakly to its value. *)
  Lemma weak_lim_const (x : V) : weak_lim (fun _ => x) x.
  Proof. intro z; exact (Un_cv_const _). Qed.

  (** * 2. Uniqueness and subsequences *)

  Lemma weak_lim_unique (u : nat -> V) (x y : V)
    : weak_lim u x -> weak_lim u y -> x = y.
  Proof.
    intros hx hy; apply (inner_ext ip); intro z.
    exact (inner_sym ip x z @ UL_sequence _ _ _ (hx z) (hy z) @ (inner_sym ip y z)^).
  Qed.

  Lemma weak_lim_subseq (u : nat -> V) (x : V) (φ : nat -> nat)
    : increasing_index φ -> weak_lim u x -> weak_lim (fun n => u (φ n)) x.
  Proof.
    intros hφ hx z.
    exact (Un_cv_subseq (fun n => ip z (u n)) _ φ (increasing_index_ge φ hφ) (hx z)).
  Qed.

  (** * 3. The norm bound *)

  Lemma weak_lim_norm_le (u : nat -> V) (x : V) (M : R)
    (hb : forall n, inner_norm ip (u n) ≤ M)
    : weak_lim u x -> inner_norm ip x ≤ M.
  Proof.
    intro hx.
    assert (h1 : inner_norm ip x * inner_norm ip x ≤ inner_norm ip x * M).
    { rewrite (inner_norm_square ip x).
      apply (Un_cv_le_const _ _ _ (hx x)); intro n.
      exact (Rle_trans _ _ _ (inner_le_norm ip x (u n))
               (Rmult_le_compat_l _ _ _ (inner_norm_nonneg ip x) (hb n))). }
    destruct (Rle_lt_dec (inner_norm ip x) M) as [l | g]; [exact l|].
    assert (hM : 0 ≤ M)
      by exact (Rle_trans _ _ _ (inner_norm_nonneg ip (u 0%nat)) (hb 0%nat)).
    assert (hx0 : 0 < inner_norm ip x) by exact (Rle_lt_trans _ _ _ hM g).
    pose proof (Rmult_lt_compat_r _ _ _ hx0 g) as h2.
    rewrite (Rmult_comm M) in h2.
    exact (Empty_rec (Rlt_not_le _ _ h2 h1)).
  Qed.

  (** * 4. Dense sequences *)

  Definition IsDenseSeq (e : nat -> V) : Type
    := forall (x : V) (eps : R), 0 < eps
       -> merely {k : nat & inner_norm ip (x - e k) < eps}.

End WeakLimit.

(** On the line, with the product as inner product. *)
Example weak_lim_line : weak_lim (V := R) mult (fun _ => 1) 1.
Proof. exact (weak_lim_const _ _). Qed.

(** In [R]⁰ the zero sequence is dense, since every vector is zero. *)
Example isdenseseq_fvec0 `{Funext} : IsDenseSeq (V := fvec 0) dot (fun _ => zero).
Proof.
  intros x eps he; apply tr; exists 0%nat.
  assert (p : x - zero = zero) by exact (path_forall _ _ (fun i : Fin 0 => match i with end)).
  rewrite p; exact (Rlt_rewrite_l (@inner_norm_zero _ _ _ _ _ dot isinnerproduct_dot)^ he).
Qed.
