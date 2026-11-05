(** Continuity of the determinant. A product of real maps continuous at
    [x] is continuous at [x] (Analysis/ContinuityVec's
    [continuous_at_vec_scale] in [R¹], then induction on the number of
    factors), so each term [sign σ Πᵢ M z i (σ i)] of the Leibniz formula
    is; [det] is the finite sum of these terms along an enumeration of
    the permutations ([fsum_enum]), so [z ↦ det (M z)] is continuous at
    [x] when every row [z ↦ M z i] is ([continuous_at_vec_det]).
    Differential/DiffeoGood uses it for [z ↦ det (Dg z)]. Example: the
    determinant of a constant matrix is continuous.

    Original.

    Layer: Analysis.
    Dependencies: ContinuityVec, FrechetDerivative; LinearAlgebra
    Determinant, PermSum; Algebra FreeModule, Matrix; Combinatorics
    FiniteType, FiniteTypes, FiniteSum, ListSum; Reals Axioms, Derived;
    Hierarchy FinSets, Operations, Notations, Orders; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived.
From Quince.Combinatorics Require Import FiniteType FiniteTypes ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import PermSum Determinant.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec.

Local Open Scope hierarchy_scope.

Section ContinuityDet.

  Context `{Funext}.

  (** * 1. Products *)

  (** A finite product of real maps continuous at [x] is continuous at
      [x]. *)
  Lemma continuous_at_vec_prod_fin {n k : nat} (F : Fin k -> fvec (R := R) n -> R)
    (x : fvec n) (cF : forall l, continuous_at_vec (fun z (_ : Fin 1) => F l z) x)
    : continuous_at_vec (fun z (_ : Fin 1) => prod_fin k (fun l => F l z)) x.
  Proof.
    induction k as [| k IH]; [exact (continuous_at_vec_const (fun _ => 1) x)|].
    exact (continuous_at_vec_scale (fun z => prod_fin k (fun l => F (inl l) z))
             (fun z _ => F (inr tt) z) x
             (IH (fun l => F (inl l)) (fun l => cF (inl l))) (cF (inr tt))).
  Qed.

  (** * 2. The determinant *)

  (** [z ↦ det (M z)] is continuous at [x] when every row of [M] is. *)
  Theorem continuous_at_vec_det {n m : nat} (M : fvec (R := R) m -> matrix (R := R) n n)
    (x : fvec m) (cM : forall i, continuous_at_vec (fun z => M z i) x)
    : continuous_at_vec (fun z (_ : Fin 1) => det (M z)) x.
  Proof.
    pose proof (merely_equiv_fin (Fin n <~> Fin n)) as e. strip_truncations.
    assert (p : (fun z (_ : Fin 1) => det (M z))
                = (fun z _ => sum_fin _ (fun k => leibniz_term (M z) (e^-1 k)))).
    { apply path_forall; intro z. apply path_forall; intros _. exact (fsum_enum _ e _). }
    rewrite p. refine (continuous_at_vec_sum (fun k z _ => leibniz_term (M z) (e^-1 k)) x _).
    intros k. unfold leibniz_term.
    refine (continuous_at_vec_scale (fun _ => sign_ring (e^-1 k)) _ x
              (continuous_at_vec_const _ x) _).
    exact (continuous_at_vec_prod_fin (fun i z => M z i (e^-1 k i)) x
             (fun i => continuous_at_vec_coord (fun z => M z i) x _ (cM i))).
  Qed.

End ContinuityDet.

(** * 3. Examples *)

Example continuous_at_vec_det_const `{Funext} {n m : nat} (A : matrix (R := R) n n)
  (x : fvec (R := R) m)
  : continuous_at_vec (fun _ (_ : Fin 1) => det A) x
  := continuous_at_vec_det (fun _ => A) x (fun i => continuous_at_vec_const (A i) x).
