(** Faà di Bruno's formula between normed spaces. For [f : E -> F] and
    [g : F -> G] with derivative towers [Df] and [Dg] of order [N]
    (Differential/DerivTower), the [n]-th derivative of [g ∘ f] at [x]
    is the sum, over the set partitions [p] of [Fin n] that [setparts]
    lists, of [Dg |p| (f x)] composed with [Df |B| x] on each block [B]
    of [p]: [fdb_bml n x], the sum of [fdb_bml_level n j x] over the
    numbers [j] of blocks. These sums form a tower of [g ∘ f] of order
    [N] ([faa_di_bruno_tower]). The derivative of [fdb_bml k] at [x]
    needs the towers' derivatives only at [x] and at [f x]
    ([fdb_bml_fderiv_at]).

    The proof is Hardy's induction. Differential/FaaDiBrunoTerm gives
    the derivative of the term of one partition, the terms of [sp_new p]
    and of each [sp_ins p b]; Differential/FaaDiBrunoReal's
    [setparts_sum_range] says that these, summed over the partitions of
    [k] elements, are the terms of the partitions of [k + 1] elements. A
    finite sum of maps into [L^k(E, F)] has the sum of their derivatives
    as its derivative, curried as in a tower ([fderiv_bml_list_sum],
    [fderiv_bml_sum_range]).

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Written here, following Hardy, "Combinatorics of Partial
    Derivatives", Electron. J. Combin. 13 (2006) #R1, arXiv
    math/0601149v1: Proposition 1 (section 2) for the statement and its
    proof (section 3) for the induction, both read in the arXiv source.
    Hardy's statement is for scalar [y] and [f], with partial
    derivatives in distinct variables [x₁, …, xₙ]; here the variables
    are the arguments of a bounded multilinear map, and [f] and [g] are
    maps between normed spaces with towers of order [N], a
    differentiability hypothesis Hardy does not state.

    Contents:
    1. Derivatives of finite sums
    2. The sums over partitions
    3. The formula
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List Operations Notations Monoid RangeSum.
From Quince.Reals Require Import Axioms Abs.
From Quince.Combinatorics Require Import ListSum ListSumMap SetPartition.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedMultilinearSpace
  BoundedMultilinearCurry.
From Quince.Differential Require Import FDeriv FDerivMultilinear DerivTower FaaDiBrunoReal
  FaaDiBrunoTerm.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Derivatives of finite sums *)

Section Sums.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    (nE : E -> R) (nF : F -> R) {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** A sum over a list of maps into [L^k(E, F)], each with the
      derivative [X i] curried in its last argument, has the sum of the
      [X i] as its derivative. *)
  Lemma fderiv_bml_list_sum {k : nat} {I : Type} (T : I -> E -> L k) (X : I -> L k.+1)
    (x : E) (l : list I)
    (hT : forall i, HasFDerivAt nE (bml_norm nE nF) (T i) x (bml_curry Rabs nE nF (X i)))
    : HasFDerivAt nE (bml_norm nE nF) (fun y => list_sum (list_map (fun i => T i y) l)) x
        (bml_curry Rabs nE nF (list_sum (list_map X l))).
  Proof.
    induction l as [| i l IH].
    - refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun h => _)
                (fderiv_const nE (bml_norm nE nF) (0 : L k) x)).
      refine (path_bounded_multilinear Rabs nE nF k _ _ (fun vs => _)); reflexivity.
    - refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun h => _)
                (fderiv_plus nE (bml_norm nE nF) _ _ x _ _ (hT i) IH)).
      refine (path_bounded_multilinear Rabs nE nF k _ _ (fun vs => _)); reflexivity.
  Qed.

  (** The same for a sum over [j < N]. *)
  Lemma fderiv_bml_sum_range {k : nat} (T : nat -> E -> L k) (X : nat -> L k.+1)
    (x : E) (N : nat)
    (hT : forall j, (j < N)%nat
                    -> HasFDerivAt nE (bml_norm nE nF) (T j) x (bml_curry Rabs nE nF (X j)))
    : HasFDerivAt nE (bml_norm nE nF) (fun y => sum_range (fun j => T j y) N) x
        (bml_curry Rabs nE nF (sum_range X N)).
  Proof.
    induction N as [| N IH].
    - refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun h => _)
                (fderiv_const nE (bml_norm nE nF) (0 : L k) x)).
      refine (path_bounded_multilinear Rabs nE nF k _ _ (fun vs => _)); reflexivity.
    - refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath) (fun h => _)
                (fderiv_plus nE (bml_norm nE nF) _ _ x _ _
                   (IH (fun j hj => hT j (leq_succ_r hj))) (hT N (leq_refl _)))).
      refine (path_bounded_multilinear Rabs nE nF k _ _ (fun vs => _)); reflexivity.
  Qed.
End Sums.

Section Formula.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
    {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    {hG : IsNormedModule G Rabs nG}.
  Context (f : E -> F) (Df : forall k : nat, E -> BoundedMultilinear R nE nF k)
    (Dg : forall k : nat, F -> BoundedMultilinear R nF nG k).

  Local Notation term := (fdb_bml_term nE nF nG f Df Dg).

  (** * 2. The sums over partitions *)

  (** The terms of the partitions of [n] elements into [j] blocks. *)
  Definition fdb_bml_level (n j : nat) (x : E) : BoundedMultilinear R nE nG n
    := list_sum (list_map (fun p => term p x) (setparts n j)).

  (** The terms of every partition of [n] elements, into [0] to [n]
      blocks. *)
  Definition fdb_bml (n : nat) (x : E) : BoundedMultilinear R nE nG n
    := sum_range (fun j => fdb_bml_level n j x) n.+1.

  (** * 3. The formula *)

  (** The derivative of [fdb_bml k] at [x] is [fdb_bml (k + 1) x],
      curried in its last argument, if [f] has the derivative
      [v ↦ Df 1 x (v)] at [x] and, below [N > k], each [Df i] the
      derivative [Df (i + 1)] at [x] and each [Dg i] the derivative
      [Dg (i + 1)] at [f x]. *)
  Theorem fdb_bml_fderiv_at (N : nat) (x : E)
    (hf0 : HasFDerivAt nE nF f x (fun v => Df 1%nat x (fun _ => v)))
    (hf : forall i, (i < N)%nat
                    -> HasFDerivAt nE (bml_norm nE nF) (Df i) x (bml_curry Rabs nE nF (Df (S i) x)))
    (hg : forall i, (i < N)%nat
                    -> HasFDerivAt nF (bml_norm nF nG) (Dg i) (f x)
                         (bml_curry Rabs nF nG (Dg (S i) (f x))))
    (k : nat) (hk : (k < N)%nat)
    : HasFDerivAt nE (bml_norm nE nG) (fdb_bml k) x (bml_curry Rabs nE nG (fdb_bml k.+1 x)).
  Proof.
    refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath)
              (fun h => ap (fun Z => bml_curry Rabs nE nG Z h)
                          (setparts_sum_range k (fun j p => term p x)))
              (fderiv_bml_sum_range nE nG _ _ x k.+1 (fun j _ => _))).
    refine (fderiv_ext _ _ _ _ _ _ _ (fun _ => idpath)
              (fun h => ap (fun Z => bml_curry Rabs nE nG Z h) (list_sum_map_plus _ _ _))
              (fderiv_bml_list_sum nE nG _ _ x _ (fun p => _))).
    apply fdb_bml_term_fderiv.
    - exact hf0.
    - exact (hg _ (leq_trans (leq_succ (setpart_le p)) hk)).
    - intro b. exact (hf _ (leq_trans (leq_succ (length_sp_blocks_le p b)) hk)).
  Qed.

  (** Below the order of the towers, the derivative of [fdb_bml k] is
      [fdb_bml (k + 1)], curried in its last argument. *)
  Corollary fdb_bml_fderiv (N : nat) (g : F -> G)
    (hDf : IsDerivTower nE nF N f Df) (hDg : IsDerivTower nF nG N g Dg)
    (k : nat) (x : E) (hk : (k < N)%nat)
    : HasFDerivAt nE (bml_norm nE nG) (fdb_bml k) x (bml_curry Rabs nE nG (fdb_bml k.+1 x)).
  Proof.
    destruct N as [| N]; [destruct (not_lt_zero_r _ hk) |].
    exact (fdb_bml_fderiv_at N.+1 x (derivtower_one nE nF N f Df hDf x)
             (fun i hi => snd hDf i x hi) (fun i hi => snd hDg i (f x) hi) k hk).
  Qed.

  (** At order [0] the sum is [Dg 0 (f x)]. *)
  Lemma fdb_bml_zero (x : E) : bml0_eval nE nG (fdb_bml 0%nat x) = bml0_eval nF nG (Dg 0%nat (f x)).
  Proof.
    unfold bml0_eval, fdb_bml, fdb_bml_level.
    cbn [sum_range fold_range setparts list_map list_sum fold_list fold_right].
    change (0 + (term sp_nil x fin_zero_vec + 0) = Dg 0%nat (f x) fin_zero_vec).
    rewrite (monoid_unit_l (op := plus) (unit := zero)),
      (monoid_unit_r (op := plus) (unit := zero)).
    exact (bml0_eval_at nF nG (Dg 0%nat (f x)) _).
  Qed.

  (** Hardy's Proposition 1: towers of order [N] of [f] and [g] give one
      of [g ∘ f], with [fdb_bml k] its [k]-th derivative. *)
  Theorem faa_di_bruno_tower (N : nat) (g : F -> G)
    (hDf : IsDerivTower nE nF N f Df) (hDg : IsDerivTower nF nG N g Dg)
    : IsDerivTower nE nG N (fun x => g (f x)) fdb_bml.
  Proof.
    split.
    - intro x. exact (fdb_bml_zero x @ fst hDg (f x)).
    - intros k x hk. exact (fdb_bml_fderiv N g hDf hDg k x hk).
  Qed.
End Formula.

(** * 4. Examples *)

Section Examples.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R)
    (Df Dg : forall k : nat, R -> BoundedMultilinear R Rabs Rabs k) (x : R).

  (** [Fin 2] has one partition into one block, [{1, 2}], which comes
      from [{1}] by adding [2] to its block. *)
  Example fdb_bml_level_two_one
    : fdb_bml_level Rabs Rabs Rabs f Df Dg 2%nat 1%nat x
      = fdb_bml_term Rabs Rabs Rabs f Df Dg (sp_ins (sp_new sp_nil) (inr tt)) x + 0
    := idpath.

  (** The first derivative has the one partition of [Fin 1], with one
      block. *)
  Example fdb_bml_one
    : fdb_bml Rabs Rabs Rabs f Df Dg 1%nat x
      = 0 + 0 + (fdb_bml_term Rabs Rabs Rabs f Df Dg (sp_new sp_nil) x + 0)
    := idpath.
End Examples.
