(** A sequence of deflations of a compact self-adjoint [T]: maps [D_n]
    with [D_0 = T], top eigenpairs [(e_n, λ_n)] of [D_n], and
    [D_{n+1} = deflate D_n e_n λ_n]. Then [D_n f] is [T f] minus the
    partial sum [Σ_{j<n} λ_j ⟨f, e_j⟩ e_j] ([stage_remainder]), the
    [e_n] are orthogonal ([stage_orthogonal]) eigenvectors of [T]
    ([stage_eigen]), and [|λ_n|] decreases ([stage_decrease]); together,
    an eigen system ([IsEigenSystem], [stage_eigen_system]). Such a
    sequence exists, by dependent choice ([stage_sequence_exists]).

    Written here. Axler, *Measure, Integration & Real Analysis* (2020),
    10.106, p. 329, applies 10.99 once, to the restriction of [T] to the
    orthogonal complement of the span of all its eigenvectors, which is
    invariant by 10.102 (p. 327). Here 10.99 is applied once for each
    [n], to [D_n], which agrees with [T] on the orthogonal complement of
    [e_0, …, e_{n−1}] and is [0] on those vectors. The choices are made
    by dependent choice at the states [(D_n, (e_n, λ_n))].

    Contents:
    1. Eigen systems
    2. The partial sums
    3. Orthogonality and eigenvectors
    4. Existence
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import SpectralDeflation.
From Quince.Functional Require Import SpectralTopEigen.

Local Open Scope hierarchy_scope.

Section EigenSystem.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Local Notation nrm := (inner_norm ip).

  (** * 1. Eigen systems *)

  (** Orthogonal eigenvectors [e_k] of [T] for [λ_k], of norm [1] when
      [λ_k ≠ 0] and [0] when [λ_k = 0], with [|λ_k|] decreasing. *)
  Definition IsEigenSystem (T : V -> V) (e : nat -> V) (lam : nat -> R) : Type
    := (forall k, T (e k) = scalar (lam k) (e k))
       * (forall j k, j <> k -> ip (e j) (e k) = 0)
       * (forall k, lam k <> 0 -> nrm (e k) = 1)
       * (forall k, lam k = 0 -> e k = 0)
       * (forall k, Rabs (lam (S k)) ≤ Rabs (lam k)).

  (** The partial sum [Σ_{j<n} λ_j ⟨f, e_j⟩ e_j]. *)
  Definition eigen_partial (e : nat -> V) (lam : nat -> R) (f : V) (n : nat) : V
    := sum_range (fun j => scalar (lam j * ip f (e j)) (e j)) n.

  Context (T : V -> V) (D : nat -> V -> V) (e : nat -> V) (lam : nat -> R)
    (hD0 : D 0%nat = T) (stage : forall n, IsSpectralStage ip (D n))
    (top : forall n, IsTopEigen ip (D n) (e n) (lam n))
    (next : forall n, D (S n) = deflate ip (D n) (e n) (lam n)).

  (** * 2. The partial sums *)

  (** [D_n f = T f − Σ_{j<n} λ_j ⟨f, e_j⟩ e_j]. *)
  Lemma stage_remainder (f : V) (n : nat) : D n f = T f - eigen_partial e lam f n.
  Proof.
    pose proof (inner_module (ip := ip)). induction n as [| n IH].
    - rewrite hD0. unfold eigen_partial. cbn.
      rewrite (group_inv_unit (op := plus) (unit := zero)). exact (monoid_unit_r _)^.
    - rewrite next. unfold deflate. rewrite IH. unfold eigen_partial.
      rewrite sum_range_succ, (abgroup_inv_op (op := plus)). exact (sg_assoc _ _ _)^.
  Qed.

  Lemma sum_range_zero_below (g : nat -> V) (n : nat)
      (hg : forall j, (j < n)%nat -> g j = 0)
    : sum_range g n = 0.
  Proof.
    pose proof (inner_module (ip := ip)). induction n as [| n IH]; [reflexivity |].
    rewrite sum_range_succ, (IH (fun j l => hg j (leq_succ_r l))), (hg n (leq_refl _)).
    exact (monoid_unit_l 0).
  Qed.

  (** * 3. Orthogonality and eigenvectors *)

  (** [D_j] kills every earlier [e_k]. *)
  Lemma stage_kills (j k : nat) (hkj : (k < j)%nat) : D j (e k) = 0.
  Proof.
    induction j as [| j IH].
    - elim (not_lt_zero_r _ hkj).
    - rewrite next. pose proof (fst (fst (stage j))) as mD.
      destruct (equiv_leq_lt_or_eq (leq_pred' hkj)) as [l | p].
      + apply (deflate_kernel ip); [exact (IH l) |]. rewrite (inner_sym ip).
        exact (top_orthogonal ip _ (snd (stage j)) _ _ (top j) _ (IH l)).
      + rewrite p. exact (deflate_kills ip _ _ _ (top j)).
  Qed.

  Lemma stage_orthogonal (j k : nat) (hjk : j <> k) : ip (e j) (e k) = 0.
  Proof.
    destruct (fst neq_iff_lt_or_gt hjk) as [l | l].
    - rewrite (inner_sym ip).
      exact (top_orthogonal ip _ (snd (stage k)) _ _ (top k) _ (stage_kills k j l)).
    - exact (top_orthogonal ip _ (snd (stage j)) _ _ (top j) _ (stage_kills j k l)).
  Qed.

  (** Each [e_n] is an eigenvector of [T] itself. *)
  Lemma stage_eigen (n : nat) : T (e n) = scalar (lam n) (e n).
  Proof.
    pose proof (inner_module (ip := ip)).
    refine (_ @ fst (fst (fst (top n)))). rewrite (stage_remainder (e n) n).
    unfold eigen_partial.
    assert (z : sum_range (fun j : nat => scalar (lam j * ip (e n) (e j)) (e j)) n = 0).
    { apply sum_range_zero_below. intros j l.
      assert (hj : n <> j) by (intro p; destruct p; exact (lt_irrefl _ l)).
      rewrite (stage_orthogonal n j hj).
      refine (ap (fun r => scalar r (e j)) (_ : lam j * 0 = 0) @ scalar_zero_l _).
      cring_paths. }
    rewrite z, (group_inv_unit (op := plus) (unit := zero)). exact (monoid_unit_r _)^.
  Qed.

  Lemma stage_decrease (n : nat) : Rabs (lam (S n)) ≤ Rabs (lam n).
  Proof.
    pose proof (fst (fst (stage n))) as mD.
    exact (top_eigen_decrease ip (D n) (e n) (lam n) (top n) (e (S n)) (lam (S n))
             (transport (fun M => IsTopEigen ip M (e (S n)) (lam (S n))) (next n) (top (S n)))).
  Qed.

  Theorem stage_eigen_system : IsEigenSystem T e lam.
  Proof.
    exact ((((stage_eigen, stage_orthogonal), fun k => snd (fst (fst (top k)))),
             fun k => snd (fst (top k))), stage_decrease).
  Qed.

End EigenSystem.

Section Existence.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 4. Existence *)

  (** Dependent choice on states [(D_n, (e_n, λ_n))]: from a stage and
      its top eigenpair, the next state is the deflation with a top
      eigenpair of its own ([SpectralDeflation.top_eigen_exists]). *)
  Theorem stage_sequence_exists `{HasDependentChoice (nat * V)}
      `{HasDependentChoice ((V -> V) * (V * R))} (T : V -> V) (st : IsSpectralStage ip T)
    : merely {D : nat -> V -> V & {e : nat -> V & {lam : nat -> R &
        ((D 0%nat = T) * (forall n, IsSpectralStage ip (D n))
         * (forall n, IsTopEigen ip (D n) (e n) (lam n))
         * (forall n, D (S n) = deflate ip (D n) (e n) (lam n)))%type}}}.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose (Good := fun a : (V -> V) * (V * R)
                  => (IsSpectralStage ip (fst a)
                      * IsTopEigen ip (fst a) (fst (snd a)) (snd (snd a)))%type).
    pose (Rel := fun a b : (V -> V) * (V * R)
                 => Build_HProp (Good a -> (fst b = deflate ip (fst a) (fst (snd a)) (snd (snd a)))
                                         * IsTopEigen ip (fst b) (fst (snd b)) (snd (snd b)))).
    assert (total : forall a, merely {b : (V -> V) * (V * R) & Rel a b}).
    { intro a. destruct (LEM (merely (Good a)) _) as [y | n].
      - strip_truncations. destruct y as [sa ta].
        pose proof (top_eigen_exists ip _ (isspectralstage_deflate ip _ sa _ _ ta)) as t.
        strip_truncations. destruct t as [e' [c' t']].
        exact (tr ((deflate ip (fst a) (fst (snd a)) (snd (snd a)), (e', c'));
                   fun _ => (idpath, t'))).
      - exact (tr (a; fun g => Empty_rec (n (tr g)))). }
    pose proof (top_eigen_exists ip T st) as t0. strip_truncations.
    destruct t0 as [e0 [c0 t0]].
    refine (Trunc_functor (-1) _ (dependent_choice Rel total (T, (e0, c0)))).
    intros [u [hu0 hu]].
    assert (good : forall n, Good (u n)).
    { intro n. induction n as [| n IH].
      - rewrite hu0. exact (st, t0).
      - destruct (hu n IH) as [p t]. refine (_, t). rewrite p.
        exact (isspectralstage_deflate ip _ (fst IH) _ _ (snd IH)). }
    exact (fun n => fst (u n); (fun n => fst (snd (u n)); (fun n => snd (snd (u n));
      (((ap fst hu0, fun n => fst (good n)), fun n => snd (good n)),
       fun n => fst (hu n (good n)))))).
  Qed.

  (** * 5. Examples *)

  (** The empty partial sum. *)
  Example eigen_partial_zero (e : nat -> V) (lam : nat -> R) (f : V)
    : eigen_partial ip e lam f 0%nat = 0
    := idpath.

  (** The zero map, with every eigenpair [(0, 0)]. *)
  Example iseigensystem_zero : IsEigenSystem ip (fun _ => 0) (fun _ => 0) (fun _ => 0).
  Proof.
    pose proof (inner_module (ip := ip)).
    refine ((((fun _ => (scalar_zero_r 0)^, fun _ _ _ => inner_zero_l ip 0),
              fun _ n => Empty_rec (n idpath)), fun _ _ => idpath), fun _ => Rle_refl _).
  Qed.

End Existence.
