(** The free module of rank [n]. Under Funext, the functions from
    [Fin n] into a ring form a left module under pointwise sums and
    left multiplication. The Kronecker delta [δ i j] is one when
    [i = j] and zero otherwise, using decidable paths on [Fin n]; the
    basis vector [e j] is [i ↦ δ i j]. A finite sum all of whose terms
    but the [j]-th vanish is that term; so evaluating a sum of vectors
    at [k] and summing [v i · δ k i] over [i] gives [v k]: every
    vector is [v = Σ v i · e i].

    Re-proved from Coq-HoTT Algebra.Rings.Vector
    ([isleftmodule_isleftmodule_vector]) and Algebra.Rings.KroneckerDelta
    ([kronecker_delta], [kronecker_delta_refl], [kronecker_delta_neq],
    [rng_sum_kronecker_delta_l]; the modules name no author) onto the
    Quince tower: vectors as functions on [Fin n] rather than lists of
    length [n], and sums as [sum_fin]; the decomposition in the basis
    added.

    Contents:
    1. Sums with one nonzero term
    2. The module of vectors
    3. The Kronecker delta and the basis

    Layer: Algebra.
    Dependencies: GroupHom, IntPower, PairSums, Module; Combinatorics
    ListSum; Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Spaces.Finite.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import GroupHom IntPower PairSums Module.

Local Open Scope hierarchy_scope.

(** * 1. Sums with one nonzero term *)

Section SumSingle.

  Context {M : Type} `{Plus M, Zero M, Neg M} `{!IsAbGroup (A := M) plus zero neg}.

  Lemma sum_fin_vanish (n : nat) (g : Fin n -> M) (h : forall i, g i = 0) : sum_fin n g = 0.
  Proof. exact (sum_fin_ext n g _ h @ sum_fin_zero n). Qed.

  Lemma sum_fin_single (n : nat) (j : Fin n) (g : Fin n -> M) (h : forall i, i <> j -> g i = 0)
    : sum_fin n g = g j.
  Proof.
    induction n as [| n IH]; [destruct j |]. destruct j as [j | []].
    - change (sum_fin n (fun k => g (inl k)) + g (inr tt) = g (inl j)).
      rewrite (h (inr tt) (inr_ne_inl tt j)).
      refine (monoid_unit_r _ @ IH j (fun k => g (inl k)) _).
      intros i q. apply h. intro p. exact (q (path_sum_inl _ p)).
    - change (sum_fin n (fun k => g (inl k)) + g (inr tt) = g (inr tt)).
      rewrite (sum_fin_vanish n _ (fun i => h (inl i) (inl_ne_inr i tt))). exact (monoid_unit_l _).
  Qed.

End SumSingle.

Section FreeModule.

  Context {R : Type} `{IsRing R} (n : nat).

  (** * 2. The module of vectors *)

  Definition fvec : Type := Fin n -> R.

  Global Instance plus_fvec : Plus fvec := fun v w i => v i + w i.
  Global Instance zero_fvec : Zero fvec := fun _ => 0.
  Global Instance neg_fvec : Neg fvec := fun v i => - v i.
  Global Instance scalar_fvec : Scalar R fvec := fun r v i => r * v i.

  Example scalar_fvec_at (r : R) (v : fvec) (i : Fin n) : scalar r v i = r * v i := idpath.

  Global Instance isleftmodule_fvec `{Funext} : IsLeftModule R fvec.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_forall; intro i.
    - exact (sg_assoc (op := plus) _ _ _).
    - exact (monoid_unit_l (op := plus) _).
    - exact (monoid_unit_r (op := plus) _).
    - exact (group_inv_l (op := plus) _).
    - exact (group_inv_r (op := plus) _).
    - exact (abgroup_comm (op := plus) _ _).
    - exact (ring_distr_r _ _ _).
    - exact (ring_distr_l _ _ _).
    - exact (sg_assoc (op := mult) _ _ _)^.
    - exact (monoid_unit_l (op := mult) _).
  Defined.

  Global Instance isgrouphom_fvec_eval (i : Fin n) : IsGroupHom (A := fvec) plus plus (fun v => v i)
    := Build_IsGroupHom fvec R plus plus (fun v => v i) (fun _ _ => idpath).

  (** * 3. The Kronecker delta and the basis *)

  Definition kronecker (i j : Fin n) : R := match dec_paths i j with inl _ => 1 | inr _ => 0 end.

  Lemma kronecker_refl (i : Fin n) : kronecker i i = 1.
  Proof. unfold kronecker. destruct (dec_paths i i) as [p | q]; [reflexivity | destruct (q idpath)]. Qed.

  Lemma kronecker_neq (i j : Fin n) (q : i <> j) : kronecker i j = 0.
  Proof. unfold kronecker. destruct (dec_paths i j) as [p | q']; [destruct (q p) | reflexivity]. Qed.

  Definition fbasis (j : Fin n) : fvec := fun i => kronecker i j.

  Example fbasis_at (i j : Fin n) : fbasis j i = kronecker i j := idpath.

  Lemma sum_kronecker (v : Fin n -> R) (k : Fin n) : sum_fin n (fun i => v i * kronecker k i) = v k.
  Proof.
    refine (sum_fin_single n k _ _ @ _).
    - intros i q. rewrite (kronecker_neq k i (fun p => q p^)). exact (ring_mult_0_r _).
    - rewrite kronecker_refl. exact (monoid_unit_r (op := mult) _).
  Qed.

  Theorem fvec_decompose `{Funext} (v : fvec) : v = sum_fin n (fun i => scalar (v i) (fbasis i)).
  Proof.
    apply path_forall. intro k. refine ((sum_kronecker v k)^ @ _).
    exact (grouphom_sum_fin (e := 0) (inv := neg) (eB := 0) (invB := neg) (fun w : fvec => w k)
             n (fun i => scalar (v i) (fbasis i)))^.
  Qed.

End FreeModule.
