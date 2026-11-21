(** The free module of rank [n]. Under Funext, the functions from
    [Fin n] into a ring form a left module under pointwise sums and
    left multiplication, as [Module]'s pointwise module. The Kronecker delta [δ i j] is one when
    [i = j] and zero otherwise, using decidable paths on [Fin n]; the
    basis vector [e j] is [i ↦ δ i j]. A finite sum all of whose terms
    but the [j]-th vanish is that term; so evaluating a sum of vectors
    at [k] and summing [v i · δ k i] over [i] gives [v k]: every
    vector is [v = Σ v i · e i].

    Re-proved from Coq-HoTT Algebra.Rings.Vector
    ([isleftmodule_isleftmodule_vector]) and Algebra.Rings.KroneckerDelta
    ([kronecker_delta], [kronecker_delta_refl], [kronecker_delta_neq],
    [rng_sum_kronecker_delta_r]; the modules name no author) onto the
    Quince tower: vectors as functions on [Fin n] rather than lists of
    length [n], and sums as [sum_fin]; the decomposition in the basis
    added. Upstream's vectors have entries in any module; here they
    have entries in the ring, the general case being [Module]'s
    pointwise module. The delta is on [Fin n], not on any type with
    decidable paths.

    Contents:
    1. Sums with one nonzero term
    2. The module of vectors
    3. The Kronecker delta and the basis, and on [Fin (n + 1)]

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Vector,
    Algebra.Rings.KroneckerDelta; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 365 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import GroupHom IntPower PairSums Module.

Local Open Scope hierarchy_scope.

(** * 1. Sums with one nonzero term *)

Section SumSingle.

  Context {M : Type} `{Plus M, Zero M, Neg M} `{!IsAbGroup (A := M) plus zero neg}.

  Lemma sum_fin_vanish (n : nat) (g : Fin n -> M) (h : forall i, g i = 0) : sum_fin n g = 0.
  Proof. exact (sum_fin_ext n g _ h @ sum_fin_zero n). Qed.

End SumSingle.

Section FreeModule.

  Context {R : Type} `{IsRing R} (n : nat).

  (** * 2. The module of vectors *)

  Definition fvec : Type := Fin n -> R.

  Global Instance plus_fvec : Plus fvec := plus_pointwise (Fin n).
  Global Instance zero_fvec : Zero fvec := zero_pointwise (Fin n).
  Global Instance neg_fvec : Neg fvec := neg_pointwise (Fin n).
  Global Instance scalar_fvec : Scalar R fvec := scalar_pointwise (Fin n).

  Example scalar_fvec_at (r : R) (v : fvec) (i : Fin n) : scalar r v i = r * v i := idpath.

  Global Instance isleftmodule_fvec `{Funext} : IsLeftModule R fvec := isleftmodule_pointwise (Fin n).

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
    refine (sum_fin_single n _ k _ @ _).
    - intros i q. rewrite (kronecker_neq k i (fun p => q p^)). exact (ring_mult_0_r _).
    - rewrite kronecker_refl. exact (monoid_unit_r (op := mult) _).
  Qed.

  Theorem fvec_decompose `{Funext} (v : fvec) : v = sum_fin n (fun i => scalar (v i) (fbasis i)).
  Proof.
    apply path_forall. intro k. refine ((sum_kronecker v k)^ @ _).
    exact (sum_fin_hom (fun w : fvec => w k) idpath (fun _ _ => idpath)
             n (fun i => scalar (v i) (fbasis i)))^.
  Qed.

End FreeModule.

(** The delta on [Fin (n + 1)], read off the last element. *)

Section KroneckerLast.

  Context {R : Type} `{Zero R, One R} {n : nat}.

  Lemma kronecker_inl_inl (i j : Fin n)
    : kronecker (R := R) n.+1 (inl i) (inl j) = kronecker n i j.
  Proof.
    destruct (dec_paths i j) as [p | d].
    - destruct p. exact (kronecker_refl _ _ @ (kronecker_refl _ _)^).
    - exact (kronecker_neq n.+1 (inl i) (inl j) (fun q => d (path_sum_inl _ q))
             @ (kronecker_neq _ _ _ d)^).
  Qed.

  Lemma kronecker_inl_inr (j : Fin n) : kronecker (R := R) n.+1 (inl j) (inr tt) = 0.
  Proof. exact (kronecker_neq n.+1 (inl j) (inr tt) (inl_ne_inr j tt)). Qed.

  Lemma kronecker_inr_inl (j : Fin n) : kronecker (R := R) n.+1 (inr tt) (inl j) = 0.
  Proof. exact (kronecker_neq n.+1 (inr tt) (inl j) (inr_ne_inl tt j)). Qed.

End KroneckerLast.
