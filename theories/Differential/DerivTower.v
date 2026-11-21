(** Higher derivatives as bounded multilinear maps. A derivative tower
    of order [n] for [f : E -> F] is a family [D k : E -> L^k(E, F)],
    with [D 0 x] the constant [f x] and, for [k < n], [D (k + 1) x] the
    Fréchet derivative of [D k] at [x] after currying its last argument:
    [D k (x + h) vs - D k x vs] is [D (k + 1) x (fin_snoc vs h)] up to a
    remainder small against [‖h‖ ‖v₁‖ ⋯ ‖v_k‖] ([IsDerivTower]). The
    newest direction goes last.

    A [0]-linear map is a point of [F], with the same norm
    ([bml_norm_fin_zero]). Evaluating a [k]-linear map at fixed
    arguments is bounded linear, so a derivative into [L^k(E, F)] is one
    at every fixed argument ([fderiv_bml_apply]). From these, [D 1] is the
    Fréchet derivative of [f] ([derivtower_one]), and a tower is unique up
    to its order ([derivtower_unique]). Constants and bounded linear maps
    have towers of every order.

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), section 2.3, p. 7, for the
    definition: the second derivative is the derivative of
    [x ↦ f' (x)] in [L(E, L(E, F)) = L(E, E; F)], and so on. Wang's [f]
    is on an open [U] and his [f'] continuous; here [f] is total and a
    tower asks only differentiability. Wang identifies
    [L(E, L(E, F))] with [L(E, E; F)] by the first argument; here
    Functional/BoundedMultilinearCurry's [bml_curry] does it by the last.

    Contents:
    1. Maps of no argument
    2. Derivatives into a space of multilinear maps
    3. Derivative towers
    4. Uniqueness
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear BoundedMultilinear
  BoundedMultilinearSpace BoundedMultilinearCurry.
From Quince.Differential Require Import FDeriv FDerivChain.

Local Open Scope hierarchy_scope.

Section Tower.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E Rabs nE} `{!IsNormedModule F Rabs nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** * 1. Maps of no argument *)

  (** The only family of no argument. *)
  Definition fin_zero_vec : Fin 0 -> E := fun i => match i return E with end.

  Definition bml0_eval (Q : L 0) : F := Q fin_zero_vec.

  Global Instance isboundedmultilinear_fin_zero (c : F)
    : IsBoundedMultilinear (K := R) nE nF (fun _ : Fin 0 -> E => c).
  Proof.
    constructor.
    - constructor; intros _ [].
    - refine (tr (nF c; (normed_nonneg (abs := Rabs) c, fun vs => _))).
      change (ml_prod nE vs) with 1. refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
  Qed.

  Definition bml0_const (c : F) : L 0
    := Build_BoundedMultilinear nE nF 0 (fun _ => c) _.

  Lemma bml0_eval_at (Q : L 0) (vs : Fin 0 -> E) : Q vs = bml0_eval Q.
  Proof. unfold bml0_eval. apply ap. apply path_forall. intros []. Qed.

  Lemma bml0_const_eval (Q : L 0) : bml0_const (bml0_eval Q) = Q.
  Proof. apply (path_bounded_multilinear Rabs nE nF _). intro vs. exact (bml0_eval_at Q vs)^. Qed.

  (** A map of no argument has the norm of its value. *)
  Lemma bml_norm_fin_zero (Q : L 0)
    : bml_norm nE nF Q = nF (bml0_eval Q).
  Proof.
    apply Rle_antisym.
    - refine (bml_norm_least nE nF 0 Q _ (normed_nonneg (abs := Rabs) _) (fun vs => _)).
      change (ml_prod nE vs) with 1. rewrite (bml0_eval_at Q vs). refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
    - refine (Rle_rewrite_r _ (bml_le Rabs nE nF 0 Q fin_zero_vec)).
      change (ml_prod nE fin_zero_vec) with 1. cring_paths.
  Qed.

  (** * 2. Derivatives into a space of multilinear maps *)

  (** Evaluation at fixed arguments is bounded linear, with the product of
      their norms as a bound. *)
  Global Instance isboundedlinear_bml_eval {k : nat}
      (vs : Fin k -> E)
    : IsBoundedLinear (K := R) (bml_norm nE nF) nF (fun Q : L k => Q vs).
  Proof.
    constructor.
    - constructor; intros; reflexivity.
    - refine (tr (ml_prod nE vs; (ml_prod_nonneg nE (normed_nonneg (abs := Rabs)) vs,
                                  fun Q => _))).
      refine (Rle_rewrite_r _ (bml_le Rabs nE nF k Q vs)). cring_paths.
  Qed.

  (** A derivative into [L^k(E, F)] is a derivative at every fixed
      argument. *)
  Lemma fderiv_bml_apply {k : nat}
      (P : E -> L k) (x : E) (A : E -> L k) (hP : HasFDerivAt nE (bml_norm nE nF) P x A)
      (vs : Fin k -> E)
    : HasFDerivAt nE nF (fun y => P y vs) x (fun h => A h vs).
  Proof.
    exact (fderiv_compose nE (bml_norm nE nF) nF P (fun Q : L k => Q vs) x A
             (fun Q : L k => Q vs) hP
             (fderiv_bounded_linear (bml_norm nE nF) nF (fun Q : L k => Q vs) (P x))).
  Qed.

  (** * 3. Derivative towers *)

  (** [D 0 x] is the constant [f x], and for [k < n] the derivative of
      [D k] at [x] is [D (k + 1) x] curried in its last argument. *)
  Definition IsDerivTower (n : nat) (f : E -> F)
      (D : forall k : nat, E -> L k) : Type
    := prod (forall x, bml0_eval (D 0%nat x) = f x)
         (forall (k : nat) (x : E), (k < n)%nat
            -> HasFDerivAt nE (bml_norm nE nF) (D k) x (bml_curry Rabs nE nF (D (S k) x))).

  (** A tower of order [n] is one of every lower order. *)
  Lemma derivtower_le (n m : nat) (hm : (m <= n)%nat)
      (f : E -> F) (D : forall k : nat, E -> L k) (hD : IsDerivTower n f D)
    : IsDerivTower m f D.
  Proof.
    exact (fst hD, fun k x hk => snd hD k x (leq_trans hk hm)).
  Qed.

  (** [D 1 x] is the Fréchet derivative of [f] at [x]. *)
  Theorem derivtower_one (n : nat) (f : E -> F)
      (D : forall k : nat, E -> L k) (hD : IsDerivTower (S n) f D) (x : E)
    : HasFDerivAt nE nF f x (fun v => D 1%nat x (fun _ => v)).
  Proof.
    pose proof (fderiv_bml_apply (D 0%nat) x _ (snd hD 0%nat x (leq_succ (leq_zero_l n)))
                  fin_zero_vec) as d.
    assert (ef : (fun y => D 0%nat y fin_zero_vec) = f) by exact (path_forall _ _ (fst hD)).
    assert (eL : (fun h => bml_curry Rabs nE nF (D 1%nat x) h fin_zero_vec)
                 = (fun v => D 1%nat x (fun _ => v))).
    { apply path_forall. intro v.
      change (D 1%nat x (fin_snoc fin_zero_vec v) = D 1%nat x (fun _ => v)).
      apply ap. apply path_forall. intros [[] | []]. reflexivity. }
    rewrite <- ef, <- eL. exact d.
  Qed.

  (** * 4. Uniqueness *)

  (** Two towers of [f] of order [n] agree up to order [n]. *)
  Theorem derivtower_unique (n : nat) (f : E -> F)
      (D D' : forall k : nat, E -> L k) (hD : IsDerivTower n f D) (hD' : IsDerivTower n f D')
    : forall (k : nat), (k <= n)%nat -> forall x, D k x = D' k x.
  Proof.
    intro k. induction k as [| k IH]; intros hk x.
    - refine ((bml0_const_eval _)^ @ _ @ bml0_const_eval _).
      apply ap. exact (fst hD x @ (fst hD' x)^).
    - assert (e : D k = D' k).
      { apply path_forall. intro y. exact (IH (leq_trans (leq_succ_r (leq_refl k)) hk) y). }
      pose proof (snd hD k x hk) as d. pose proof (snd hD' k x hk) as d'.
      rewrite <- e in d'.
      pose proof (fderiv_unique nE (bml_norm nE nF) (D k) x _ _ d d') as u.
      apply (path_bounded_multilinear Rabs nE nF _). intro vs.
      refine ((ap (D (S k) x) (fin_snoc_eta vs))^ @ _ @ ap (D' (S k) x) (fin_snoc_eta vs)).
      exact (ap (fun A : E -> L k => A (vs (inr tt)) (fun j => vs (inl j))) u).
  Qed.

End Tower.

(** * 5. Examples *)

Section Examples.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E Rabs nE} `{!IsNormedModule F Rabs nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** A map of no argument is its value. *)
  Example bml0_eval_const (c : F) : bml0_eval nE nF (bml0_const nE nF c) = c
    := idpath.

  (** A map constant in [x] has derivative [0] into [L^k(E, F)]. *)
  Lemma fderiv_bml_const {k : nat} (Q : L k)
      (x : E) (P : L (S k)) (hP : P = 0)
    : HasFDerivAt nE (bml_norm nE nF) (fun _ => Q) x (bml_curry Rabs nE nF P).
  Proof.
    assert (e : bml_curry Rabs nE nF P = fun _ => 0).
    { destruct hP^. apply path_forall. intro h. apply (path_bounded_multilinear Rabs nE nF _). reflexivity. }
    rewrite e. exact (fderiv_const nE (bml_norm nE nF) Q x).
  Qed.

  (** The tower of a constant: [c], then [0]. *)
  Definition derivtower_const (c : F) : forall k : nat, E -> L k
    := fun k => match k return E -> L k with
                | O => fun _ => bml0_const nE nF c
                | S _ => fun _ => 0
                end.

  Example derivtower_const_zero (c : F) (x : E)
    : bml0_eval nE nF (derivtower_const c 0%nat x) = c := idpath.

  Lemma isderivtower_const (n : nat) (c : F)
    : IsDerivTower nE nF n (fun _ => c) (derivtower_const c).
  Proof.
    refine (fun _ => idpath, fun k x _ => _).
    destruct k; exact (fderiv_bml_const _ x _ idpath).
  Qed.

  (** The tower of a bounded linear map [A]: [A x], then [A], then [0]. *)
  Definition derivtower_linear (A : E -> F) `{!IsBoundedLinear (K := R) nE nF A}
    : forall k : nat, E -> L k
    := fun k => match k return E -> L k with
                | O => fun x => bml0_const nE nF (A x)
                | 1%nat => fun _ => Build_BoundedMultilinear nE nF 1 (fun vs => A (vs (inr tt))) _
                | S (S _) => fun _ => 0
                end.

  Lemma isderivtower_linear (n : nat) (A : E -> F)
      `{!IsBoundedLinear (K := R) nE nF A}
    : IsDerivTower nE nF n A (derivtower_linear A).
  Proof.
    refine (fun _ => idpath, fun k x _ => _).
    destruct k as [| [| k]].
    - assert (e : bml_curry Rabs nE nF (derivtower_linear A 1%nat x)
                  = fun h => bml0_const nE nF (A h)).
      { apply path_forall. intro h. apply (path_bounded_multilinear Rabs nE nF _). reflexivity. }
      rewrite e. apply (fderiv_bounded_linear nE (bml_norm nE nF)).
      constructor.
      + constructor.
        * intros u v. apply (path_bounded_multilinear Rabs nE nF _). intro vs. exact (modulehom_plus A u v).
        * intros r u. apply (path_bounded_multilinear Rabs nE nF _). intro vs. exact (modulehom_scalar A r u).
      + pose proof (bounded_const nE nF A) as b. strip_truncations. destruct b as [c [hc h]].
        refine (tr (c; (hc, fun v => _))).
        rewrite (bml_norm_fin_zero nE nF). exact (h v).
    - exact (fderiv_bml_const _ x _ idpath).
    - exact (fderiv_bml_const _ x _ idpath).
  Qed.

  (** Hence the derivative of a bounded linear map is itself. *)
  Example derivtower_linear_one (A : E -> F)
      `{!IsBoundedLinear (K := R) nE nF A} (v : E)
    : derivtower_linear A 1%nat 0 (fun _ => v) = A v := idpath.

End Examples.
