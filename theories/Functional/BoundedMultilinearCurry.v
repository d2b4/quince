(** Currying a bounded multilinear map in its last argument. For [Q] in
    [L^(k+1)(E, F)] and [x] in [E], [bml_curry Q x] is the [k]-linear map
    [vs ↦ Q (fin_snoc vs x)], with [x] put last. The map
    [x ↦ bml_curry Q x] is bounded linear into [L^k(E, F)] with operator
    norm [‖Q‖] ([op_norm_bml_curry]), and [bml_uncurry] inverts it. So
    currying is a bijective linear map
    [L^(k+1)(E, F) → L(E, L^k(E, F))] that preserves the norm
    ([equiv_bml_curry], [ismodulehom_bml_curry_bl], [bl_norm_bml_curry]).

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 1.2 and Exercise 4, p. 3, for
    the statement. Wang curries the first argument,
    [f_φ(x₁, …, x_k) = φ(x₁)(x₂, …, x_k)], over a family of spaces; here
    the last argument is curried and every argument lies in one [E]. The
    two differ by a permutation of the arguments.

    Contents:
    1. Currying
    2. Uncurrying
    3. The isomorphism
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Ring CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Tensor Require Import Multilinear MultilinearExpand.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear OperatorNorm BoundedLinearSpace
  BoundedMultilinear BoundedMultilinearSpace.

Local Open Scope hierarchy_scope.

Section Curry.

  Context {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}
    {k : nat}.

  Local Notation L k := (BoundedMultilinear K nE nF k).

  (** * 1. Currying *)

  Definition ml_curry (Q : (Fin k.+1 -> E) -> F) (x : E) : (Fin k -> E) -> F
    := fun vs => Q (fin_snoc vs x).

  Global Instance isboundedmultilinear_curry `{ua : Univalence}
      (Q : (Fin k.+1 -> E) -> F) `{!IsBoundedMultilinear (K := K) nE nF Q} (x : E)
    : IsBoundedMultilinear (K := K) nE nF (ml_curry Q x).
  Proof.
    constructor.
    - exact (ismultilinear_fin_snoc_init (R := K) Q x).
    - pose proof (bml_const nE nF Q) as b. strip_truncations. destruct b as [c [hc h]].
      pose proof (normed_nonneg (abs := abs) (nrm := nE) x) as hx.
      refine (tr (c * nE x; (Rmult_le_pos _ _ hc hx, fun vs => _))).
      refine (Rle_rewrite_r _ (h (fin_snoc vs x))).
      change (ml_prod nE (fin_snoc vs x)) with (ml_prod nE vs * nE x). cring_paths.
  Qed.

  Definition bml_curry `{ua : Univalence} (Q : L k.+1) (x : E) : L k
    := Build_BoundedMultilinear nE nF k (ml_curry Q x) _.

  Lemma bml_curry_le `{lem : ExcludedMiddle} `{ua : Univalence} (Q : L k.+1) (x : E)
    : bml_norm nE nF (bml_curry Q x) ≤ bml_norm nE nF Q * nE x.
  Proof.
    pose proof (normed_nonneg (abs := abs) (nrm := nE) x) as hx.
    apply (bml_norm_least nE nF k);
      [exact (Rmult_le_pos _ _ (bml_norm_nonneg nE nF _ Q) hx) | intro vs].
    refine (Rle_rewrite_r _ (bml_le abs nE nF _ Q (fin_snoc vs x))).
    change (ml_prod nE (fin_snoc vs x)) with (ml_prod nE vs * nE x). cring_paths.
  Qed.

  Global Instance isboundedlinear_bml_curry `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : L k.+1) : IsBoundedLinear (K := K) nE (bml_norm nE nF) (bml_curry Q).
  Proof.
    constructor.
    - constructor.
      + intros x y. apply (path_bounded_multilinear abs nE nF k). intro vs.
        exact (modulehom_plus (R := K) (fun x => Q (fin_snoc vs x)) x y).
      + intros r x. apply (path_bounded_multilinear abs nE nF k). intro vs.
        exact (modulehom_scalar (R := K) (fun x => Q (fin_snoc vs x)) r x).
    - exact (tr (bml_norm nE nF Q; (bml_norm_nonneg nE nF _ Q, bml_curry_le Q))).
  Qed.

  (** Wang's Exercise 4, the norm: the operator norm of the curried map
      is the norm of [Q]. *)
  Theorem op_norm_bml_curry `{lem : ExcludedMiddle} `{ua : Univalence} (Q : L k.+1)
    : op_norm nE (bml_norm nE nF) (bml_curry Q) = bml_norm nE nF Q.
  Proof.
    apply Rle_antisym.
    - exact (op_norm_least nE (bml_norm nE nF) (bml_curry Q) _
               (bml_norm_nonneg nE nF _ Q) (bml_curry_le Q)).
    - apply (bml_norm_least nE nF _ Q _ (op_norm_nonneg _ _ _)). intro ws.
      refine (transport (fun ws => nF (Q ws) ≤ _ * ml_prod nE ws) (fin_snoc_eta ws) _).
      set (w := fun i => ws (inl i)). set (x := ws (inr tt)).
      change (nF (bml_curry Q x w)
              ≤ op_norm nE (bml_norm nE nF) (bml_curry Q) * (ml_prod nE w * nE x)).
      pose proof (op_norm_le abs nE (bml_norm nE nF) (bml_curry Q) x) as h1.
      pose proof (bml_le abs nE nF k (bml_curry Q x) w) as h2.
      pose proof (ml_prod_nonneg nE (normed_nonneg (abs := abs)) w) as h3.
      refine (Rle_trans _ _ _ h2 (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ h3 h1))).
      cring_paths.
  Qed.

  (** * 2. Uncurrying *)

  Definition ml_uncurry (A : E -> L k) : (Fin k.+1 -> E) -> F
    := fun ws => A (ws (inr tt)) (fun i => ws (inl i)).

  Global Instance isboundedmultilinear_uncurry `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> L k) `{!IsBoundedLinear (K := K) nE (bml_norm nE nF) A}
    : IsBoundedMultilinear (K := K) nE nF (ml_uncurry A).
  Proof.
    constructor.
    - apply ismultilinear_of_fin_snoc.
      + intro x. exact (bml_multilinear (Q := A x)).
      + intro w. constructor.
        * intros x y. exact (ap (fun M : L k => M w) (modulehom_plus A x y)).
        * intros r x. exact (ap (fun M : L k => M w) (modulehom_scalar A r x)).
    - pose proof (bounded_const nE (bml_norm nE nF) A) as b. strip_truncations.
      destruct b as [c [hc h]].
      refine (tr (c; (hc, fun ws => _))).
      pose proof (bml_le abs nE nF k (A (ws (inr tt))) (fun i => ws (inl i))) as h1.
      pose proof (h (ws (inr tt))) as h2.
      pose proof (ml_prod_nonneg nE (normed_nonneg (abs := abs)) (fun i => ws (inl i))) as h3.
      change (ml_prod nE ws) with (ml_prod nE (fun i => ws (inl i)) * nE (ws (inr tt))).
      refine (Rle_trans _ _ _ h1 (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ h3 h2))).
      cring_paths.
  Qed.

  Definition bml_uncurry `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> L k) `{!IsBoundedLinear (K := K) nE (bml_norm nE nF) A} : L k.+1
    := Build_BoundedMultilinear nE nF k.+1 (ml_uncurry A) _.

  Lemma bml_uncurry_curry `{lem : ExcludedMiddle} `{ua : Univalence} (Q : L k.+1)
    : bml_uncurry (bml_curry Q) = Q.
  Proof.
    apply (path_bounded_multilinear abs nE nF k.+1). intro ws. exact (ap Q (fin_snoc_eta ws)).
  Qed.

  Lemma bml_curry_uncurry `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> L k) `{!IsBoundedLinear (K := K) nE (bml_norm nE nF) A} (x : E)
    : bml_curry (bml_uncurry A) x = A x.
  Proof. apply (path_bounded_multilinear abs nE nF k). intro w. reflexivity. Qed.

  (** * 3. The isomorphism *)

  Local Notation BL := (BoundedLinear K nE (bml_norm nE nF (k := k))).

  Definition bml_curry_bl `{lem : ExcludedMiddle} `{ua : Univalence} (Q : L k.+1) : BL
    := Build_BoundedLinear nE (bml_norm nE nF) (bml_curry Q) _.

  Definition bml_uncurry_bl `{lem : ExcludedMiddle} `{ua : Univalence} (A : BL) : L k.+1
    := bml_uncurry A.

  (** Wang's Exercise 4, bijectivity. *)
  Definition equiv_bml_curry `{lem : ExcludedMiddle} `{ua : Univalence} : L k.+1 <~> BL
    := equiv_adjointify bml_curry_bl bml_uncurry_bl
         (fun A => path_bounded_linear abs nE (bml_norm nE nF) (bml_curry_bl (bml_uncurry_bl A)) A
                     (fun x => bml_curry_uncurry A x))
         bml_uncurry_curry.

  (** Wang's Exercise 4, linearity. *)
  Global Instance ismodulehom_bml_curry_bl `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsModuleHom (R := K) bml_curry_bl.
  Proof.
    constructor.
    - intros Q P. apply (path_bounded_linear abs nE (bml_norm nE nF)). intro x.
      apply (path_bounded_multilinear abs nE nF k). intro vs. reflexivity.
    - intros r Q. apply (path_bounded_linear abs nE (bml_norm nE nF)). intro x.
      apply (path_bounded_multilinear abs nE nF k). intro vs. reflexivity.
  Qed.

  (** Wang's Exercise 4, the norm, in [L(E, L^k(E, F))]. *)
  Theorem bl_norm_bml_curry `{lem : ExcludedMiddle} `{ua : Univalence} (Q : L k.+1)
    : bl_norm nE (bml_norm nE nF) (bml_curry_bl Q) = bml_norm nE nF Q.
  Proof. exact (op_norm_bml_curry Q). Qed.

End Curry.

(** * 4. Examples *)

(** Currying puts the given argument last. *)
Example bml_curry_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (Q : BoundedMultilinear R Rabs Rabs 2) (x : R) (vs : Fin 1 -> R)
  : bml_curry Rabs Rabs Rabs Q x vs = Q (fin_snoc vs x) := idpath.

(** Uncurrying reads the last argument first. *)
Example ml_uncurry_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (A : R -> BoundedMultilinear R Rabs Rabs 1) (ws : Fin 2 -> R)
  : ml_uncurry Rabs Rabs A ws = A (ws (inr tt)) (fun i => ws (inl i)) := idpath.
