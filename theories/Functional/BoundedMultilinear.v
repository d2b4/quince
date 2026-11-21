(** Bounded multilinear maps between normed modules. A multilinear map
    [Q] of [k] arguments in [E] is bounded when
    [nF (Q vs) ≤ c * ‖vs 0‖ ⋯ ‖vs (k-1)‖] for some [c ≥ 0]
    ([IsBoundedMultilinear]). Such maps contain the zero map and are
    closed under sums and negatives, and under scalars when these commute.

    Their norm ([ml_norm]) is the supremum of [0] and the ratios
    [nF (Q vs) / ‖vs 0‖ ⋯ ‖vs (k-1)‖] at a positive product, built as
    OperatorNorm's [op_norm] is for one argument. It is the least bound
    ([ml_norm_le], [ml_norm_least]) over any scalars, with no choice, since
    least upper bounds are unique. On [Fin 1], a bounded linear map is a
    bounded multilinear map ([isboundedmultilinear_fin_one]).

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 1.2, pp. 2-3, for the statement:
    a [k]-linear map is continuous exactly when it is bounded so, and its
    norm "is defined similarly" to that of a linear map. Wang takes a
    family [E₁, …, E_k] of spaces; here all arguments lie in one [E].
    Continuity is not proved here.

    Contents:
    1. Bounded multilinear maps
    2. Operations
    3. The norm
    4. The least bound
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring OrderedRing OrderedSquares
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Tensor Require Import Multilinear.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.

Local Open Scope hierarchy_scope.

(** * 1. Bounded multilinear maps *)

(** The product of the norms of the arguments. *)
Definition ml_prod {E : Type} (nE : E -> R) {k : nat} (vs : Fin k -> E) : R
  := prod_fin k (fun i => nE (vs i)).

Lemma ml_prod_nonneg `{ua : Univalence} {E : Type} (nE : E -> R) (h : forall v, 0 ≤ nE v)
    {k : nat} (vs : Fin k -> E) : 0 ≤ ml_prod nE vs.
Proof.
  unfold ml_prod. induction k as [| k IH].
  - exact (Rlt_le_incl _ _ Rlt_0_1).
  - exact (Rmult_le_pos _ _ (IH (fun i => vs (inl i))) (h (vs (inr tt)))).
Qed.

Class IsBoundedMultilinear {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
  (nE : E -> R) (nF : F -> R) {k : nat} (Q : (Fin k -> E) -> F) := {
  bml_multilinear :: IsMultilinear (R := K) (M := fun _ => E) Q ;
  bml_const : merely {c : R & prod (0 ≤ c) (forall vs, nF (Q vs) ≤ c * ml_prod nE vs)} }.

#[global] Arguments bml_const {K E F _ _ _ _} nE nF {k} Q {_}.

(** * 2. Operations *)

Section Operations.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}
    {k : nat}.

  Global Instance isboundedmultilinear_zero `{ua : Univalence}
      : IsBoundedMultilinear (K := K) (k := k) nE nF (fun _ => 0).
  Proof.
    constructor.
    - constructor.
      + intros _ _ _ _. exact (monoid_unit_l (op := plus) 0)^.
      + intros _ _ r _. exact (scalar_zero_r r)^.
    - refine (tr (0; (Rle_refl 0, fun vs => _))).
      rewrite (normed_norm_zero abs nF).
      refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
  Qed.

  Context (Q P : (Fin k -> E) -> F) `{!IsBoundedMultilinear (K := K) nE nF Q}
    `{!IsBoundedMultilinear (K := K) nE nF P}.

  Global Instance isboundedmultilinear_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBoundedMultilinear (K := K) nE nF (fun vs => Q vs + P vs).
  Proof.
    constructor.
    - constructor.
      + intros vs i x y.
        refine (ap011 plus (multilinear_plus (f := Q) vs i x y)
                  (multilinear_plus (f := P) vs i x y) @ _).
        exact (abgroup_interchange (op := plus) _ _ _ _).
      + intros vs i r x.
        refine (ap011 plus (multilinear_scalar (f := Q) vs i r x)
                  (multilinear_scalar (f := P) vs i r x) @ _).
        exact (scalar_plus_r _ _ _)^.
    - pose proof (bml_const nE nF Q) as a. pose proof (bml_const nE nF P) as b.
      strip_truncations. destruct a as [c [hc ha]], b as [d [hd hb]].
      refine (tr (c + d; (_, fun vs => _))).
      + linarith.
      + pose proof (normed_triangle (abs := abs) (nrm := nF) (Q vs) (P vs)) as t.
        pose proof (ha vs). pose proof (hb vs).
        refine (Rle_rewrite_r (_ : c * ml_prod nE vs + d * ml_prod nE vs = _) _);
          [cring_paths | linarith].
  Qed.

  Global Instance isboundedmultilinear_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBoundedMultilinear (K := K) nE nF (fun vs => - Q vs).
  Proof.
    constructor.
    - constructor.
      + intros vs i x y. refine (ap neg (multilinear_plus (f := Q) vs i x y) @ _).
        refine (group_inv_op (op := plus) _ _ @ _). exact (abgroup_comm (op := plus) _ _).
      + intros vs i r x. refine (ap neg (multilinear_scalar (f := Q) vs i r x) @ _).
        exact (scalar_neg_r _ _)^.
    - pose proof (bml_const nE nF Q) as a. strip_truncations. destruct a as [c [hc ha]].
      refine (tr (c; (hc, fun vs => _))). rewrite (normed_neg abs nF). exact (ha vs).
  Qed.

End Operations.

Global Instance isboundedmultilinear_scalar `{ua : Univalence}
    {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}
  {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
  (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}
  {k : nat} (c : K) (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear (K := K) nE nF Q}
  : IsBoundedMultilinear (K := K) nE nF (fun vs => scalar c (Q vs)).
Proof.
  constructor.
  - exact (ismultilinear_compose (R := K) (M := fun _ => E) Q (scalar c)).
  - pose proof (bml_const nE nF Q) as a. strip_truncations. destruct a as [d [hd ha]].
    pose proof (absval_nonneg (abs := abs) c).
    refine (tr (abs c * d; (Rmult_le_pos _ _ _ hd, fun vs => _))); [assumption |].
    rewrite (normed_scalar (abs := abs) (nrm := nF)).
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ _ (ha vs))); [cring_paths | assumption].
Qed.

(** * 3. The norm *)

Section MlNorm.

  Context {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
    (nE : E -> R) (nF : F -> R) {k : nat}.

  (** [0] and the ratios at a positive product of norms. *)
  Definition ml_set `{lem : ExcludedMiddle} `{ua : Univalence} (Q : (Fin k -> E) -> F)
      : R -> HProp
    := fun r => Build_HProp (merely ((r = 0)
         + {vs : Fin k -> E & prod (0 < ml_prod nE vs) (r = nF (Q vs) / ml_prod nE vs)})).

  Lemma ml_set_inhabited `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (Fin k -> E) -> F) : merely {r : R & ml_set Q r}.
  Proof. exact (tr (0; tr (inl idpath))). Qed.

  Lemma ml_set_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (Fin k -> E) -> F) (c : R) (hc : 0 ≤ c)
      (h : forall vs, nF (Q vs) ≤ c * ml_prod nE vs)
    : is_upper_bound (ml_set Q) c.
  Proof.
    intros r p. strip_truncations. destruct p as [p | [vs [hv p]]].
    - exact (transport (fun w => w ≤ c) p^ hc).
    - exact (transport (fun w => w ≤ c) p^ (div_le_of_le_mult _ _ _ hv (h vs))).
  Qed.

  Context (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear (K := K) nE nF Q}.

  Lemma ml_set_bound `{lem : ExcludedMiddle} `{ua : Univalence} : bound (ml_set Q).
  Proof.
    pose proof (bml_const nE nF Q) as b. strip_truncations. destruct b as [c [hc h]].
    exact (tr (c; ml_set_le Q c hc h)).
  Qed.

  Definition ml_norm `{lem : ExcludedMiddle} `{ua : Univalence} : R
    := (completeness (ml_set Q) ml_set_bound (ml_set_inhabited Q)).1.

  Definition ml_norm_is_lub `{lem : ExcludedMiddle} `{ua : Univalence}
      : is_lub (ml_set Q) ml_norm
    := (completeness (ml_set Q) ml_set_bound (ml_set_inhabited Q)).2.

  Lemma ml_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ ml_norm.
  Proof. exact (fst ml_norm_is_lub 0 (tr (inl idpath))). Qed.

  Lemma ml_norm_least `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (hc : 0 ≤ c) (h : forall vs, nF (Q vs) ≤ c * ml_prod nE vs) : ml_norm ≤ c.
  Proof. exact (snd ml_norm_is_lub c (ml_set_le Q c hc h)). Qed.

End MlNorm.

#[global] Arguments ml_norm {K E F _ _ _ _} nE nF {k} Q {_} {lem ua}.
#[global] Arguments ml_norm_nonneg {K E F _ _ _ _} nE nF {k} Q {_} {lem ua}.
#[global] Arguments ml_norm_least {K E F _ _ _ _} nE nF {k} Q {_} {lem ua} c hc h.

(** * 4. The least bound *)

(** At a product [0] of norms, the bound [c * 0] of the definition gives
    [nF (Q vs) ≤ 0]; no argument need be shown to be [0]. *)
Theorem ml_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
  {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
  (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}
  {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear (K := K) nE nF Q}
  (vs : Fin k -> E) : nF (Q vs) ≤ ml_norm nE nF Q * ml_prod nE vs.
Proof.
  destruct (ordered_field_trichotomy 0 (ml_prod nE vs)) as [[l | e] | g].
  - apply le_mult_of_div_le; [exact l |].
    exact (fst (ml_norm_is_lub nE nF Q) _ (tr (inr (vs; (l, idpath))))).
  - pose proof (bml_const nE nF Q) as b. strip_truncations. destruct b as [c [hc h]].
    pose proof (h vs) as h1. rewrite <- e in h1 |- *.
    refine (Rle_rewrite_r _ h1). cring_paths.
  - elim (Rlt_not_le _ _ g (ml_prod_nonneg nE (normed_nonneg (abs := abs)) vs)).
Qed.

(** * 5. Examples *)

(** The product of the norms of two arguments. *)
Example ml_prod_two {E : Type} (nE : E -> R) (vs : Fin 2 -> E)
  : ml_prod nE vs = 1 * nE (vs fin_zero) * nE (vs fin_last) := idpath.

(** On [Fin 1], a bounded linear map of the single argument is a bounded
    multilinear map. *)
Global Instance isboundedmultilinear_fin_one `{ua : Univalence}
    {K : Type} `{IsRing K} {E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
  (nE : E -> R) (nF : F -> R) (A : E -> F) `{!IsBoundedLinear (K := K) nE nF A}
  : IsBoundedMultilinear (K := K) nE nF (fun vs : Fin 1 -> E => A (vs (inr tt))).
Proof.
  constructor.
  - exact (ismultilinear_fin_one (M := fun _ => E) A).
  - pose proof (bounded_const nE nF A) as b. strip_truncations. destruct b as [c [hc h]].
    refine (tr (c; (hc, fun vs => _))).
    change (ml_prod nE vs) with (1 * nE (vs (inr tt))).
    refine (Rle_rewrite_r _ (h (vs (inr tt)))). cring_paths.
Qed.

(** The identity of [R], on one argument, has norm at most [1]. *)
Example ml_norm_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : ml_norm (K := R) Rabs Rabs (fun vs : Fin 1 -> R => vs (inr tt))
        (IsBoundedMultilinear0 := isboundedmultilinear_fin_one Rabs Rabs idmap) ≤ 1.
Proof.
  apply ml_norm_least; [exact (Rlt_le_incl _ _ Rlt_0_1) | intro vs].
  change (ml_prod Rabs vs) with (1 * Rabs (vs (inr tt))).
  refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
Qed.
