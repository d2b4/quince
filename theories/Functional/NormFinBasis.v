(** A normed space with a finite basis. Let [xs : Fin n -> E] be a
    basis of a real normed space [(E, ‖·‖)]: independent ([lin_indep])
    and spanning ([span]). Pulling the norm back along
    [c ↦ Σⱼ cⱼ xⱼ] ([fvec_rec]) gives a norm on [Rⁿ] ([basis_norm]),
    so, as every norm on [Rⁿ] does, it lies between two positive multiples
    of the Euclidean norm ([basis_norm_bounds], Lebl's Exercise
    8.2.13 (a)). Every vector has unique coordinates ([basis_coord]),
    and through them:

    - any two norms on [E] bound each other ([norms_equiv_basis],
      Lebl's Exercise 8.2.13 (b));
    - [E] is complete under any norm ([iscomplete_norm_basis]);
    - every linear map out of [E] into a normed space is bounded
      ([isboundedlinear_basis], Lebl's Exercise 8.2.12 (d), which
      finishes his Proposition 8.2.4).

    The results take [ExcludedMiddle] and [Univalence], through the
    norms on [Rⁿ], but no choice: the coordinates of a vector
    are unique, so the mere existence that [span] gives is enough.

    Original, following Lebl, *Basic Analysis II*, version 6.3
    (2026-05-15), Exercises 8.2.12 (p. 32) and 8.2.13 (p. 33).
    Completeness is not stated there; it follows here from the
    completeness of every norm on [Rⁿ].

    Contents:
    1. Coordinates
    2. The pulled-back norm
    3. Completeness, bounded linear maps and equivalence
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group.
From Quince.Reals Require Import Axioms Abs Structure.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module ModuleHom FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct EuclideanNorm.
From Quince.Topology Require Import Space Metric InnerNorm CompleteMetric Filter
  FilterConstructions MetricLimit.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear NormEquivRn.

Local Open Scope hierarchy_scope.

(** * 1. Coordinates *)

Section Coordinates.

  Context `{ua : Univalence} {n : nat} {E : Type} `{Plus E, Zero E, Neg E, Scalar R E}
    `{!IsLeftModule R E} (xs : Fin n -> E) (hi : lin_indep (R := R) xs).

  (** An independent family gives an injective [c ↦ Σⱼ cⱼ xⱼ]. *)
  Lemma fvec_rec_inj (c c' : fvec (R := R) n) (p : fvec_rec n xs c = fvec_rec n xs c')
    : c = c'.
  Proof.
    apply (group_eq_of_op_inv (op := plus) (unit := zero) (inv := neg)).
    apply hi. refine (modulehom_minus (R := R) (fvec_rec n xs) c c' @ _).
    rewrite p. exact (group_inv_r _).
  Qed.

  #[local] Instance ishprop_coords (v : E)
    : IsHProp {c : fvec (R := R) n & fvec_rec n xs c = v}.
  Proof.
    apply hprop_allpath. intros [c p] [c' p'].
    apply path_sigma_hprop. exact (fvec_rec_inj c c' (p @ p'^)).
  Qed.

  Context (hs : forall v, span (R := R) xs v).

  (** The coordinates of [v]: unique, so taken out of [span]'s mere
      existence. *)
  Definition basis_coord (v : E) : fvec (R := R) n
    := (Trunc_rec idmap (hs v) : {c : fvec (R := R) n & fvec_rec n xs c = v}).1.

  Lemma fvec_rec_basis_coord (v : E) : fvec_rec n xs (basis_coord v) = v.
  Proof. exact (Trunc_rec idmap (hs v) : {c : fvec (R := R) n & fvec_rec n xs c = v}).2. Qed.

  Lemma basis_coord_rec (c : fvec (R := R) n) : basis_coord (fvec_rec n xs c) = c.
  Proof. apply fvec_rec_inj. exact (fvec_rec_basis_coord _). Qed.

End Coordinates.

(** * 2. The pulled-back norm *)

Section FinBasis.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (nE : E -> R)
    {hE : IsNormedModule E Rabs nE} (xs : Fin n -> E).

  (** [c ↦ ‖Σⱼ cⱼ xⱼ‖], Lebl's [f] in Exercise 8.2.12 (a). *)
  Definition basis_norm (c : fvec (R := R) n) : R := nE (fvec_rec n xs c).

  (** For an independent family it is a norm on [Rⁿ]. *)
  Lemma isnormed_basis_norm (hi : lin_indep (R := R) xs)
    : IsNormedModule (fvec (R := R) n) Rabs basis_norm.
  Proof.
    snapply Build_IsNormedModule; [exact _ | | | |].
    - intro c. exact (normed_nonneg (nrm := nE) (fvec_rec n xs c)).
    - intros c h. apply hi. exact (normed_zero (nrm := nE) _ h).
    - intros r c. unfold basis_norm.
      rewrite (modulehom_scalar (R := R) (fvec_rec n xs)).
      exact (normed_scalar (nrm := nE) _ _).
    - intros c c'. unfold basis_norm.
      rewrite (modulehom_plus (R := R) (fvec_rec n xs)).
      exact (normed_triangle (nrm := nE) _ _).
  Qed.

  (** Lebl's Exercise 8.2.13 (a): [m ‖c‖ ≤ ‖Σⱼ cⱼ xⱼ‖ ≤ M ‖c‖] with
      [m, M > 0]. *)
  Theorem basis_norm_bounds (hi : lin_indep (R := R) xs)
    : merely {m : R & {M : R & ((0 < m) * (0 < M)
        * (forall c, (m * inner_norm dot c ≤ nE (fvec_rec n xs c))
                     * (nE (fvec_rec n xs c) ≤ M * inner_norm dot c)))%type}}.
  Proof.
    pose proof (euclid_le_norm (hN := isnormed_basis_norm hi) basis_norm) as l.
    strip_truncations. destruct l as [m [hm hl]].
    exact (tr (m; (norm_upper basis_norm;
      (hm, norm_upper_pos (hN := isnormed_basis_norm hi) basis_norm,
       fun c => (hl c, norm_le_euclid (hN := isnormed_basis_norm hi) basis_norm c))))).
  Qed.

(** * 3. Completeness, bounded linear maps and equivalence *)

  Context (hi : lin_indep (R := R) xs) (hs : forall v, span (R := R) xs v).

  #[local] Instance isnormed_basis_norm' : IsNormedModule (fvec (R := R) n) Rabs basis_norm
    := isnormed_basis_norm hi.

  (** The coordinates carry [‖·‖] to [basis_norm]. *)
  Lemma basis_norm_coord_minus (a b : E)
    : basis_norm (basis_coord xs hi hs a - basis_coord xs hi hs b) = nE (a - b).
  Proof.
    unfold basis_norm. rewrite (modulehom_minus (R := R) (fvec_rec n xs)).
    rewrite !fvec_rec_basis_coord. reflexivity.
  Qed.

  (** A normed space with a finite basis is complete. *)
  Theorem iscomplete_norm_basis : IsComplete (norm_dist nE).
  Proof.
    intros u cu.
    assert (cu' : IsCauchy (norm_dist basis_norm) (fun k => basis_coord xs hi hs (u k))).
    { intros e he. pose proof (cu e he) as c. strip_truncations. destruct c as [N hN].
      refine (tr (N; fun a b ha hb => _)).
      change (basis_norm (basis_coord xs hi hs (u a) - basis_coord xs hi hs (u b)) < e).
      rewrite basis_norm_coord_minus. exact (hN a b ha hb). }
    pose proof (iscomplete_norm_rn basis_norm _ cu') as l.
    strip_truncations. destruct l as [x l].
    refine (tr (fvec_rec n xs x; _)).
    apply (snd (is_lim_metric_iff (norm_dist nE) (IsMetric0 := ismetric_norm_dist Rabs nE)
                 u eventually _)). intros e he.
    pose proof (fst (is_lim_metric_iff (norm_dist basis_norm)
                      (IsMetric0 := ismetric_norm_dist Rabs basis_norm)
                      _ eventually x) l e he) as ev.
    refine (filter_imply _ _ _ ev). intros k hk.
    change (basis_norm (x - basis_coord xs hi hs (u k)) < e) in hk.
    change (nE (fvec_rec n xs x - u k) < e).
    rewrite <- (basis_coord_rec xs hi hs x) in hk.
    rewrite basis_norm_coord_minus in hk. exact hk.
  Qed.

  (** Lebl's Exercise 8.2.12 (d): a linear map out of [E] into a normed
      space is bounded. *)
  Theorem isboundedlinear_basis {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} (nF : F -> R)
      {hF : IsNormedModule F Rabs nF} (A : E -> F) `{!IsModuleHom (R := R) A}
    : IsBoundedLinear nE nF A.
  Proof.
    snapply Build_IsBoundedLinear; [exact _ |].
    pose proof (bounded_const basis_norm nF (A o fvec_rec n xs)
                  (IsBoundedLinear := isboundedlinear_rn basis_norm nF _)) as b.
    strip_truncations. destruct b as [c [hc hb]].
    refine (tr (c; (hc, fun v => _))).
    pose proof (hb (basis_coord xs hi hs v)) as h.
    unfold basis_norm in h. rewrite !fvec_rec_basis_coord in h. exact h.
  Qed.

End FinBasis.

(** Lebl's Exercise 8.2.13 (b): on a space with a finite basis any two
    norms bound each other. *)
Theorem norms_equiv_basis `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (n1 n2 : E -> R)
    {h1 : IsNormedModule E Rabs n1} {h2 : IsNormedModule E Rabs n2}
    (xs : Fin n -> E) (hi : lin_indep (R := R) xs) (hs : forall v, span (R := R) xs v)
  : merely {a : R & {b : R & ((0 < a) * (0 < b)
      * (forall v, (a * n1 v ≤ n2 v) * (n2 v ≤ b * n1 v)))%type}}.
Proof.
  pose proof (norms_equiv_rn (basis_norm n1 xs) (basis_norm n2 xs)
                (h1 := isnormed_basis_norm n1 xs hi)
                (h2 := isnormed_basis_norm n2 xs hi)) as e.
  strip_truncations. destruct e as [a [b [[ha hb] he]]].
  refine (tr (a; (b; (ha, hb, fun v => _)))).
  pose proof (he (basis_coord xs hi hs v)) as h.
  unfold basis_norm in h. rewrite fvec_rec_basis_coord in h. exact h.
Qed.

(** * 4. Examples *)

(** The pulled-back norm, by computation. *)
Example basis_norm_at {n : nat} {E : Type} `{Plus E, Zero E, Scalar R E} (nE : E -> R)
    (xs : Fin n -> E) (c : fvec (R := R) n)
  : basis_norm nE xs c = nE (sum_fin n (fun j => scalar (c j) (xs j)))
  := idpath.

(** The coordinates for the standard basis of [Rⁿ] are the vector
    itself. *)
Example basis_coord_fbasis `{ua : Univalence} {n : nat} (v : fvec (R := R) n)
  : basis_coord (fbasis n) (lin_indep_fbasis n) (span_fbasis n) v = v
  := (fvec_rec_fbasis n _)^ @ fvec_rec_basis_coord _ _ _ v.
