(** Submodules. A submodule of a left module is an additive subgroup
    closed under scalars. Its elements form a module under the
    restricted operations. A proposition holding at zero and closed
    under sums and scalars is a submodule. The zero submodule, the whole module,
    intersections and sums [N + N' = {n + n'}] are submodules. For a
    module homomorphism the kernel and the image are submodules, and
    so is the preimage of a submodule.

    Re-proved from Coq-HoTT Algebra.Rings.Module ([IsLeftSubmodule],
    [isleftmodule_leftsubmodule], [isleftsubmodule_grp_kernel],
    [isleftsubmodule_grp_image]; the module names no author) onto the
    Quince tower: submodules as predicates with instances; the zero
    and whole submodules, intersections, sums and preimages added. The
    criterion is upstream's [Build_IsLeftSubmodule'] with closure under
    sums and under scalars as two hypotheses, not closure under
    [n + r m] as one.

    Contents:
    1. Submodules and their modules
    2. The criterion; zero, whole, intersections and sums
    3. Kernels, images and preimages

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Module; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 718 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage AbHom Module ModuleHom.

Local Open Scope hierarchy_scope.

(** * 1. Submodules and their modules *)

Class IsSubmodule {R M : Type} `{Plus M, Zero M, Neg M, Scalar R M} (P : M -> Type) := {
  submodule_subgroup :: IsSubgroup (A := M) plus zero neg P ;
  submodule_scalar : forall (r : R) (m : M), P m -> P (scalar r m) }.

Arguments submodule_scalar {R M _ _ _ _} P {_} r m _.

Section Submodule.

  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} (P : M -> Type) `{!IsSubmodule (R := R) P}.

  Definition submodule_carrier : Type := subgroup_carrier P.

  Global Instance plus_submodule : Plus submodule_carrier := subgroup_mul P.
  Global Instance zero_submodule : Zero submodule_carrier := subgroup_one P.
  Global Instance neg_submodule : Neg submodule_carrier := subgroup_neg P.
  Global Instance scalar_submodule : Scalar R submodule_carrier
    := fun r u => (scalar r u.1; submodule_scalar P r u.1 u.2).

  Example scalar_submodule_pr1 (r : R) (u : submodule_carrier) : (scalar r u).1 = scalar r u.1
    := idpath.

  Global Instance isleftmodule_submodule : IsLeftModule R submodule_carrier.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _ _ _) _ _ _ _).
    - exact (isgroup_subgroup P).
    - intros u v. apply path_sigma_hprop. exact (abgroup_comm u.1 v.1).
    - intros r s u. apply path_sigma_hprop. exact (scalar_plus_l r s u.1).
    - intros r u v. apply path_sigma_hprop. exact (scalar_plus_r r u.1 v.1).
    - intros r s u. apply path_sigma_hprop. exact (scalar_mult r s u.1).
    - intro u. apply path_sigma_hprop. exact (scalar_one u.1).
  Qed.

  Global Instance ismodulehom_submodule_incl
    : IsModuleHom (R := R) (pr1 : submodule_carrier -> M)
    := Build_IsModuleHom _ _ _ _ _ _ _ pr1 (fun _ _ => idpath) (fun _ _ => idpath).

End Submodule.

(** * 2. Zero, whole, intersections and sums *)

Section Examples.

  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  (** A proposition holding at zero and closed under sums and scalars is
      a submodule: negation is scaling by [-1]. *)
  Definition issubmodule_criterion (P : M -> Type) `{forall m, IsHProp (P m)} (p0 : P 0)
    (pplus : forall m m' : M, P m -> P m' -> P (m + m'))
    (pscalar : forall (r : R) (m : M), P m -> P (scalar r m)) : IsSubmodule (R := R) P.
  Proof.
    refine (Build_IsSubmodule _ _ _ _ _ _ _ (Build_IsSubgroup _ _ _ _ P _ p0 pplus _) pscalar).
    intros m pm.
    exact (transport P (scalar_neg_l (R := R) one m @ ap neg (scalar_one m)) (pscalar (- one) m pm)).
  Qed.

  Example issubmodule_whole_criterion : IsSubmodule (R := R) (fun _ : M => Unit)
    := issubmodule_criterion _ tt (fun _ _ _ _ => tt) (fun _ _ _ => tt).

  Global Instance issubmodule_zero : IsSubmodule (R := R) (fun m : M => m = 0)
    := Build_IsSubmodule _ _ _ _ _ _ _ issubgroup_trivial
         (fun r m p => ap (scalar r) p @ scalar_zero_r r).

  Global Instance issubmodule_whole : IsSubmodule (R := R) (fun _ : M => Unit)
    := Build_IsSubmodule _ _ _ _ _ _ _ issubgroup_whole (fun _ _ _ => tt).

  Global Instance issubmodule_intersection (P Q : M -> Type) `{!IsSubmodule (R := R) P}
    `{!IsSubmodule (R := R) Q} : IsSubmodule (R := R) (fun m => prod (P m) (Q m))
    := Build_IsSubmodule _ _ _ _ _ _ _ (issubgroup_intersection P Q)
         (fun r m pq => (submodule_scalar P r m (fst pq), submodule_scalar Q r m (snd pq))).

  Definition submodule_sum (P Q : M -> Type) (m : M) : Type
    := merely {p : M & {q : M & prod (prod (P p) (Q q)) (p + q = m)}}.

  Example submodule_sum_zero (P Q : M -> Type) `{!IsSubmodule (R := R) P} `{!IsSubmodule (R := R) Q}
    : submodule_sum P Q 0 := tr (0; 0; (subgroup_unit P, subgroup_unit Q, monoid_unit_l 0)).

  Global Instance issubmodule_sum (P Q : M -> Type) `{!IsSubmodule (R := R) P}
    `{!IsSubmodule (R := R) Q} : IsSubmodule (R := R) (submodule_sum P Q).
  Proof.
    snrefine (Build_IsSubmodule _ _ _ _ _ _ _ _ _).
    - apply issubgroup_criterion; [exact _ | exact (submodule_sum_zero P Q) |].
      intros x y px py. strip_truncations.
      destruct px as [p [q [[pp pq] e]]], py as [p' [q' [[pp' pq'] e']]].
      refine (tr (p - p'; q - q'; (subgroup_op_inv P _ _ pp pp', subgroup_op_inv Q _ _ pq pq', _))).
      rewrite <- e, <- e', (abgroup_inv_op (op := plus) p' q'). exact (abgroup_interchange _ _ _ _).
    - intros r m pm. strip_truncations. destruct pm as [p [q [[pp pq] e]]].
      exact (tr (scalar r p; scalar r q; (submodule_scalar P r p pp, submodule_scalar Q r q pq,
                                          (scalar_plus_r r p q)^ @ ap (scalar r) e))).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 3. Kernels, images and preimages *)

  Context {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    (f : M -> N) `{!IsModuleHom (R := R) f}.

  Global Instance issubmodule_kernel : IsSubmodule (R := R) (kernel (eB := 0) f).
  Proof.
    refine (Build_IsSubmodule _ _ _ _ _ _ _
              (issubgroup_kernel (eA := 0) (invA := neg) (invB := neg) f) _).
    intros r m p. unfold kernel in *. exact (modulehom_scalar f r m @ ap (scalar r) p @ scalar_zero_r r).
  Qed.

  Global Instance issubmodule_image : IsSubmodule (R := R) (image f).
  Proof.
    refine (Build_IsSubmodule _ _ _ _ _ _ _
              (issubgroup_image (eA := 0) (invA := neg) (invB := neg) f) _).
    intros r n p. unfold image in *. strip_truncations. destruct p as [m p].
    exact (tr (scalar r m; modulehom_scalar f r m @ ap (scalar r) p)).
  Qed.

  Global Instance issubmodule_preimage (Q : N -> Type) `{!IsSubmodule (R := R) Q}
    : IsSubmodule (R := R) (fun m => Q (f m)).
  Proof.
    refine (Build_IsSubmodule _ _ _ _ _ _ _
              (issubgroup_preimage (e := 0) (inv := neg) (eB := 0) (invB := neg) f Q) _).
    intros r m p. exact (transport Q (modulehom_scalar f r m)^ (submodule_scalar Q r _ p)).
  Defined. (* data: an instance whose fields are computed with *)

End Examples.
