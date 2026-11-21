(** For a compact [T] on a real Hilbert space and [α ≠ 0], if [T − α]
    is surjective then [α] is not an eigenvalue ([fredholm_injective]):
    Axler's 10.85, (b) implies (c), the other half of the Fredholm
    alternative.

    Written here, for the statement of Axler, *Measure, Integration &
    Real Analysis* (2020), 10.85, p. 319. Axler gets this half from the
    first applied to the adjoint [T*]; here the first half's argument is run on null spaces
    instead, so no adjoint is needed. If [A = T − α] is surjective and
    [A v₀ = 0] with [v₀ ≠ 0], every power [Aⁿ] is surjective, so some
    [x] has [Aⁿ x = v₀]: then [x] is in [null Aⁿ⁺¹] and not in
    [null Aⁿ] ([null_strict]), and the null spaces, each closed,
    increase strictly. Unit vectors [f_n] in [null Aⁿ⁺¹] orthogonal to
    [null Aⁿ] ([unit_null_gap], chosen by countable choice) have
    [‖T f_k − T f_j‖ ≥ |α|] for [j < k], by Axler's splitting 10.88
    ([FredholmSurjective.shift_split]), against compactness. [T] is
    bounded as an argument.

    Contents:
    1. Null spaces of the powers of [T − α]
    2. Unit vectors between successive null spaces
    3. The theorem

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
From Quince.Hierarchy Require Import Projective.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import Subgroup.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import OrthoProjection.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import FredholmSeparated.
From Quince.Functional Require Import FredholmClosedRange.
From Quince.Functional Require Import FredholmSurjective.

Local Open Scope hierarchy_scope.

Section Injective.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  #[local] Instance open_inj_V : Open V := open_metric (norm_dist (inner_norm ip)).

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (a : R).

  Local Notation A := (fun v => T v - scalar a v).

  (** * 1. Null spaces of the powers of [T − α] *)

  (** [shift_null_pow n] is the null space of [(T − α)ⁿ]. *)
  Definition shift_null_pow (n : nat) (u : V) : HProp
    := Build_HProp (shift_pow T a n u = 0).

  Example shift_null_pow_zero (u : V) : shift_null_pow 0 u = Build_HProp (u = 0) := idpath.

  #[export] Instance issubmodule_shift_null_pow (n : nat)
    : IsSubmodule (R := R) (shift_null_pow n).
  Proof.
    pose proof (isboundedlinear_shift_pow ip T a n).
    exact (issubmodule_kernel (R := R) (shift_pow T a n)).
  Qed.

  Lemma closed_shift_null_pow (n : nat) : closed (shift_null_pow n).
  Proof.
    pose proof (isboundedlinear_shift_pow ip T a n). exact (closed_null ip (shift_pow T a n)).
  Qed.

  Lemma shift_null_pow_succ (n : nat) (u : V) : shift_null_pow n u -> shift_null_pow (S n) u.
  Proof.
    pose proof (isboundedlinear_shift ip T a). intro p. cbn in *.
    rewrite p. exact (modulehom_zero (R := R) A).
  Qed.

  Lemma shift_null_pow_le (m n : nat) (h : (m <= n)%nat) (u : V)
    : shift_null_pow m u -> shift_null_pow n u.
  Proof.
    induction h as [| n h IH]; [exact idmap |]. intro p. exact (shift_null_pow_succ n u (IH p)).
  Qed.

  Lemma shift_null_pow_image (n : nat) (u : V)
    : shift_null_pow (S n) u -> shift_null_pow n (A u).
  Proof. intro p. exact ((shift_pow_succ_r T a n u)^ @ p). Qed.

  (** * 2. Unit vectors between successive null spaces *)

  Context (surj : forall w, merely {v : V & T v - scalar a v = w}).

  Lemma shift_pow_surjective (n : nat) (w : V) : merely {x : V & shift_pow T a n x = w}.
  Proof.
    revert w. induction n as [| n IH]; intro w; [exact (tr (w; idpath)) |].
    pose proof (surj w) as s. strip_truncations. destruct s as [y p].
    refine (Trunc_functor (-1) (fun x => (x.1; ap A x.2 @ p)) (IH y)).
  Qed.

  Context (v0 : V) (hv0 : T v0 = scalar a v0) (nv0 : v0 <> 0).

  Lemma null_strict (n : nat)
    : merely {x : V & prod (shift_null_pow (S n) x) (~ shift_null_pow n x)}.
  Proof.
    refine (Trunc_functor (-1) (fun x => (x.1; (_, fun p => nv0 (x.2^ @ p)))) (shift_pow_surjective n v0)).
    cbn. rewrite x.2. rewrite hv0. exact (group_inv_r (op := plus) _).
  Qed.

  (** A unit vector of [null Aⁿ⁺¹] orthogonal to [null Aⁿ]. *)
  Lemma unit_null_gap (n : nat)
    : merely {f : V & prod (prod (inner_norm ip f = 1) (shift_null_pow (S n) f))
                        (orthogonal_complement ip (shift_null_pow n) f)}.
  Proof.
    refine (Trunc_functor (-1) _ (null_strict n)). intros [x [hx nx]].
    pose (p := ortho_proj ip (shift_null_pow n) (closed_shift_null_pow n) x).
    pose proof (ortho_proj_mem ip (shift_null_pow n) (closed_shift_null_pow n) x) as hp.
    pose proof (ortho_proj_perp ip (shift_null_pow n) (closed_shift_null_pow n) x) as hq.
    assert (hn : 0 < inner_norm ip (x - p)).
    { refine (inner_norm_pos ip _ (fun e => nx _)).
      exact (transport (shift_null_pow n)
               (group_eq_of_op_inv (op := plus) (unit := zero) _ _ e)^ hp). }
    refine (scalar (/ inner_norm ip (x - p)) (x - p); ((inner_norm_normalise ip _ hn, _), _)).
    - refine (submodule_scalar (shift_null_pow (S n)) _ _ _).
      refine (subgroup_op (shift_null_pow (S n)) _ _ hx _).
      exact (subgroup_inv (shift_null_pow (S n)) _ (shift_null_pow_succ n p hp)).
    - intros z hz. cbn. rewrite (inner_scalar_l ip), (hq z hz). cring_paths.
  Qed.

  Lemma null_gap_separated (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
      (ha : a <> 0) : Empty.
  Proof.
    pose (C := fun n => {f : V & prod (prod (inner_norm ip f = 1) (shift_null_pow (S n) f))
                                   (orthogonal_complement ip (shift_null_pow n) f)}).
    pose proof (ishset_metric (norm_dist (inner_norm ip))).
    assert (hC : forall n, IsHSet (C n)) by (intros n; exact _).
    pose proof (hasochoice C hC unit_null_gap) as c. strip_truncations.
    refine (compact_not_separated ip T cT (fun n => (c n).1) 1
              (fun n => Rle_rewrite_l (fst (fst (c n).2))^ (Rle_refl 1))
              (Rabs a) (Rabs_pos_lt a ha) _).
    intros j k h. cbn.
    destruct (c j) as [g [[hg rg] og]], (c k) as [f [[hf rf] of]]. cbn.
    pose (b := - scalar a g + (A f - A g)).
    assert (rb : shift_null_pow k b).
    { refine (subgroup_op (shift_null_pow k) _ _ _ _).
      - refine (subgroup_inv (shift_null_pow k) _ _).
        exact (submodule_scalar (shift_null_pow k) _ _ (shift_null_pow_le _ _ h g rg)).
      - refine (subgroup_op (shift_null_pow k) _ _ (shift_null_pow_image k f rf) _).
        refine (subgroup_inv (shift_null_pow k) _ _).
        refine (shift_null_pow_le j k (leq_trans (leq_succ_r (leq_refl j)) h) _ _).
        exact (shift_null_pow_image j g rg). }
    rewrite <- (minus_sym ip), (inner_norm_neg ip).
    exact (Rle_rewrite_r (ap (inner_norm ip) (shift_split ip T a f g))
             (norm_ge_orthogonal_unit ip a f b hf (of b rb))).
  Qed.

End Injective.

(** * 3. The theorem *)

(** Axler's 10.85, (b) implies (c): for compact [T] and [α ≠ 0] with
    [T − α] surjective, [α] is not an eigenvalue. *)
Theorem fredholm_injective `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (a : R)
    (ha : a <> 0) (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
    (surj : forall w, merely {v : V & T v - scalar a v = w}) (v : V) (hv : T v = scalar a v)
  : v = 0.
Proof.
  pose proof (ishset_metric (norm_dist (inner_norm ip))).
  destruct (LEM (v = 0) _) as [z | nz]; [exact z |].
  elim (null_gap_separated ip T a surj v hv nz cT ha).
Qed.
