(** For a compact [T] on a real Hilbert space and [α ≠ 0], if [α] is
    not an eigenvalue then [T − α] is surjective
    ([fredholm_surjective]): Axler's 10.85, (c) implies (b), one half of
    the Fredholm alternative.

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), the proof that (a) implies (b) in 10.85, p. 319,
    with 10.83, p. 318. Were [w₀] outside the range of [A = T − α], the
    ranges of the powers [Aⁿ] ([shift_pow]) would decrease strictly
    ([shift_range_strict], Axler's 10.83 for the injective [A]); each is
    closed; and unit vectors [f_n] in [range Aⁿ] orthogonal to
    [range Aⁿ⁺¹] ([unit_gap]) have [‖T f_j − T f_k‖ ≥ |α|] for [j < k]
    ([unit_gap_separated], Axler's 10.88), against compactness. Axler
    gets [range Aⁿ] closed from 10.77 by writing [Aⁿ = S + (−α)ⁿ I]
    with [S] compact; here [A] is bounded below on the whole space
    (10.78 with no eigenvectors), so [Aⁿ] is too, and
    [FredholmClosedRange.range_closed_of_bounded_below] applies. The
    vector [f_n] is [Aⁿ w₀] minus its orthogonal projection onto
    [range Aⁿ⁺¹], scaled to norm [1]. [T] is bounded as an argument.

    Contents:
    1. Powers of [T − α] and their ranges
    2. Bounded below, injective, closed range
    3. Unit vectors between successive ranges
    4. The theorem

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
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import Subgroup.
From Quince.Algebra Require Import KernelImage.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import ClosedLimit.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import OrthoProjection.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import FredholmSeparated.
From Quince.Functional Require Import FredholmLowerBound.
From Quince.Functional Require Import FredholmClosedRange.

Local Open Scope hierarchy_scope.

Section Surjective.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  #[local] Instance open_surj_V : Open V := open_metric (norm_dist (inner_norm ip)).

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (a : R).

  Local Notation A := (fun v => T v - scalar a v).

  (** * 1. Powers of [T − α] and their ranges *)

  (** [shift_pow n] is [(T − α)ⁿ]. *)
  Fixpoint shift_pow (n : nat) (v : V) : V :=
    match n with
    | O => v
    | S m => T (shift_pow m v) - scalar a (shift_pow m v)
    end.

  Example shift_pow_one (v : V) : shift_pow 1 v = T v - scalar a v := idpath.

  Lemma shift_pow_succ_r (n : nat) (v : V) : shift_pow (S n) v = shift_pow n (A v).
  Proof.
    induction n as [| n IH]; [reflexivity |]. exact (ap (fun w => T w - scalar a w) IH).
  Qed.

  #[export] Instance isboundedlinear_shift_pow (n : nat)
    : IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) (shift_pow n).
  Proof.
    pose proof (isnormed_inner ip). pose proof (isboundedlinear_shift ip T a).
    induction n as [| n IH].
    - exact (isboundedlinear_idmap (K := R) (inner_norm ip)).
    - exact (isboundedlinear_compose (K := R) _ _ _ (shift_pow n) A).
  Qed.

  (** [shift_range n] is the range of [(T − α)ⁿ]. *)
  Definition shift_range (n : nat) (w : V) : HProp := Build_HProp (image (shift_pow n) w).

  Example shift_range_zero (w : V) : shift_range 0 w := tr (w; idpath).

  #[export] Instance issubmodule_shift_range (n : nat) : IsSubmodule (R := R) (shift_range n)
    := issubmodule_image (R := R) (shift_pow n).

  Lemma shift_range_succ (n : nat) (w : V) : shift_range (S n) w -> shift_range n w.
  Proof.
    apply Trunc_functor. intros [x p]. exact (A x; (shift_pow_succ_r n x)^ @ p).
  Qed.

  Lemma shift_range_le (m n : nat) (h : (m <= n)%nat) (w : V)
    : shift_range n w -> shift_range m w.
  Proof.
    induction h as [| n h IH]; [exact idmap |]. intro r. exact (IH (shift_range_succ n w r)).
  Qed.

  (** [T f − T g = α f + (−α g + (A f − A g))]: the splitting of
      Axler's 10.88. *)
  Lemma shift_split (f g : V) : scalar a f + (- scalar a g + (A f - A g)) = T f - T g.
  Proof.
    refine (sg_assoc _ _ _ @ abgroup_comm _ _ @ (abgroup_minus_interchange _ _ _ _)^ @ _).
    exact (ap011 (fun x y => x - y) (group_inv_op_cancel_r (op := plus) _ _)
             (group_inv_op_cancel_r (op := plus) _ _)).
  Qed.

  Lemma shift_range_image (n : nat) (w : V) : shift_range n w -> shift_range (S n) (A w).
  Proof. apply Trunc_functor. intros [x p]. exact (x; ap A p). Qed.

  (** * 2. Bounded below, injective, closed range *)

  Context (ha : a <> 0) (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
    (inj : forall v, T v = scalar a v -> v = 0).

  Lemma shift_pow_bounded_below (n : nat)
    : merely {c : R & prod (0 ≤ c) (forall f, inner_norm ip f ≤ c * inner_norm ip (shift_pow n f))}.
  Proof.
    pose proof (compact_lower_bound ip T a ha cT) as b. strip_truncations.
    destruct b as [r [hr b]]. apply tr.
    assert (b' : forall f, inner_norm ip f ≤ r * inner_norm ip (A f)).
    { intro f. refine (b f (fun z hz => ap (ip f) (inj z hz) @ inner_zero_r ip f)). }
    induction n as [| n [c [hc IH]]].
    - refine (1; (Rle_0_1, fun f => Rle_rewrite_r (Rmult_1_l _)^ (Rle_refl _))).
    - refine (c * r; (Rmult_le_pos _ _ hc (Rlt_le_incl _ _ hr), fun f => _)).
      refine (Rle_trans _ _ _ (IH f) _).
      refine (Rle_rewrite_r (Rmult_assoc _ _ _) (Rmult_le_compat_l _ _ _ hc (b' _))).
  Qed.

  Lemma shift_pow_injective (n : nat) (f g : V) (p : shift_pow n f = shift_pow n g) : f = g.
  Proof.
    pose proof (ishset_metric (norm_dist (inner_norm ip))).
    pose proof (shift_pow_bounded_below n) as b. strip_truncations. destruct b as [c [hc b]].
    apply (group_eq_of_op_inv (op := plus) (unit := zero)). apply (inner_norm_zero_eq ip).
    apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
    refine (Rle_rewrite_r _ (b (f - g))).
    rewrite (modulehom_minus (R := R) (shift_pow n)), p, (group_inv_r (op := plus)),
      (inner_norm_zero ip).
    cring_paths.
  Qed.

  Lemma closed_shift_range (n : nat) : closed (shift_range n).
  Proof.
    apply (closed_of_lim (norm_dist (inner_norm ip))). intros u y hu l.
    pose proof (shift_pow_bounded_below n) as b. strip_truncations. destruct b as [c [hc b]].
    refine (range_closed_of_bounded_below ip (shift_pow n) (fun _ => Build_HProp Unit)
              (fun _ _ _ _ => tt) c hc (fun g _ => b g) (fun f => tr (f; (tt, idpath))) u y hu l);
      [exact _ | exact (isboundedlinear_shift_pow n)].
  Qed.

  (** * 3. Unit vectors between successive ranges *)

  Context (w0 : V) (hw0 : ~ image A w0).

  (** Axler's 10.83: [Aⁿ w₀] is not in [range Aⁿ⁺¹]. *)
  Lemma shift_range_strict (n : nat) : ~ shift_range (S n) (shift_pow n w0).
  Proof.
    intro h. strip_truncations. destruct h as [x p]. rewrite shift_pow_succ_r in p.
    exact (hw0 (tr (x; shift_pow_injective n _ _ p))).
  Qed.

  (** A unit vector of [range Aⁿ] orthogonal to [range Aⁿ⁺¹]. *)
  Lemma unit_gap (n : nat)
    : {f : V & prod (prod (inner_norm ip f = 1) (shift_range n f))
                 (orthogonal_complement ip (shift_range (S n)) f)}.
  Proof.
    pose (x := shift_pow n w0).
    pose (p := ortho_proj ip (shift_range (S n)) (closed_shift_range (S n)) x).
    pose proof (ortho_proj_mem ip (shift_range (S n)) (closed_shift_range (S n)) x) as hp.
    pose proof (ortho_proj_perp ip (shift_range (S n)) (closed_shift_range (S n)) x) as hq.
    assert (hn : 0 < inner_norm ip (x - p)).
    { refine (inner_norm_pos ip _ (fun e => shift_range_strict n _)).
      exact (transport (shift_range (S n))
               (group_eq_of_op_inv (op := plus) (unit := zero) _ _ e)^ hp). }
    refine (scalar (/ inner_norm ip (x - p)) (x - p); ((inner_norm_normalise ip _ hn, _), _)).
    - refine (submodule_scalar (shift_range n) _ _ _).
      refine (subgroup_op (shift_range n) _ _ (tr (w0; idpath)) _).
      exact (subgroup_inv (shift_range n) _ (shift_range_succ n p hp)).
    - intros z hz. cbn. rewrite (inner_scalar_l ip), (hq z hz). cring_paths.
  Qed.

  (** Axler's 10.88: [‖T f_j − T f_k‖ ≥ |α|] for [j < k]. *)
  Lemma unit_gap_separated (j k : nat) (h : (j < k)%nat)
    : Rabs a ≤ inner_norm ip (T (unit_gap j).1 - T (unit_gap k).1).
  Proof.
    destruct (unit_gap j) as [f [[hf rf] of]], (unit_gap k) as [g [[hg rg] og]]. cbn.
    pose (b := - scalar a g + (A f - A g)).
    assert (rb : shift_range (S j) b).
    { refine (subgroup_op (shift_range (S j)) _ _ _ _).
      - refine (subgroup_inv (shift_range (S j)) _ _).
        exact (submodule_scalar (shift_range (S j)) _ _ (shift_range_le _ _ h g rg)).
      - refine (subgroup_op (shift_range (S j)) _ _ (shift_range_image j f rf) _).
        refine (subgroup_inv (shift_range (S j)) _ _).
        exact (shift_range_le _ _ (leq_succ_r h) _ (shift_range_image k g rg)). }
    refine (Rle_rewrite_r _ (norm_ge_orthogonal_unit ip a f b hf (of b rb))).
    exact (ap (inner_norm ip) (shift_split f g)).
  Qed.

  Lemma not_image_absurd : Empty.
  Proof.
    refine (compact_not_separated ip T cT (fun n => (unit_gap n).1) 1
              (fun n => Rle_rewrite_l (fst (fst (unit_gap n).2))^ (Rle_refl 1))
              (Rabs a) (Rabs_pos_lt a ha) unit_gap_separated).
  Qed.

End Surjective.

(** * 4. The theorem *)

(** Axler's 10.85, (c) implies (b): for compact [T] and [α ≠ 0] not an
    eigenvalue, [T − α] is surjective. *)
Theorem fredholm_surjective `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (a : R)
    (ha : a <> 0) (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
    (inj : forall v, T v = scalar a v -> v = 0) (w : V)
  : merely {v : V & T v - scalar a v = w}.
Proof.
  destruct (LEM (merely {v : V & T v - scalar a v = w}) _) as [i | n]; [exact i |].
  elim (not_image_absurd ip T a ha cT inj w n).
Qed.
