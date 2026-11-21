(** Bounded bilinear forms as operators. On a real Hilbert space, let
    [a] be bilinear with [|a x y| ≤ m ‖x‖ ‖y‖], and let [A] be its
    operator [form_op], with [a x y = ⟨A x, y⟩] by the Riesz
    representation theorem. Since inner products against every [y]
    determine a vector ([inner_ext]), [A] is linear
    ([ismodulehom_form_op]) and the only map with that property
    ([form_op_unique]). From [‖A x‖² ≤ m² ‖x‖²], [‖A x‖ ≤ m ‖x‖]
    ([form_op_norm_le]), so [A] is a bounded operator
    ([bounded_form_operator]) and [‖A‖ ≤ m] ([op_norm_form_op]). A
    symmetric form gives a self-adjoint operator, a nonnegative one a
    positive operator. A bilinear form with
    [|a x y| ≤ (‖x‖² + ‖y‖²) / 2] is bounded with [m = 1]
    ([isboundedform_half]), by normalising [x] and [y].

    Original. The statement is van Neerven, Functional Analysis (arXiv
    2112.11166v8), Proposition 9.17, p. 316, with its proof on p. 317,
    read for this file, with these differences: the scalars are real,
    so the form is bilinear rather than sesquilinear; the Riesz theorem
    is applied in the second argument, so [A] comes out directly where
    the proof there builds [B] with [a(x, y) = (x | B y)] and takes
    [A = B⋆]; and the self-adjoint and positive cases, and the bound by
    normalising, are added here.

    Contents:
    1. Linearity and uniqueness
    2. The bound
    3. Symmetric and nonnegative forms
    4. A bound by normalising
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Ring.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import Bilinear.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import LinearFunctional.
From Quince.Topology Require Import BilinearForm.
From Quince.Topology Require Import LaxMilgram.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OperatorNorm.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.

Local Open Scope hierarchy_scope.

Section Form.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Local Notation nrm := (inner_norm ip).

  Context (a : V -> V -> R) `{!IsBilinear (R := R) a} (m : R) (bm : IsBoundedForm ip a m).

  Local Notation A := (form_op ip a m bm).

  (** * 1. Linearity and uniqueness *)

  Lemma ismodulehom_form_op : IsModuleHom (R := R) A.
  Proof.
    snapply Build_IsModuleHom.
    - intros x x'. apply (inner_ext ip). intros y.
      rewrite (inner_plus_l ip), <- !(form_op_spec ip a m bm). exact (bilinear_plus_l a x x' y).
    - intros r x. apply (inner_ext ip). intros y.
      rewrite (inner_scalar_l ip), <- !(form_op_spec ip a m bm). exact (bilinear_scalar_l a r x y).
  Qed.

  Theorem form_op_unique (B : V -> V) (h : forall x y, a x y = ip (B x) y) (x : V)
    : B x = A x.
  Proof. apply (inner_ext ip). intros y. exact ((h x y)^ @ form_op_spec ip a m bm x y). Qed.

  (** * 2. The bound *)

  Lemma form_op_norm_le (x : V) : nrm (A x) ≤ m * nrm x.
  Proof.
    apply le_of_square_le; [exact (Rmult_le_pos _ _ (fst bm) (inner_norm_nonneg ip x)) |].
    rewrite (inner_norm_square ip).
    refine (Rle_rewrite_r _ (form_op_bound ip a m bm x)).
    rewrite <- (inner_norm_square ip x). cring_paths.
  Qed.

  #[local] Instance isboundedlinear_form_op : IsBoundedLinear (K := R) nrm nrm A
    := {| bounded_hom := ismodulehom_form_op ; bounded_const := tr (m; (fst bm, form_op_norm_le)) |}.

  (** van Neerven's Proposition 9.17: [a x y = ⟨B x, y⟩] for a linear
      [B] with [‖B x‖ ≤ m ‖x‖]. *)
  Theorem bounded_form_operator
    : {B : V -> V & (IsModuleHom (R := R) B * (forall x y, a x y = ip (B x) y)
                     * (forall x, nrm (B x) ≤ m * nrm x))%type}.
  Proof. exact (A; (ismodulehom_form_op, form_op_spec ip a m bm, form_op_norm_le)). Qed.

  Corollary op_norm_form_op : op_norm (K := R) nrm nrm A ≤ m.
  Proof. exact (op_norm_least nrm nrm A m (fst bm) form_op_norm_le). Qed.

  (** * 3. Symmetric and nonnegative forms *)

  Lemma selfadjoint_form_op (hs : forall x y, a x y = a y x) : IsSelfAdjoint ip A.
  Proof.
    intros u v. rewrite <- (form_op_spec ip a m bm), (inner_sym ip u (A v)),
      <- (form_op_spec ip a m bm).
    exact (hs u v).
  Qed.

  Lemma positiveop_form_op (hp : forall x, 0 ≤ a x x) : IsPositiveOp ip A.
  Proof. intros v. rewrite <- (form_op_spec ip a m bm). exact (hp v). Qed.

End Form.

(** * 4. A bound by normalising *)

(** A bilinear form with [|a x y| ≤ (‖x‖² + ‖y‖²) / 2] is bounded by
    [‖x‖ ‖y‖]: apply the bound to [x / ‖x‖] and [y / ‖y‖]. *)
Lemma isboundedform_half `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsInnerProduct V ip}
    (a : V -> V -> R) `{!IsBilinear (R := R) a}
    (h : forall x y, Rabs (a x y) ≤ (ip x x + ip y y) / 2)
  : IsBoundedForm ip a 1.
Proof.
  split; [exact (Rlt_le_incl _ _ Rlt_0_1) |].
  intros x y.
  assert (zero : forall u, inner_norm ip u ≤ 0 -> u = 0).
  { intros u p. apply (inner_norm_zero_eq ip). exact (Rle_antisym _ _ p (inner_norm_nonneg ip u)). }
  destruct (Rle_lt_dec (inner_norm ip x) 0) as [px | px].
  { rewrite (zero x px), (bilinear_zero_l a y), (inner_norm_zero ip), Rabs_R0.
    refine (Rle_rewrite_r (_ : 0 = _) (Rle_refl 0)). cring_paths. }
  destruct (Rle_lt_dec (inner_norm ip y) 0) as [py | py].
  { rewrite (zero y py), (bilinear_zero_r a x), (inner_norm_zero ip), Rabs_R0.
    refine (Rle_rewrite_r (_ : 0 = _) (Rle_refl 0)). cring_paths. }
  assert (unit : forall u, 0 < inner_norm ip u ->
            (u = scalar (inner_norm ip u) (scalar (/ inner_norm ip u) u))
            * (ip (scalar (/ inner_norm ip u) u) (scalar (/ inner_norm ip u) u) = 1)).
  { intros u p.
    assert (ne : inner_norm ip u <> 0) by (intros e0; rewrite e0 in p; exact (Rlt_irrefl 0 p)).
    pose proof (Rinv_l_left _ ne) as e. split.
    - rewrite <- (scalar_mult (R := R)).
      assert (e' : inner_norm ip u * / inner_norm ip u = 1) by (refine (_ @ e); cring_paths).
      rewrite e'. exact (scalar_one u)^.
    - rewrite (inner_scalar_l ip), (inner_scalar_r ip), <- (inner_norm_square ip u).
      refine (_ @ ap011 mult e e @ _); cring_paths. }
  destruct (unit x px) as [ex ux]. destruct (unit y py) as [ey uy].
  set (x' := scalar (/ inner_norm ip x) x) in *. set (y' := scalar (/ inner_norm ip y) y) in *.
  assert (e : a x y = inner_norm ip x * inner_norm ip y * a x' y').
  { refine (ap011 a ex ey @ _). rewrite (bilinear_scalar_l a), (bilinear_scalar_r a).
    unfold scalar, scalar_self. cring_paths. }
  rewrite e.
  refine (Rle_rewrite_r (_ : inner_norm ip x * inner_norm ip y * 1 = _) (Rabs_mult_le _ _ _ _ _ _)).
  - cring_paths.
  - rewrite Rabs_pos_eq; [exact (Rle_refl _) |].
    exact (Rmult_le_pos _ _ (inner_norm_nonneg ip x) (inner_norm_nonneg ip y)).
  - pose proof (h x' y') as hb. rewrite ux, uy in hb. linarith.
Qed.

(** * 5. Examples *)

(** The operator of the inner product is the identity. *)
Example form_op_inner `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (x : V)
  : form_op ip ip 1 (isboundedform_inner ip) x = x.
Proof. exact (form_op_unique ip ip 1 _ idmap (fun _ _ => idpath) x)^. Qed.
