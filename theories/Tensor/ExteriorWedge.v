(** The ordered product of [n] letters in the exterior algebra,
    [ι (v 0) ⋯ ι (v (n-1))], as a map of [n] vectors of [M] into [Λ(M)].
    It is multilinear, since [ι] is linear and the multiplication of an
    algebra is bilinear, and alternating: a product with a repeated
    letter vanishes, because anticommutation moves the later copy next
    to the earlier one and [ι u ι u = 0]. So for [M = Rⁿ] it is
    [det v] times the product of the basis vectors.

    Original, over [Tensor/ExteriorAlgebra], [Tensor/AlternatingDet] and
    [Tensor/MultilinearExpand]; Mathlib [ExteriorAlgebra.ιMulti] read
    for the statement shape.

    Contents:
    1. The ordered product
    2. Multilinearity
    3. A repeated letter, and the product alternating
    4. The determinant
    5. Examples

    Layer: Tensor.
    Dependencies: ExteriorAlgebra, AlternatingDet, Alternating,
    MultilinearExpand, Multilinear; LinearAlgebra PermSum, Determinant;
    Algebra AlgebraOver, SymmetricGroup, Module, ModuleHom, FreeModule;
    Hierarchy Operations, Notations, Monoid, Ring, FinSets, FinSnoc; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid
  Group Ring.
From Quince.Algebra Require Import Module ModuleHom FreeModule AlgebraOver SymmetricGroup.
From Quince.LinearAlgebra Require Import PermSum Determinant.
From Quince.Tensor Require Import Multilinear Alternating MultilinearExpand AlternatingDet
  ExteriorAlgebra.

Local Open Scope hierarchy_scope.

Section Wedge.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Local Notation E := (ealg_carrier (R := R) M).
  Local Notation iota := (ealg_iota (R := R) M).

  (** * 1. The ordered product *)

  (** [ealg_wedge n v] is [ι (v 0) ⋯ ι (v (n-1))]; the last letter is
      the one at [inr tt]. *)
  Fixpoint ealg_wedge (n : nat) : (Fin n -> M) -> E
    := match n with
       | O => fun _ => 1
       | S n => fun v => ealg_wedge n (fun i => v (inl i)) * iota (v (inr tt))
       end.

  Lemma ealg_wedge_fin_snoc {n : nat} (w : Fin n -> M) (x : M)
    : ealg_wedge n.+1 (fin_snoc w x) = ealg_wedge n w * iota x.
  Proof. reflexivity. Qed.

  (** * 2. Multilinearity *)

  Global Instance ismultilinear_ealg_wedge (n : nat)
    : IsMultilinear (R := R) (M := fun _ => M) (ealg_wedge n).
  Proof.
    induction n as [| n IH].
    - constructor; intros v [].
    - constructor.
      + intros v [i | []] x y; rewrite <- (fin_snoc_eta v).
        * rewrite <- !fin_snoc_update_init, !ealg_wedge_fin_snoc.
          exact (ap (fun z => z * _) (multilinear_plus _ i x y) @ ring_distr_r _ _ _).
        * rewrite <- !(fin_snoc_update_last (fun i => v (inl i))), !ealg_wedge_fin_snoc.
          exact (ap (mult _) (modulehom_plus iota x y) @ ring_distr_l _ _ _).
      + intros v [i | []] r x; rewrite <- (fin_snoc_eta v).
        * rewrite <- !fin_snoc_update_init, !ealg_wedge_fin_snoc.
          exact (ap (fun z => z * _) (multilinear_scalar _ i r x) @ (algebra_scalar_mult_l r _ _)^).
        * rewrite <- !(fin_snoc_update_last (fun i => v (inl i))), !ealg_wedge_fin_snoc.
          exact (ap (mult _) (modulehom_scalar iota r x) @ (algebra_scalar_mult_r r _ _)^).
  Qed.

  (** * 3. A repeated letter, and the product alternating *)

  (** A letter already in the product, multiplied on the right, gives
      zero. *)
  Lemma ealg_wedge_repeat (n : nat) (w : Fin n -> M) (i : Fin n)
    : ealg_wedge n w * iota (w i) = 0.
  Proof.
    induction n as [| n IH]; [destruct i |].
    destruct i as [j | []]; cbn [ealg_wedge].
    - rewrite <- (sg_assoc (op := mult)), (ealg_iota_anticomm M), ring_neg_mult_r,
        (sg_assoc (op := mult)), (IH (fun i => w (inl i)) j), ring_mult_0_l.
      exact (group_inv_unit (op := plus)).
    - rewrite <- (sg_assoc (op := mult)), (ealg_iota_sq M).
      exact (ring_mult_0_r _).
  Qed.

  Global Instance isalternating_ealg_wedge (n : nat) : IsAlternating (ealg_wedge n).
  Proof.
    induction n as [| n IH]; intros v a b nab p; [destruct a |].
    destruct a as [a | []], b as [b | []]; cbn [ealg_wedge].
    - rewrite (IH (fun i => v (inl i)) a b (fun q => nab (ap inl q)) p).
      exact (ring_mult_0_l _).
    - rewrite <- p. exact (ealg_wedge_repeat n (fun i => v (inl i)) a).
    - rewrite p. exact (ealg_wedge_repeat n (fun i => v (inl i)) b).
    - elim (nab idpath).
  Qed.

End Wedge.

(** * 4. The determinant *)

(** In [Λ(Rⁿ)], [ι (v 0) ⋯ ι (v (n-1))] is [det v] times
    [ι e₀ ⋯ ι eₙ₋₁]. *)
Theorem ealg_wedge_det `{Funext} {R : Type} `{IsCommutativeRing R} {n : nat}
  (v : Fin n -> fvec (R := R) n)
  : ealg_wedge n v = scalar (det v) (ealg_wedge n (fun i => fbasis n i)).
Proof. exact (alternating_det (ealg_wedge n) v). Qed.

(** Permuting the letters multiplies the product by the sign. *)
Corollary ealg_wedge_perm `{Funext} {R : Type} `{IsCommutativeRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
  {n : nat} (s : perm (Fin n)) (v : Fin n -> M)
  : ealg_wedge n (fun i => v (s i)) = scalar (sign_ring s) (ealg_wedge n v).
Proof. exact (alternating_perm (ealg_wedge n) s v). Qed.

(** * 5. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Example ealg_wedge_two (v : Fin 2 -> M)
    : ealg_wedge (R := R) 2 v
      = 1 * ealg_iota M (v (inl (inr tt))) * ealg_iota M (v (inr tt))
    := idpath.

  (** Vectors with zero determinant have zero product. *)
  Example ealg_wedge_det_zero {n : nat} (v : Fin n -> fvec (R := R) n) (h : det v = 0)
    : ealg_wedge n v = 0.
  Proof. rewrite ealg_wedge_det, h. exact (scalar_zero_l _). Qed.

End Examples.
