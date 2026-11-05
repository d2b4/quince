(** The wedge product of two real-valued maps on families. For [a] on
    families of [k] vectors and [b] on families of [l], [wedge_alt a b]
    on a family [v] of [l + k] vectors is the sum, over every permutation
    [s] of the places, of [sign s] times [a] at the [k] low places of
    [v ∘ s] times [b] at the [l] high places, scaled by [1 / (k! l!)].
    Permuting [v] by [t] reindexes the sum by [t ∘ s], which multiplies
    it by the sign of [t]; so the wedge is alternating, for any [a] and
    [b]. It is multilinear when [a] and [b] are: after [s], an updated
    place lies in the block of one factor, which is linear there, and
    the other factor does not see it. Graded commutativity is in
    [WedgeComm].

    Original. Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), Exercise 7.7 (p. 100), the alternation [Alt] and
    [µ₁ ⋯ µₖ = k! Alt (µ₁ ⊗ ⋯ ⊗ µₖ)], which fixes the normalisation
    [1 / (k! l!)]; read in the rendered page.

    Contents:
    1. The wedge of two maps on families
    2. Multilinearity
    3. Examples

    Layer: Tensor.
    Dependencies: Multilinear, Alternating; LinearAlgebra PermSum;
    Analysis TaylorPoly; Algebra Module, SymmetricGroup, Sign;
    Combinatorics FiniteTypes, FiniteSum, FiniteSumTypes, FiniteSumRing,
    FinArith; Reals Axioms, Derived, Ring, Order; Numbers Linarith;
    Hierarchy Operations, Notations, Monoid, Group, Ring, FinSets, Update;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring
  Update.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes
  FiniteSumRing FinArith.
From Quince.Algebra Require Import Module SymmetricGroup Sign.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import Multilinear Alternating.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** Sums of reals here use the commutative monoid of the ring [R], the
    instance [fsum_mult_l] states its sums with; without this hint the
    search finds the one through [R] as a module over itself, and the
    two do not unify. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. The wedge of two maps on families *)

Section WedgeAlt.

  Context `{Funext} {V : Type}.

  (** [a] reads the [k] low places, [equiv_fin_add l k (inr i)], and [b]
      the [l] high ones. *)
  Definition wedge_alt {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
    (v : Fin (l + k)%nat -> V) : R
    := / (Rfact k * Rfact l)
       * fsum (fun s : Fin (l + k)%nat <~> Fin (l + k)%nat =>
           sign_ring s * (a (fun i => v (s (equiv_fin_add l k (inr i))))
                          * b (fun j => v (s (equiv_fin_add l k (inl j)))))).

  Definition equiv_perm_op_l {n : nat} (s : perm (Fin n)) : perm (Fin n) <~> perm (Fin n).
  Proof.
    refine (equiv_adjointify (perm_op s) (perm_op (perm_inv s)) _ _);
      intro t; apply path_perm; intro x.
    - exact (eisretr s (t x)).
    - exact (eissect s (t x)).
  Defined. (* computes: [equiv_perm_op_l_swap] evaluates it *)

  (** Permuting the family multiplies the wedge by the sign, for any [a]
      and [b]: reindex the sum by [t ↦ s ∘ t]. *)
  Lemma wedge_alt_perm {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
    (v : Fin (l + k)%nat -> V) (s : perm (Fin (l + k)%nat))
    : wedge_alt a b (fun i => v (s i)) = sign_ring s * wedge_alt a b v.
  Proof.
    unfold wedge_alt.
    set (F := fun t : perm (Fin (l + k)%nat) =>
      sign_ring t * (a (fun i => v (t (equiv_fin_add l k (inr i))))
                     * b (fun j => v (t (equiv_fin_add l k (inl j)))))).
    change (fsum (fun s0 : perm (Fin (l + k)%nat) => sign_ring s0 * _)) with (fsum F).
    rewrite <- (fsum_equiv (equiv_perm_op_l s) F).
    transitivity (/ (Rfact k * Rfact l) * (sign_ring s * fsum (fun t => F (equiv_perm_op_l s t)))).
    2: ring_paths.
    rewrite (fsum_mult_l (sign_ring s)). apply ap. apply fsum_ext. intro t. unfold F. cbn.
    rewrite sign_ring_compose.
    transitivity ((sign_ring s * sign_ring s)
      * (sign_ring t * (a (fun i => v (s (t (equiv_fin_add l k (inr i)))))
                        * b (fun j => v (s (t (equiv_fin_add l k (inl j)))))))).
    - rewrite sign_ring_sq. ring_paths.
    - ring_paths.
  Qed.

  (** A family with two equal entries is fixed by their transposition,
      whose sign is [-1], so the wedge there is its own negative. *)
  Global Instance isalternating_wedge_alt {k l : nat} (a : (Fin k -> V) -> R)
    (b : (Fin l -> V) -> R)
    : IsAlternating (wedge_alt a b).
  Proof.
    intros v x y nxy e.
    assert (q : (fun i => v (swap x y i)) = v).
    { apply path_forall. intro i.
      destruct (dec_paths i x) as [p | nx]; [destruct p; rewrite swap_l; exact e^ |].
      destruct (dec_paths i y) as [p | ny]; [destruct p; rewrite swap_r; exact e |].
      rewrite (swap_other x y i nx ny). reflexivity. }
    pose proof (wedge_alt_perm a b v (swap x y)) as w.
    rewrite q, (sign_ring_swap x y nxy) in w.
    linarith.
  Qed.

End WedgeAlt.

(** * 2. Multilinearity *)

Section Multilinearity.

  Context `{Funext} {V : Type} `{Plus V} `{Scalar R V}.

  (** Updating a family at [h i0] and reading it through an injective [h]
      updates the read family at [i0]; reading it outside the image of
      [h] sees no update. *)
  Lemma update_compose {m N : nat} (h : Fin m -> Fin N)
    (hinj : forall i j, h i = h j -> i = j) (v : Fin N -> V) (i0 : Fin m) (y : V)
    : (fun i => update v (h i0) y (h i)) = update (fun i => v (h i)) i0 y.
  Proof.
    apply path_forall. intro i.
    destruct (dec_paths i0 i) as [p | n].
    - destruct p. rewrite !update_same. reflexivity.
    - rewrite !update_other; [reflexivity | exact n | exact (fun p => n (hinj _ _ p))].
  Qed.

  Lemma update_compose_out {m N : nat} (h : Fin m -> Fin N) (v : Fin N -> V) (x : Fin N)
    (y : V) (nx : forall i, x <> h i)
    : (fun i => update v x y (h i)) = fun i => v (h i).
  Proof. apply path_forall. intro i. exact (update_other _ _ _ _ _ (nx i)). Qed.

  Lemma wedge_inj_l {k l : nat} (s : perm (Fin (l + k)%nat)) (i j : Fin l)
    (p : s (equiv_fin_add l k (inl i)) = s (equiv_fin_add l k (inl j))) : i = j.
  Proof. exact (path_sum_inl _ (equiv_inj _ (equiv_inj s p))). Qed.

  Lemma wedge_inj_r {k l : nat} (s : perm (Fin (l + k)%nat)) (i j : Fin k)
    (p : s (equiv_fin_add l k (inr i)) = s (equiv_fin_add l k (inr j))) : i = j.
  Proof. exact (path_sum_inr _ (equiv_inj _ (equiv_inj s p))). Qed.

  Lemma wedge_block_l {k l : nat} (s : perm (Fin (l + k)%nat)) (j0 : Fin l) (i : Fin k)
    : s (equiv_fin_add l k (inl j0)) <> s (equiv_fin_add l k (inr i)).
  Proof. intro p. exact (inl_ne_inr _ _ (equiv_inj _ (equiv_inj s p))). Qed.

  Lemma wedge_block_r {k l : nat} (s : perm (Fin (l + k)%nat)) (i0 : Fin k) (j : Fin l)
    : s (equiv_fin_add l k (inr i0)) <> s (equiv_fin_add l k (inl j)).
  Proof. intro p. exact (inr_ne_inl _ _ (equiv_inj _ (equiv_inj s p))). Qed.

  (** Each term of the sum: the place [x] lies, after [s], in the block of
      [a] or of [b]; the factor reading it is linear there, and the other
      does not see the update. *)
  Global Instance ismultilinear_wedge_alt {k l : nat} (a : (Fin k -> V) -> R)
    (b : (Fin l -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) a}
    `{!IsMultilinear (R := R) (M := fun _ => V) b}
    : IsMultilinear (R := R) (M := fun _ => V) (wedge_alt a b).
  Proof.
    constructor.
    - intros v x y z. unfold wedge_alt.
      match goal with |- ?c * fsum ?f = ?c * fsum ?g + ?c * fsum ?h =>
        transitivity (c * (fsum g + fsum h)); [apply ap | ring_paths] end.
      refine (_ @ fsum_plus _ _). apply fsum_ext. intro s.
      assert (hx : s (equiv_fin_add l k ((equiv_fin_add l k)^-1 (s^-1 x))) = x)
        by (rewrite !eisretr; reflexivity).
      revert hx. generalize ((equiv_fin_add l k)^-1 (s^-1 x)). intros [j0 | i0] hx; destruct hx.
      + rewrite !(update_compose_out (fun i => s (equiv_fin_add l k (inr i))) v _ _
                    (wedge_block_l s j0)).
        rewrite !(update_compose (fun j => s (equiv_fin_add l k (inl j))) (wedge_inj_l s) v j0).
        pose proof (@multilinear_plus R l (fun _ => V) _ _ R _ _ b _
                      (fun j => v (s (equiv_fin_add l k (inl j)))) j0 y z) as e.
        rewrite e. ring_paths.
      + rewrite !(update_compose_out (fun j => s (equiv_fin_add l k (inl j))) v _ _
                    (wedge_block_r s i0)).
        rewrite !(update_compose (fun i => s (equiv_fin_add l k (inr i))) (wedge_inj_r s) v i0).
        pose proof (@multilinear_plus R k (fun _ => V) _ _ R _ _ a _
                      (fun i => v (s (equiv_fin_add l k (inr i)))) i0 y z) as e.
        rewrite e. ring_paths.
    - intros v x r y. unfold wedge_alt.
      match goal with |- ?c * fsum ?f = scalar ?r (?c * fsum ?g) =>
        transitivity (c * (r * fsum g));
          [apply ap | change (scalar r ?w) with (r * w); ring_paths] end.
      rewrite (fsum_mult_l r). apply fsum_ext. intro s.
      assert (hx : s (equiv_fin_add l k ((equiv_fin_add l k)^-1 (s^-1 x))) = x)
        by (rewrite !eisretr; reflexivity).
      revert hx. generalize ((equiv_fin_add l k)^-1 (s^-1 x)). intros [j0 | i0] hx; destruct hx.
      + rewrite !(update_compose_out (fun i => s (equiv_fin_add l k (inr i))) v _ _
                    (wedge_block_l s j0)).
        rewrite !(update_compose (fun j => s (equiv_fin_add l k (inl j))) (wedge_inj_l s) v j0).
        pose proof (@multilinear_scalar R l (fun _ => V) _ _ R _ _ b _
                      (fun j => v (s (equiv_fin_add l k (inl j)))) j0 r y) as e.
        rewrite e. change (scalar r ?w) with (r * w). ring_paths.
      + rewrite !(update_compose_out (fun j => s (equiv_fin_add l k (inl j))) v _ _
                    (wedge_block_r s i0)).
        rewrite !(update_compose (fun i => s (equiv_fin_add l k (inr i))) (wedge_inj_r s) v i0).
        pose proof (@multilinear_scalar R k (fun _ => V) _ _ R _ _ a _
                      (fun i => v (s (equiv_fin_add l k (inr i)))) i0 r y) as e.
        rewrite e. change (scalar r ?w) with (r * w). ring_paths.
  Qed.

End Multilinearity.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.

  (** The wedge of two maps on empty families is their product. *)
  Example wedge_alt_zero_zero {V : Type} (x y : R) (v : Fin 0 -> V)
    : wedge_alt (k := 0) (l := 0) (fun _ => x) (fun _ => y) v = x * y.
  Proof.
    unfold wedge_alt. rewrite (fsum_single _ perm_id).
    - unfold sign_ring. rewrite sign_id, Rfact_O, !Rmult_1_l.
      pose proof (Rinv_l 1 R1_neq_R0) as e. rewrite Rmult_1_l in e.
      rewrite e. exact (Rmult_1_l _).
    - intros s n. destruct (n (path_perm (fun i => Empty_rec i))).
  Qed.

  (** Left composition by a transposition, computed. *)
  (** Left composition and conjugation, computed. *)
  Example equiv_perm_op_l_swap
    : fin_to_nat (equiv_perm_op_l (swap (X := Fin 3) fin_zero fin_last) perm_id fin_zero)
      = 2%nat := idpath.

End Examples.
