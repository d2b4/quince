(** The wedge of a [k]-form and a [1]-form, expanded along the
    transposition that brings each place last: for [b] multilinear and
    alternating on [k] vectors and any [a] on one vector,
    [(b ∧ a)(v) = Σᵢ sgn(τᵢ) b(v ∘ τᵢ ∘ inl) a(vᵢ)]
    ([wedge_alt_one_last]), for [τᵢ] the transposition of [i] with the
    last place. The sum over the permutations of [Fin k.+1] runs over
    pairs of the image [i] of the last place and a permutation [t] of
    the others ([Hierarchy/FinEquiv.equiv_fin_equiv]); the sign of [t]
    cancels against [b]'s, and the [k!] choices of [t] against the
    wedge's [1 / k!]. WedgeOne turns [τᵢ] into the order-preserving
    [fskip].

    Original.

    Contents:
    1. Signs of extensions and transpositions
    2. The expansion along a transposition

    Layer: Tensor.
    Dependencies: Wedge, PermExtend, BlockSign, Alternating, Multilinear;
    Analysis TaylorPoly; LinearAlgebra PermSum; Algebra Transpositions,
    SymmetricGroup, Sign, Module; Combinatorics FiniteTypes, ListSum,
    FiniteSum, FiniteSumTypes, FiniteSumRing, FinArith; Reals Axioms, Ring,
    Pow; Hierarchy FinSets, FinNat, Operations, Notations, Monoid, Ring,
    Update, FinTranspose, FinEquiv; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations Monoid Ring Update
  FinTranspose FinEquiv.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum FiniteSumTypes FiniteSumRing
  FinArith.
From Quince.Algebra Require Import SymmetricGroup Sign Module Transpositions.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import Multilinear Alternating Wedge BlockSign PermExtend WedgeComm.

Local Open Scope hierarchy_scope.

(** Sums of reals use the ring's commutative monoid, as in [Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. Signs of extensions and transpositions *)

Section Signs.

  Context `{Funext}.

  (** [t +E 1] is [PermExtend]'s extension of [t] to the low block. *)
  Lemma sign_ring_extend {k : nat} (t : perm (Fin k))
    : sign_ring (R := R) (t +E 1 : perm (Fin k.+1)) = sign_ring t.
  Proof.
    assert (e : (t +E 1 : perm (Fin k.+1)) = perm_ext_r 1 k t).
    { apply path_equiv, path_forall. intros [j | []]; reflexivity. }
    rewrite e. exact (sign_ring_perm_ext_r 1 k t).
  Qed.

  Lemma sign_ring_tlw_last (k : nat)
    : sign_ring (R := R) (fin_transpose_last_with k (inr tt)) = 1.
  Proof.
    assert (e : fin_transpose_last_with k (inr tt) = perm_id)
      by (apply path_equiv, path_forall; exact (fin_transpose_last_with_last_other k)).
    rewrite e. unfold sign_ring. rewrite sign_id. reflexivity.
  Qed.

  Lemma sign_ring_tlw_inl (k : nat) (i : Fin k)
    : sign_ring (R := R) (fin_transpose_last_with k (inl i)) = - 1.
  Proof.
    assert (e : fin_transpose_last_with k (inl i)
                = @swap (Fin k.+1) (decidablepaths_fin k.+1) (inl i) fin_last)
      by (apply path_equiv, path_forall; exact (transpose_last_with_swap k (inl i))).
    rewrite e. exact (sign_ring_swap (n := k.+1) (inl i) fin_last (inl_ne_inr i tt)).
  Qed.

End Signs.

(** * 2. The expansion along a transposition *)

Section Transposition.

  Context `{Funext} {V : Type} `{Plus V} `{Scalar R V}.

  (** [b ∧ a] reads [b] on the [k] low places and [a] on the last. *)
  Lemma wedge_alt_one_last {k : nat} (b : (Fin k -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b}
    (a : (Fin 1 -> V) -> R) (v : Fin k.+1 -> V)
    : wedge_alt (k := k) (l := 1) b a v
      = sum_fin k.+1 (fun i => sign_ring (fin_transpose_last_with k i)
          * (b (fun j => v (fin_transpose_last_with k i (inl j))) * a (fun _ => v i))).
  Proof.
    unfold wedge_alt.
    rewrite <- (fsum_equiv (equiv_fin_equiv k k)), fsum_prod, <- fsum_fin.
    set (T := fun i : Fin k.+1 => sign_ring (fin_transpose_last_with k i)
          * (b (fun j => v (fin_transpose_last_with k i (inl j))) * a (fun _ => v i))).
    transitivity (/ (Rfact k * Rfact 1) * fsum (fun i => Rfact k * T i)).
    { apply ap, fsum_ext. intro i. rewrite <- fsum_perm_const. apply fsum_ext. intro t.
      change (equiv_fin_equiv k k (i, t))
        with (perm_op (fin_transpose_last_with k i) (t +E 1 : perm (Fin k.+1))).
      rewrite sign_ring_compose, sign_ring_extend.
      pose proof (alternating_perm (R := R) b t
                    (fun j => v (fin_transpose_last_with k i (inl j)))) as hb.
      cbn in hb |- *. unfold T.
      match goal with |- _ * (_ * a ?f) = _ => assert (pa : f = fun _ => v i) end.
      { apply path_forall. intros [[] | []]. exact (ap v (fin_transpose_last_with_last k i)). }
      rewrite hb, pa. change (scalar (sign_ring t) ?y) with (sign_ring (R := R) t * y).
      change (fun _ : Empty + Unit => v i) with (fun _ : Fin 1 => v i).
      generalize (b (fun j : Fin k => v (fin_transpose_last_with k i (inl j))))
        (a (fun _ : Fin 1 => v i)); intros B A.
      transitivity (sign_ring (fin_transpose_last_with k i) * (B * A)
                    * (sign_ring t * sign_ring t)); [ring_paths |].
      rewrite sign_ring_sq. ring_paths. }
    rewrite <- fsum_mult_l. generalize (fsum T); intro X. pose proof (Rfact_pos k) as hp.
    assert (h1 : Rfact 1 = 1) by (rewrite Rfact_S, Rfact_O; cbn; ring_paths).
    rewrite h1. field_paths. exact (Rlt_Req_neq _ _ hp).
  Qed.

End Transposition.
