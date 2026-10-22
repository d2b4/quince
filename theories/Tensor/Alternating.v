(** Alternating multilinear maps. A multilinear map [f] on families
    [Fin n -> M] is alternating when it vanishes on every family with two
    equal entries. Exchanging two entries then negates the value: with
    the others fixed, [f] is bilinear in the two entries and vanishes on
    the diagonal, so it is antisymmetric. Permuting the entries by [s]
    multiplies the value by the sign of [s], since the permutations
    acting so form a subgroup that contains the transpositions, which
    generate. The Leibniz determinant, as a function of the rows, is
    alternating and multilinear.

    Original, over [Tensor/Multilinear], [Algebra/Transpositions] and
    [LinearAlgebra/Determinant]; Mathlib [AlternatingMap],
    [AlternatingMap.map_swap] and [AlternatingMap.map_perm] read for the
    statement shapes.

    Contents:
    1. Alternating maps
    2. Exchanging two entries
    3. Permuting the entries
    4. The determinant
    5. Examples

    Layer: Tensor.
    Dependencies: Multilinear; LinearAlgebra Determinant, PermSum;
    Algebra Transpositions, SubgroupGenerated, Subgroup, SymmetricGroup, Sign,
    Matrix, FreeModule, Module; Hierarchy Operations, Notations, Monoid,
    Ring; HoTT Basics, Types, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.
From Quince.Algebra Require Import Module SymmetricGroup Sign Subgroup SubgroupGenerated Transpositions
  FreeModule Matrix.
From Quince.LinearAlgebra Require Import PermSum Determinant.
From Quince.Tensor Require Import Multilinear.

Local Open Scope hierarchy_scope.

(** * 1. Alternating maps *)

Class IsAlternating {n : nat} {M N : Type} `{Zero N} (f : (Fin n -> M) -> N)
  := alternating_eq : forall (v : Fin n -> M) (a b : Fin n), a <> b -> v a = v b -> f v = 0.

Arguments alternating_eq {n M N _} f {_} v a b _ _.

Section Alternating.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {n : nat} (f : (Fin n -> M) -> N) `{!IsMultilinear (R := R) (M := fun _ => M) f}
    `{!IsAlternating f}.

  (** * 2. Exchanging two entries *)

  Lemma fupdate_comm (v : Fin n -> M) (a b : Fin n) (nab : a <> b) (x y : M)
    : fupdate (M := fun _ => M) (fupdate (M := fun _ => M) v a x) b y
      = fupdate (M := fun _ => M) (fupdate (M := fun _ => M) v b y) a x.
  Proof.
    apply path_forall. intro j. unfold fupdate.
    destruct (dec_paths b j) as [p | nb], (dec_paths a j) as [q | na]; try reflexivity.
    destruct p, q. exact (Empty_rec (nab idpath)).
  Qed.

  (** [v] with its entries at [a] and [b] replaced by [x] and [y]. *)
  Local Notation upd2 v a b x y
    := (fupdate (M := fun _ => M) (fupdate (M := fun _ => M) v a x) b y).

  Lemma upd2_eta (v : Fin n -> M) (a b : Fin n) : upd2 v a b (v a) (v b) = v.
  Proof. rewrite (fupdate_eta (fun _ => M) v a). exact (fupdate_eta (fun _ => M) v b). Qed.

  Lemma upd2_swap (v : Fin n -> M) (a b : Fin n) : upd2 v a b (v b) (v a) = fun i => v (swap a b i).
  Proof.
    apply path_forall. intro j. destruct (dec_paths b j) as [p | nb].
    - destruct p. rewrite fupdate_same, swap_r. reflexivity.
    - rewrite (fupdate_other _ _ b j _ nb). destruct (dec_paths a j) as [q | na].
      + destruct q. rewrite fupdate_same, swap_l. reflexivity.
      + rewrite (fupdate_other _ _ a j _ na), (swap_other a b j (fun p => na p^) (fun p => nb p^)).
        reflexivity.
  Qed.

  Lemma alternating_upd2_diag (v : Fin n -> M) (a b : Fin n) (nab : a <> b) (x : M)
    : f (upd2 v a b x x) = 0.
  Proof.
    apply (alternating_eq f _ a b nab).
    rewrite (fupdate_other _ _ b a _ (fun p => nab p^)), !fupdate_same. reflexivity.
  Qed.

  (** Bilinear in the two entries and zero on the diagonal. *)
  Lemma alternating_upd2_plus (v : Fin n -> M) (a b : Fin n) (nab : a <> b) (x y : M)
    : f (upd2 v a b x y) + f (upd2 v a b y x) = 0.
  Proof.
    pose proof (alternating_upd2_diag v a b nab (x + y)) as z.
    rewrite (fupdate_comm _ a b nab), (multilinear_plus _ a x y), <- !(fupdate_comm _ a b nab),
      !(multilinear_plus _ b), !(alternating_upd2_diag v a b nab) in z.
    rewrite (monoid_unit_l (op := plus) (unit := zero)), (monoid_unit_r (op := plus) (unit := zero)) in z.
    exact z.
  Qed.

  Theorem alternating_swap (v : Fin n -> M) (a b : Fin n) (nab : a <> b)
    : f (fun i => v (swap a b i)) = - f v.
  Proof.
    pose proof (alternating_upd2_plus v a b nab (v a) (v b)) as z.
    rewrite upd2_eta, upd2_swap in z.
    exact (group_inv_unique _ _ z).
  Qed.

  (** * 3. Permuting the entries *)

  (** The permutations by which [f] is multiplied by the sign. *)
  Definition acts_by_sign (s : perm (Fin n)) : Type
    := forall v : Fin n -> M, f (fun i => v (s i)) = scalar (sign_ring s) (f v).

  Lemma acts_by_sign_swap (a b : Fin n) (nab : a <> b) : acts_by_sign (swap a b).
  Proof.
    intro w. rewrite (sign_ring_swap a b nab), scalar_neg_l, scalar_one.
    exact (alternating_swap w a b nab).
  Qed.

  Lemma acts_by_sign_id : acts_by_sign perm_id.
  Proof. intro w. unfold sign_ring. rewrite sign_id. exact (scalar_one _)^. Qed.

  Lemma acts_by_sign_op (s t : perm (Fin n)) (ps : acts_by_sign s) (pt : acts_by_sign t)
    : acts_by_sign (perm_op s t).
  Proof.
    intro w. refine (pt (fun j => w (s j)) @ _).
    rewrite (ps w), sign_ring_compose, (cring_mult_comm (sign_ring s)). exact (scalar_mult _ _ _)^.
  Qed.

  Lemma acts_by_sign_inv (s : perm (Fin n)) (ps : acts_by_sign s) : acts_by_sign (perm_inv s).
  Proof.
    intro w. pose proof (ps (fun i => w (perm_inv s i))) as q.
    assert (e : (fun i => w (perm_inv s (s i))) = w)
      by (apply path_forall; intro i; exact (ap w (eissect s i))).
    cbn beta in q. rewrite e in q.
    rewrite sign_ring_inv, q, <- scalar_mult, sign_ring_sq. exact (scalar_one _)^.
  Qed.

  Global Instance issubgroup_acts_by_sign : IsSubgroup perm_op perm_id perm_inv acts_by_sign
    := issubgroup_criterion acts_by_sign acts_by_sign_id
         (fun x y px py => acts_by_sign_op x _ px (acts_by_sign_inv y py)).

  Theorem alternating_perm (s : perm (Fin n)) (v : Fin n -> M)
    : f (fun i => v (s i)) = scalar (sign_ring s) (f v).
  Proof.
    refine (generated_rec _ acts_by_sign (fun x hx => _) s (transpositions_generate n s) v).
    destruct hx as [a [b [nab p]]]. destruct p. exact (acts_by_sign_swap a b nab).
  Qed.

End Alternating.

(** * 4. The determinant *)

Section Determinant.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} {n : nat}.

  (** The determinant as a function of the rows. *)
  Global Instance ismultilinear_det
    : IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) (det (n := n)).
  Proof.
    constructor.
    - intros v i x y. refine (det_row_plus _ _ _ i _ _ _).
      + intro j. rewrite !fupdate_same. reflexivity.
      + intros k nk. rewrite !(fupdate_other _ _ i k _ (fun p => nk p^)). reflexivity.
      + intros k nk. rewrite !(fupdate_other _ _ i k _ (fun p => nk p^)). reflexivity.
    - intros v i r x. refine (det_row_scale _ _ i r _ _).
      + intro j. rewrite !fupdate_same. reflexivity.
      + intros k nk. rewrite !(fupdate_other _ _ i k _ (fun p => nk p^)). reflexivity.
  Qed.

  Global Instance isalternating_det : IsAlternating (det (R := R) (n := n)).
  Proof. intros A a b nab e. exact (det_repeated_row a b nab A (fun j => ap (fun r => r j) e)). Qed.

End Determinant.

(** * 5. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** Exchanging two rows of a matrix negates its determinant, now as an
      instance of [alternating_swap]. *)
  Example det_swap_alternating {n : nat} (A : matrix (R := R) n n) (a b : Fin n) (nab : a <> b)
    : det (fun i => A (swap a b i)) = - det A
    := alternating_swap det A a b nab.

  (** A map vanishing on a family with two equal entries: the zero map. *)
  Example isalternating_zero {n : nat} {M N : Type} `{Zero N}
    : IsAlternating (fun _ : Fin n -> M => (0 : N))
    := fun _ _ _ _ _ => idpath.

End Examples.
