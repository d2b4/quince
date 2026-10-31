(** The [k]-linear form of an array. An array [A] of shape [[n; ...; n]]
    with [k] entries (Tensor/Shape) acts on [k] vectors of [Rⁿ] by
    contracting each of its indices with one of them:
    [A(v) = Σ A_{i₁ ⋯ iₖ} v_k(i₁) ⋯ v_1(iₖ)], the first index paired with
    the last vector, as [fin_snoc] of Tensor/MultilinearExpand adds vectors
    at the end. The form is multilinear, and its value at basis vectors
    is the entry of [A] they index, so the form determines the array.
    It is linear in the array as well as in each vector.
    When the entries are read off words, [A_a = Q (word a)], and [Q] is
    unchanged by exchanging the letters at positions [p] and [p + 1],
    the form is unchanged by exchanging the two vectors paired with
    them; for the iterated partials of Tensor/IteratedPartials this
    makes the higher derivative a symmetric multilinear form.

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements; Mathlib [MultilinearMap] for the shapes.

    Contents:
    1. The form of an array
    2. Multilinearity
    3. Values at basis vectors
    4. Exchanging two adjacent vectors
    5. Linearity in the array

    Layer: Tensor.
    Dependencies: MultilinearExpand, Multilinear, TensorArray, Shape;
    Algebra CRingTactic, CRingNormal, FreeModule, Module; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Hierarchy Operations, Notations,
    Monoid, Ring, List, FinSets, FinSnoc, Update; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinSnoc Operations Notations Monoid
  Ring Update.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import CRingNormal CRingTactic Module FreeModule.
From Quince.Tensor Require Import Shape TensorArray Multilinear MultilinearExpand.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section ArrayForm.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} {n : nat}.

  Local Notation V := (fvec (R := R) n).

  (** * 1. The form of an array *)

  Fixpoint array_form (k : nat) : tensor_array (R := R) (shape_repeat k n) -> (Fin k -> V) -> R :=
    match k with
    | O => fun A _ => A tt
    | S k => fun A v => sum_fin n (fun i => v (inr tt) i * array_form k (fun a => A (i, a))
                                                          (fun l => v (inl l)))
    end.

  (** The array whose entry at an index is [Q] of its word. *)
  Definition word_array (k : nat) (Q : list (Fin n) -> R) : tensor_array (R := R) (shape_repeat k n)
    := fun a => Q (word_of_idx k a).

  Example array_form_join (k : nat) (A : tensor_array (R := R) (shape_repeat k.+1 n))
    (w : Fin k -> V) (x : V)
    : array_form k.+1 A (fin_snoc w x) = sum_fin n (fun i => x i * array_form k (fun a => A (i, a)) w)
    := idpath.

  Example word_array_at (Q : list (Fin n) -> R) (i j : Fin n)
    : word_array 2 Q (i, (j, tt)) = Q (i :: j :: nil)
    := idpath.

  (** * 2. Multilinearity *)

  Lemma array_form_last_plus (k : nat) (A : tensor_array (R := R) (shape_repeat k.+1 n))
    (w : Fin k -> V) (x y : V)
    : array_form k.+1 A (fin_snoc w (x + y)) = array_form k.+1 A (fin_snoc w x) + array_form k.+1 A (fin_snoc w y).
  Proof.
    refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext; intro i.
    change ((x i + y i) * array_form k (fun a => A (i, a)) w
            = x i * array_form k (fun a => A (i, a)) w + y i * array_form k (fun a => A (i, a)) w).
    cring_paths.
  Qed.

  Lemma array_form_last_scalar (k : nat) (A : tensor_array (R := R) (shape_repeat k.+1 n))
    (w : Fin k -> V) (r : R) (x : V)
    : array_form k.+1 A (fin_snoc w (scalar r x)) = r * array_form k.+1 A (fin_snoc w x).
  Proof.
    refine (_ @ (sum_fin_mult_l r n _)^). apply sum_fin_ext; intro i.
    change ((r * x i) * array_form k (fun a => A (i, a)) w
            = r * (x i * array_form k (fun a => A (i, a)) w)).
    cring_paths.
  Qed.

  Global Instance ismultilinear_array_form (k : nat) (A : tensor_array (R := R) (shape_repeat k n))
    : IsMultilinear (R := R) (M := fun _ => V) (array_form k A).
  Proof.
    revert A; induction k as [| k IH]; intro A; constructor.
    - intros v [].
    - intros v [].
    - assert (hp : forall (w : Fin k -> V) z l x y,
          array_form k.+1 A (update (fin_snoc w z) l (x + y))
          = array_form k.+1 A (update (fin_snoc w z) l x) + array_form k.+1 A (update (fin_snoc w z) l y)).
      { intros w z [l | []] x y.
        - rewrite <- !fin_snoc_update_init.
          refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext; intro i.
          change (z i * array_form k (fun a => A (i, a)) (update w l (x + y))
                  = z i * array_form k (fun a => A (i, a)) (update w l x)
                    + z i * array_form k (fun a => A (i, a)) (update w l y)).
          rewrite (multilinear_plus (f := array_form k (fun a => A (i, a))) w l x y).
          cring_paths.
        - rewrite <- !fin_snoc_update_last. exact (array_form_last_plus k A w x y). }
      intros v l x y. rewrite <- (fin_snoc_eta v). apply hp.
    - assert (hs : forall (w : Fin k -> V) z l r x,
          array_form k.+1 A (update (fin_snoc w z) l (scalar r x))
          = r * array_form k.+1 A (update (fin_snoc w z) l x)).
      { intros w z [l | []] r x.
        - rewrite <- !fin_snoc_update_init.
          refine (_ @ (sum_fin_mult_l r n _)^). apply sum_fin_ext; intro i.
          change (z i * array_form k (fun a => A (i, a)) (update w l (scalar r x))
                  = r * (z i * array_form k (fun a => A (i, a)) (update w l x))).
          rewrite (multilinear_scalar (f := array_form k (fun a => A (i, a))) w l r x).
          change (z i * (r * array_form k (fun a => A (i, a)) (update w l x))
                  = r * (z i * array_form k (fun a => A (i, a)) (update w l x))).
          cring_paths.
        - rewrite <- !fin_snoc_update_last. exact (array_form_last_scalar k A w r x). }
      intros v l r x. rewrite <- (fin_snoc_eta v). apply hs.
  Qed.

  (** * 3. Values at basis vectors *)

  (** The basis vectors [e_{iₖ}, ..., e_{i₁}] of an index [(i₁, ..., iₖ)]. *)
  Fixpoint idx_basis (k : nat) : idx (shape_repeat k n) -> Fin k -> V :=
    match k with
    | O => fun _ l => match l with end
    | S k => fun a => fin_snoc (idx_basis k (snd a)) (fbasis n (fst a))
    end.

  Theorem array_form_basis (k : nat) (A : tensor_array (R := R) (shape_repeat k n))
    (a : idx (shape_repeat k n))
    : array_form k A (idx_basis k a) = A a.
  Proof.
    revert A a; induction k as [| k IH]; intros A a.
    - destruct a. reflexivity.
    - destruct a as [j a].
      change (sum_fin n (fun i => fbasis n j i * array_form k (fun b => A (i, b)) (idx_basis k a))
              = A (j, a)).
      refine (sum_fin_single n _ j _ @ _).
      + intros i q. unfold fbasis. rewrite (kronecker_neq n i j q). exact (ring_mult_0_l _).
      + unfold fbasis. rewrite kronecker_refl, IH. exact (monoid_unit_l (op := mult) _).
  Qed.

  (** The form determines the array. *)
  Corollary array_form_inj (k : nat) (A B : tensor_array (R := R) (shape_repeat k n))
    (e : array_form k A = array_form k B)
    : A = B.
  Proof.
    apply path_forall; intro a.
    exact ((array_form_basis k A a)^ @ ap (fun F => F (idx_basis k a)) e @ array_form_basis k B a).
  Qed.

  (** * 4. Exchanging two adjacent vectors *)

  (** Exchange the vectors paired with the indices [p] and [p + 1]. *)
  Fixpoint swap_at (p : nat) {k : nat} : (Fin (p + S (S k))%nat -> V) -> Fin (p + S (S k))%nat -> V :=
    match p return (Fin (p + S (S k))%nat -> V) -> Fin (p + S (S k))%nat -> V with
    | O => fun v => fin_snoc (fin_snoc (fun l : Fin k => v (inl (inl l) : Fin (S (S k))))
                                 (v (inr tt : Fin (S (S k)))))
                          (v (inl (inr tt) : Fin (S (S k))))
    | S p => fun v => fin_snoc (swap_at p (k := k) (fun l => v (inl l : Fin (S (p + S (S k)))%nat)))
                            (v (inr tt : Fin (S (p + S (S k)))%nat))
    end.

  Theorem array_form_swap_at (p k : nat) (Q : list (Fin n) -> R)
    (hQ : forall u i j w, length u = p -> length w = k -> Q (u ++ i :: j :: w) = Q (u ++ j :: i :: w))
    (v : Fin (p + S (S k))%nat -> V)
    : array_form (p + S (S k))%nat (word_array (p + S (S k))%nat Q) (swap_at p v)
      = array_form (p + S (S k))%nat (word_array (p + S (S k))%nat Q) v.
  Proof.
    revert Q hQ v; induction p as [| p IH]; intros Q hQ v.
    - set (x := v (inr tt)). set (y := v (inl (inr tt))). set (w := fun l => v (inl (inl l))).
      set (G := fun i j => array_form k (word_array k (fun u => Q (i :: j :: u))) w).
      assert (hG : forall i j, G i j = G j i).
      { intros i j. unfold G. apply ap011; [| reflexivity].
        apply path_forall; intro a. exact (hQ nil i j _ idpath (length_word_of_idx k a)). }
      change (sum_fin n (fun i => y i * sum_fin n (fun j => x j * G i j))
              = sum_fin n (fun i => x i * sum_fin n (fun j => y j * G i j))).
      refine (sum_fin_ext n _ _ (fun i => sum_fin_mult_l _ n _) @ _).
      refine (sum_fin_swap n n _ @ _).
      refine (sum_fin_ext n _ _ (fun j => _ @ (sum_fin_mult_l _ n _)^)).
      apply sum_fin_ext; intro i. rewrite (hG i j). cring_paths.
    - apply sum_fin_ext; intro i. apply ap.
      exact (IH (fun u => Q (i :: u)) (fun u i' j' w hu hw => hQ (i :: u) i' j' w (ap S hu) hw)
               (fun l => v (inl l))).
  Qed.

  (** * 5. Linearity in the array *)

  (** The form of a combination of arrays is the combination of their
      forms. *)
  Theorem array_form_combination (k : nat) {m : nat} (c : Fin m -> R)
    (A : Fin m -> tensor_array (R := R) (shape_repeat k n)) (v : Fin k -> V)
    : array_form k (fun a => sum_fin m (fun i => c i * A i a)) v
      = sum_fin m (fun i => c i * array_form k (A i) v).
  Proof.
    revert A v; induction k as [| k IH]; intros A v.
    - reflexivity.
    - change (sum_fin n (fun j => v (inr tt) j
                * array_form k (fun a => sum_fin m (fun i => c i * A i (j, a))) (fun l => v (inl l)))
              = sum_fin m (fun i => c i * sum_fin n (fun j => v (inr tt) j
                * array_form k (fun a => A i (j, a)) (fun l => v (inl l))))).
      refine (sum_fin_ext n _ _ (fun j => ap (mult (v (inr tt) j)) (IH _ _)
                                         @ sum_fin_mult_l _ m _) @ _).
      refine (sum_fin_swap n m _ @ _).
      refine (sum_fin_ext m _ _ (fun i => _ @ (sum_fin_mult_l _ n _)^)).
      apply sum_fin_ext; intro j. cring_paths.
  Qed.

End ArrayForm.
