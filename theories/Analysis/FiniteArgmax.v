(** The maximum of a real family over a merely inhabited finite type,
    and its argmax. Along an enumeration [Fin (S m)] a point where a
    real family is largest is found by comparing, with the decidable
    order of the reals; so on a finite type [X] that is merely
    inhabited an argmax merely exists. Any two argmaxes carry the same
    value, so the kernel's [merely_rec_hset] turns the merely given
    argmax into one real [amax g x0], with no choice. It is at least
    every value of [g], at most every common upper bound, merely
    attained, monotone in [g], and moves by at most [c] when every
    value moves by at most [c]. Unlike FiniteMax's [fmax] it may be
    negative. Example: over [Fin 2] it is [Rmax (g 0) (g 1)].

    Original; Mathlib's [Finset.exists_max_image] and [Finset.sup'] gave
    the statement shapes only.

    Contents:
    1. Argmax along an enumeration
    2. Argmax and maximum over a finite type
    3. Examples

    Layer: Analysis.
    Dependencies: Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Hierarchy Operations, Notations,
    Orders, Ring, OrderedRing, OrderedField; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Constant Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Argmax along an enumeration *)

Definition fin_argmax (m : nat) (g : Fin (S m) -> R)
  : {k : Fin (S m) & forall j, g j ≤ g k}.
Proof.
  induction m as [| m IH].
  - exists (inr tt). intros [[] | []]. exact (Rle_refl _).
  - destruct (IH (fun j => g (inl j))) as [k hk].
    destruct (Rle_lt_dec (g (inl k)) (g (inr tt))) as [l | l].
    + exists (inr tt). intros [j | []].
      * exact (Rle_trans _ _ _ (hk j) l).
      * exact (Rle_refl _).
    + exists (inl k). intros [j | []].
      * exact (hk j).
      * exact (Rlt_le_incl _ _ l).
Defined. (* data: its value is computed with *)

Definition fin_argmax_at (n : nat) (k0 : Fin n) (g : Fin n -> R)
  : {k : Fin n & forall j, g j ≤ g k}.
Proof. destruct n as [| n]; [destruct k0 | exact (fin_argmax n g)]. Defined. (* data: its value is computed with *)

(** * 2. Argmax and maximum over a finite type *)

Section Argmax.

  Context {X : Type} `{Finite X}.

  Definition IsArgmax (g : X -> R) (a : X) : Type := forall a', g a' ≤ g a.

  Lemma argmax_merely (g : X -> R) (x0 : merely X) : merely {a : X & IsArgmax g a}.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    destruct (fin_argmax_at _ (e x0) (fun k => g (e^-1 k))) as [k hk].
    refine (tr (e^-1 k; fun a' => _)).
    exact (transport (fun y => g y ≤ _) (eissect e a') (hk (e a'))).
  Qed.

  Definition argmax_value (g : X -> R) (p : {a : X & IsArgmax g a}) : R := g p.1.

  Global Instance weaklyconstant_argmax_value (g : X -> R) : WeaklyConstant (argmax_value g)
    := fun p q => Rle_antisym _ _ (q.2 p.1) (p.2 q.1).

  Definition amax (g : X -> R) (x0 : merely X) : R
    := merely_rec_hset (argmax_value g) (argmax_merely g x0).

  Lemma amax_at (g : X -> R) (x0 : merely X) (a : X) (h : IsArgmax g a) : amax g x0 = g a.
  Proof.
    unfold amax. exact (ap (merely_rec_hset (argmax_value g)) (path_ishprop _ (tr (a; h)))).
  Qed.

  Lemma amax_ge (g : X -> R) (x0 : merely X) (a : X) : g a ≤ amax g x0.
  Proof.
    refine (Trunc_rec (fun p => _) (argmax_merely g x0)). destruct p as [b hb].
    rewrite (amax_at g x0 b hb). exact (hb a).
  Qed.

  Lemma amax_le (g : X -> R) (x0 : merely X) (c : R) (h : forall a, g a ≤ c) : amax g x0 ≤ c.
  Proof.
    refine (Trunc_rec (fun p => _) (argmax_merely g x0)). destruct p as [b hb].
    rewrite (amax_at g x0 b hb). exact (h b).
  Qed.

  Lemma amax_attained (g : X -> R) (x0 : merely X) : merely {a : X & (IsArgmax g a * (amax g x0 = g a))%type}.
  Proof.
    refine (Trunc_functor (-1) _ (argmax_merely g x0)). intros [a h].
    exact (a; (h, amax_at g x0 a h)).
  Qed.

  Lemma amax_mono (g h : X -> R) (x0 : merely X) (l : forall a, g a ≤ h a)
    : amax g x0 ≤ amax h x0.
  Proof. exact (amax_le g x0 _ (fun a => Rle_trans _ _ _ (l a) (amax_ge h x0 a))). Qed.

  Lemma amax_ext (g h : X -> R) (x0 : merely X) (e : forall a, g a = h a)
    : amax g x0 = amax h x0.
  Proof.
    apply Rle_antisym; apply amax_mono; intros a.
    - exact (transport (fun t => g a ≤ t) (e a) (Rle_refl _)).
    - exact (transport (fun t => t ≤ g a) (e a) (Rle_refl _)).
  Qed.

  Lemma amax_dist (g h : X -> R) (x0 : merely X) (c : R) (l : forall a, Rdist (g a) (h a) ≤ c)
    : Rdist (amax g x0) (amax h x0) ≤ c.
  Proof.
    assert (bound : forall (u v : X -> R), (forall a, Rdist (u a) (v a) ≤ c)
                    -> amax u x0 ≤ amax v x0 + c).
    { intros u v luv. apply amax_le. intros a.
      pose proof (luv a) as la. unfold Rdist in la.
      pose proof (Rle_abs (u a - v a)). pose proof (amax_ge v x0 a). linarith. }
    pose proof (bound g h l) as b1.
    pose proof (bound h g (fun a => transport (fun t => t ≤ c) (Rdist_sym _ _) (l a))) as b2.
    apply Rabs_le; linarith.
  Qed.

End Argmax.

(** * 3. Examples *)

Example amax_fin_two (g : Fin 2 -> R) (x0 : merely (Fin 2))
  : amax g x0 = Rmax (g (inl (inr tt))) (g (inr tt)).
Proof.
  apply Rle_antisym.
  - apply amax_le. intros [[[] | []] | []].
    + exact (Rmax_l _ _).
    + exact (Rmax_r _ _).
  - exact (Rmax_lub _ _ _ (amax_ge g x0 _) (amax_ge g x0 _)).
Qed.

Example fin_argmax_one (g : Fin 1 -> R) : (fin_argmax 0 g).1 = inr tt.
Proof. reflexivity. Qed.
