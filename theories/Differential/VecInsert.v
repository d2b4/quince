(** Inserting a coordinate. [vec_insert k i s t] is the point of
    [R^(k+1)] with [s] at place [i] and the coordinates of [t ∈ R^k] in
    order at the others ([vec_insert_at], [vec_insert_skip]): the face
    [tᵢ = s] of a cube is the image of [vec_insert k i s]. It is
    [vec_snoc (t, s)] read through [fpick k i], the permutation of
    [Fin k.+1] that sends [i] last and the other places, in order, to
    the first [k] ([fpick_equiv]); so the integral over a box can bring
    place [i] last by Measure/LebesgueVecInvariant's permutation
    invariance. Moving along [eᵢ] moves the inserted coordinate
    ([vec_insert_shift]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), section 5.2, pp. 66–67: the faces [c_{i,ρ}] of a
    cube insert [ρ] in the [i]-th slot.

    Contents:
    1. Sending a place last
    2. Inserting a coordinate
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import CompactBox.
From Quince.Tensor Require Import WedgeOne.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Sending a place last *)

(** [fpick k i] sends [i] to the last place and [fskip k i q] to [q]. *)
Fixpoint fpick (k : nat) : Fin k.+1 -> Fin k.+1 -> Fin k.+1
  := match k return Fin k.+1 -> Fin k.+1 -> Fin k.+1 with
     | O => fun _ _ => inr tt
     | S k' => fun i j => match i with
         | inr _ => j
         | inl i' => match j with
             | inr _ => inl (inr tt)
             | inl j' => match fpick k' i' j' with
                 | inl q => inl (inl q)
                 | inr _ => inr tt
                 end
             end
         end
     end.

(** Its inverse. *)
Definition funpick (k : nat) (i : Fin k.+1) (j : Fin k.+1) : Fin k.+1
  := match j with
     | inl q => fskip k i q
     | inr _ => i
     end.

Lemma fpick_at (k : nat) (i : Fin k.+1) : fpick k i i = inr tt.
Proof.
  induction k as [| k IH].
  - reflexivity.
  - destruct i as [i' | []]; [| reflexivity].
    cbn. rewrite IH. reflexivity.
Qed.

Lemma fpick_skip (k : nat) (i : Fin k.+1) (q : Fin k) : fpick k i (fskip k i q) = inl q.
Proof.
  induction k as [| k IH].
  - destruct q.
  - destruct i as [i' | []]; [| reflexivity].
    destruct q as [q' | []]; [| reflexivity].
    cbn. rewrite IH. reflexivity.
Qed.

Lemma funpick_fpick (k : nat) (i j : Fin k.+1) : funpick k i (fpick k i j) = j.
Proof.
  revert i j. induction k as [| k IH]; intros i j.
  - destruct i as [[] | []], j as [[] | []]. reflexivity.
  - destruct i as [i' | []].
    + destruct j as [j' | []]; [| reflexivity].
      pose proof (IH i' j') as e. cbn. destruct (fpick k i' j') as [q | []]; cbn in e |- *.
      * exact (ap inl e).
      * exact (ap inl e).
    + destruct j as [j' | []]; reflexivity.
Qed.

Lemma fpick_funpick (k : nat) (i j : Fin k.+1) : fpick k i (funpick k i j) = j.
Proof.
  destruct j as [q | []].
  - exact (fpick_skip k i q).
  - exact (fpick_at k i).
Qed.

Definition fpick_equiv (k : nat) (i : Fin k.+1) : Fin k.+1 <~> Fin k.+1
  := equiv_adjointify (fpick k i) (funpick k i) (fpick_funpick k i) (funpick_fpick k i).

Lemma fskip_neq (k : nat) (i : Fin k.+1) (q : Fin k) : fskip k i q <> i.
Proof.
  intro p. apply (inl_ne_inr q tt).
  exact ((fpick_skip k i q)^ @ ap (fpick k i) p @ fpick_at k i).
Qed.

(** Every place is [i] or [fskip k i q]. *)
Lemma fskip_cases (k : nat) (i : Fin k.+1) (P : Fin k.+1 -> Type)
  (hi : P i) (hq : forall q, P (fskip k i q)) (j : Fin k.+1) : P j.
Proof.
  refine (transport P (funpick_fpick k i j) _).
  destruct (fpick k i j) as [q | []]; [exact (hq q) | exact hi].
Qed.

(** * 2. Inserting a coordinate *)

Definition vec_insert (k : nat) (i : Fin k.+1) (s : R) (t : Fin k -> R) : Fin k.+1 -> R
  := fun j => vec_snoc (t, s) (fpick k i j).

Lemma vec_insert_at (k : nat) (i : Fin k.+1) (s : R) (t : Fin k -> R)
  : vec_insert k i s t i = s.
Proof. unfold vec_insert. rewrite fpick_at. reflexivity. Qed.

Lemma vec_insert_skip (k : nat) (i : Fin k.+1) (s : R) (t : Fin k -> R) (q : Fin k)
  : vec_insert k i s t (fskip k i q) = t q.
Proof. unfold vec_insert. rewrite fpick_skip. reflexivity. Qed.

(** The inserted point read through [fpick]. *)
Lemma vec_insert_snoc (k : nat) (i : Fin k.+1) (s : R) (t : Fin k -> R)
  : vec_insert k i s t = fun j => vec_snoc (t, s) (fpick_equiv k i j).
Proof. reflexivity. Qed.

(** A step [u] along [eᵢ] moves the inserted coordinate. *)
Lemma vec_insert_shift `{Funext} (k : nat) (i : Fin k.+1) (s u : R) (t : Fin k -> R)
  : vec_insert k i s t + scalar u (fbasis k.+1 i) = vec_insert k i (s + u) t.
Proof.
  apply path_forall. intro j. change (vec_insert k i s t j + u * kronecker k.+1 j i
                                      = vec_insert k i (s + u) t j).
  revert j. refine (fskip_cases k i _ _ _).
  - rewrite !vec_insert_at, kronecker_refl. cring_paths.
  - intro q. rewrite !vec_insert_skip, (kronecker_neq _ _ _ (fskip_neq k i q)). cring_paths.
Qed.

(** * 3. Examples *)

(** Inserting [s] at place [1] of [(t₀, t₁)] gives [(t₀, s, t₁)]. *)
Example vec_insert_one_three (s : R) (t : Fin 2 -> R)
  : (vec_insert 2 (inl (inr tt)) s t (inl (inl (inr tt))) = t (inl (inr tt)))
    * (vec_insert 2 (inl (inr tt)) s t (inl (inr tt)) = s)
    * (vec_insert 2 (inl (inr tt)) s t (inr tt) = t (inr tt)).
Proof. repeat split. Qed.

(** [fpick 2 0] sends [(0, 1, 2)] to [(2, 0, 1)]. *)
Example fpick_zero_three
  : (fpick 2 (inl (inl (inr tt))) (inl (inl (inr tt))) = inr tt)
    * (fpick 2 (inl (inl (inr tt))) (inl (inr tt)) = inl (inl (inr tt)))
    * (fpick 2 (inl (inl (inr tt))) (inr tt) = inl (inr tt)).
Proof. repeat split. Qed.

(** [funpick 2 0] undoes it: the last place goes back to [0], and [0]
    and [1] to [1] and [2]. *)
Example funpick_zero_three
  : (funpick 2 (inl (inl (inr tt))) (inr tt) = inl (inl (inr tt)))
    * (fpick_equiv 2 (inl (inl (inr tt))) (inl (inl (inr tt))) = inr tt)
    * ((fpick_equiv 2 (inl (inl (inr tt))))^-1 (inl (inl (inr tt))) = inl (inr tt))
    * ((fpick_equiv 2 (inl (inl (inr tt))))^-1 (inl (inr tt)) = inr tt).
Proof. repeat split. Qed.

End Classical.
