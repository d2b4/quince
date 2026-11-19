(** A vector in the first slot. [fprepend a v] is the family
    [(a, v₁, …, v_k)], with [a] at [fin_zero], the slot
    Differential/ExtDeriv's [ext_deriv] fills first; it is built from
    VecInsert's [fpick] ([fprepend_zero], [fprepend_skip]). A
    multilinear map is linear in that slot,
    [b (a, v) = Σₗ aₗ b (eₗ, v)] ([multilinear_fprepend]). Prepending [0]
    is linear ([fprepend_plus], [fprepend_scalar]).

    Original; used by the homotopy operator of the Poincaré lemma
    (Differential/HomotopyOp).

    Contents:
    1. The first slot
    2. Linearity in the first slot
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Update CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module ModuleHom FreeModule.
From Quince.Tensor Require Import Multilinear WedgeOne.
From Quince.Differential Require Import VecInsert.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The first slot *)

(** [fprepend a v] puts [a] at [fin_zero] and [v] after it. *)
Definition fprepend {V : Type} {k : nat} (a : V) (v : Fin k -> V) : Fin k.+1 -> V
  := fun i => match fpick k fin_zero i with
              | inl q => v q
              | inr _ => a
              end.

Lemma fprepend_zero {V : Type} {k : nat} (a : V) (v : Fin k -> V) : fprepend a v fin_zero = a.
Proof. unfold fprepend. rewrite fpick_at. reflexivity. Qed.

Lemma fprepend_skip {V : Type} {k : nat} (a : V) (v : Fin k -> V) (q : Fin k)
  : fprepend a v (fskip k fin_zero q) = v q.
Proof. unfold fprepend. rewrite fpick_skip. reflexivity. Qed.

(** * 2. Linearity in the first slot *)

Section Prepend.

  Context `{Funext}.

  Lemma fprepend_update {V : Type} {k : nat} (a b : V) (v : Fin k -> V)
    : fprepend a v = update (fprepend b v) fin_zero a.
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - rewrite fprepend_zero, update_same. reflexivity.
    - intro q. rewrite fprepend_skip, update_other, fprepend_skip; [reflexivity|].
      intro p. exact (fskip_neq k fin_zero q p^).
  Qed.

  (** A multilinear map is linear in the first slot:
      [b (a, v) = Σₗ aₗ b (eₗ, v)]. *)
  Lemma multilinear_fprepend {n k : nat} (b : (Fin k.+1 -> fvec (R := R) n) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) b}
    (a : fvec (R := R) n) (v : Fin k -> fvec (R := R) n)
    : b (fprepend a v) = sum_fin n (fun l => a l * b (fprepend (fbasis n l) v)).
  Proof.
    set (f := fun c : fvec (R := R) n => b (update (fprepend 0 v) fin_zero c)).
    assert (e : forall c, b (fprepend c v) = f c)
      by (intro c; unfold f; rewrite <- fprepend_update; reflexivity).
    rewrite !e.
    transitivity (f (sum_fin n (fun l => scalar (a l) (fbasis n l)))).
    { apply ap. exact (fvec_decompose n a). }
    pose proof (ismodulehom_multilinear (R := R) b (fprepend 0 v) fin_zero) as hf.
    change (IsModuleHom (R := R) f) in hf.
    rewrite (sum_fin_hom f (modulehom_zero (R := R) f) (modulehom_plus f)).
    apply sum_fin_ext; intro l. rewrite e. exact (modulehom_scalar f (a l) (fbasis n l)).
  Qed.

  Lemma fprepend_plus {k : nat} (t u : fvec (R := R) k)
    : fprepend 0 (t + u) = fprepend 0 t + fprepend 0 u.
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - change (fprepend (0 : R) (t + u) fin_zero = fprepend (0 : R) t fin_zero + fprepend (0 : R) u fin_zero).
      rewrite !fprepend_zero. cring_paths.
    - intro q.
      change (fprepend (0 : R) (t + u) (fskip k fin_zero q)
              = fprepend (0 : R) t (fskip k fin_zero q) + fprepend (0 : R) u (fskip k fin_zero q)).
      rewrite !fprepend_skip. reflexivity.
  Qed.

  Lemma fprepend_scalar {k : nat} (c : R) (t : fvec (R := R) k)
    : fprepend 0 (scalar c t) = scalar c (fprepend 0 t).
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - change (fprepend (0 : R) (scalar c t) fin_zero = c * fprepend (0 : R) t fin_zero).
      rewrite !fprepend_zero. cring_paths.
    - intro q.
      change (fprepend (0 : R) (scalar c t) (fskip k fin_zero q)
              = c * fprepend (0 : R) t (fskip k fin_zero q)).
      rewrite !fprepend_skip. reflexivity.
  Qed.

End Prepend.

(** * 3. Examples *)

Example fprepend_second {V : Type} (a b : V) : fprepend a (fun _ : Fin 1 => b) (inr tt) = b
  := idpath.

Example fprepend_first {V : Type} (a b : V) : fprepend a (fun _ : Fin 1 => b) fin_zero = a
  := idpath.

End Classical.
