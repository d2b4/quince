(** Forms with compact support. [w] has compact support when it vanishes off a box
    ([HasCompactSupport]). Then its partials vanish off a larger box
    ([partial_vanishes], [ext_deriv_vanishes]), as do its faces on the walls of that
    box ([face_hi], [face_lo]) and its slice [x₀ = 0] ([slice_vanishes]).

    Original, for Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), Theorem 9.9, step 1 (p. 119): the coefficients vanish outside the box
    "(9.2)", and they and their partials vanish along its walls.

    Contents:
    1. Compact support
    2. The partials off a larger box
    3. The faces of the larger box

    Layer: Differential.
    Dependencies: Forms, FormPartials, ExtDeriv, ExtDerivExpand, VecInsert, VecPrepend;
    Tensor IteratedPartialsOpen, WedgeOne; Topology CompactBox; Analysis Derivatives,
    PartialIncrement, Rolle, OpenVec; Algebra FreeModule, Module; Combinatorics ListSum,
    FiniteSum; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, Dist; Hierarchy
    List, FinSets, Operations, Notations, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import Derivatives PartialIncrement Rolle OpenVec.
From Quince.Topology Require Import CompactBox.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne.
From Quince.Differential Require Import Forms FormPartials ExtDeriv ExtDerivExpand VecInsert VecPrepend.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Compact support *)

(** [w] vanishes off a box. *)
Definition HasCompactSupport `{Funext} {n k : nat} (w : form n k) : Type
  := merely {r : R & forall x, (vec_box (fun _ => - r) (fun _ => r) x -> Empty) -> forall v, w x v = 0}.

Example hascompactsupport_at `{Funext} {n k : nat} (w : form n k)
  : HasCompactSupport w
    = merely {r : R & forall x, (vec_box (fun _ => - r) (fun _ => r) x -> Empty) -> forall v, w x v = 0}
  := idpath.

Section CompactSupport.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Example hascompactsupport_zero {n k : nat} : HasCompactSupport (fun (_ : fvec (R := R) n) (_ : Fin k -> fvec (R := R) n) => 0)
    := tr (0; fun _ _ _ => idpath).

  Lemma le_abs_both (r : R) : prod (r ≤ Rabs r) (- r ≤ Rabs r).
  Proof.
    destruct (Rle_lt_dec 0 r) as [h | h].
    - rewrite (Rabs_pos_eq _ h). split; linarith.
    - rewrite (Rabs_left _ h). split; linarith.
  Qed.

  (** A point off a box has a coordinate outside it. *)
  Lemma out_of_box {n : nat} (s : R) (x : fvec (R := R) n)
    (nb : vec_box (fun _ => - s) (fun _ => s) x -> Empty)
    : merely {j : Fin n & sum (s < x j) (x j < - s)}.
  Proof.
    destruct (LEM (merely {j : Fin n & sum (s < x j) (x j < - s)}) _) as [h | h]; [exact h |].
    apply Empty_rec, nb. intro j.
    destruct (Rle_lt_dec (- s) (x j)) as [a | a].
    - destruct (Rle_lt_dec (x j) s) as [b | b].
      + exact (a, b).
      + exact (Empty_rec (h (tr (j; inl b)))).
    - exact (Empty_rec (h (tr (j; inr a)))).
  Qed.

  Context {n : nat} (w : form n.+1 n) (P : list (Fin n.+1) -> form n.+1 n)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
    (r : R) (hr : forall x, (vec_box (fun _ => - r) (fun _ => r) x -> Empty) -> forall v, w x v = 0)
    (s : R) (h1 : r + 1 ≤ s) (h2 : - r + 1 ≤ s).

  (** * 2. The partials off a larger box *)

  Lemma w_out (y : fvec (R := R) n.+1) (j : Fin n.+1) (h : sum (r < y j) (y j < - r))
    (v : Fin n -> fvec (R := R) n.+1) : w y v = 0.
  Proof.
    refine (hr y (fun hb => _) v). destruct (hb j) as [a b].
    destruct h as [h | h]; [exact (Rlt_not_le _ _ h b) | exact (Rlt_not_le _ _ h a)].
  Qed.

  Theorem partial_vanishes (x : fvec (R := R) n.+1) (j : Fin n.+1) (out : sum (s < x j) (x j < - s))
    (i : Fin n.+1) (v : Fin n -> fvec (R := R) n.+1) : P (i :: nil) x v = 0.
  Proof.
    assert (hg : rpartial (fun y => w y v) x i (P (i :: nil) x v)).
    { refine (transport (fun G => rpartial G x i _) (path_forall _ _ (fun z => _))
                (snd (fst (hP v)) nil (leq_refl 1) x tt i)).
      exact (fst (fst (hP v)) z tt). }
    assert (val : forall t : R, Rdist t 0 < 1 -> w (x + scalar t (fbasis n.+1 i)) v = 0).
    { intros t ht. destruct (Rdist_lt_bounds _ _ _ ht) as [t1 t2].
      apply (w_out _ j).
      change (sum (r < x j + t * kronecker n.+1 j i) (x j + t * kronecker n.+1 j i < - r)).
      destruct (dec_paths j i) as [e | ne].
      - destruct e. rewrite kronecker_refl.
        destruct out as [ho | ho]; [left | right]; linarith.
      - rewrite (kronecker_neq _ _ _ ne).
        destruct out as [ho | ho]; [left | right]; linarith. }
    refine (deriv_local_max (fun t => w (x + scalar t (fbasis n.+1 i)) v) 0 _ 1 hg Rlt_0_1 _).
    intros t ht. assert (h0 : Rdist 0 0 < 1) by (rewrite Rdist_eq; exact Rlt_0_1).
    cbn beta. rewrite (val t ht), (val 0 h0). exact (Rle_refl 0).
  Qed.

  Theorem ext_deriv_vanishes (x : fvec (R := R) n.+1)
    (nb : vec_box (fun _ => - s) (fun _ => s) x -> Empty)
    : ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i) = 0.
  Proof.
    assert (hD : forall j, IsFormOn (fun _ => Build_HProp Unit) (P (j :: nil))).
    { intro j. exact (isformon_partials _ isopenvec_full 1 w P hw hP (j :: nil) (leq_refl 1)). }
    pose proof (out_of_box s x nb) as hj. strip_truncations. destruct hj as [j out].
    rewrite (ext_deriv_basis _ _ hD x tt).
    refine (sum_fin_ext _ _ (fun _ => 0) (fun i => _) @ sum_fin_zero _).
    rewrite (partial_vanishes x j out i). ring_paths.
  Qed.

  (** * 3. The faces of the larger box *)

  Lemma face_hi (i : Fin n.+1) (t : fvec (R := R) n) (v : Fin n -> fvec (R := R) n.+1)
    : w (vec_insert n i s t) v = 0.
  Proof.
    apply (w_out _ i). left. rewrite vec_insert_at. linarith.
  Qed.

  Lemma face_lo (i : Fin n.+1) (t : fvec (R := R) n) (v : Fin n -> fvec (R := R) n.+1)
    : w (vec_insert n i (- s) t) v = 0.
  Proof.
    apply (w_out _ i). right. rewrite vec_insert_at. linarith.
  Qed.

  Lemma vec_insert_first (c : R) (t : fvec (R := R) n) : vec_insert n fin_zero c t = fprepend c t.
  Proof.
    apply path_forall. refine (fskip_cases n fin_zero _ _ _).
    - rewrite vec_insert_at, fprepend_zero. reflexivity.
    - intro q. rewrite vec_insert_skip, fprepend_skip. reflexivity.
  Qed.

  Lemma s_pos : 0 < s.
  Proof. linarith. Qed.

  (** Off the box, the slice [x₀ = 0] of [w] vanishes. *)
  Lemma slice_vanishes (t : fvec (R := R) n) (nb : vec_box (fun _ => - s) (fun _ => s) t -> Empty)
    (v : Fin n -> fvec (R := R) n.+1) : w (fprepend 0 t) v = 0.
  Proof.
    refine (hr _ (fun hb => nb (fun q => _)) v).
    pose proof (hb (fskip n fin_zero q)) as [a b]. cbn beta in a, b.
    rewrite fprepend_skip in a, b. split; linarith.
  Qed.

End CompactSupport.
