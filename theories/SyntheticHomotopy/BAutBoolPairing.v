(** The group structure of [BAut Bool]: [Z ** W] is the type of
    equivalences [Z <~> W], again a two-element type; it is symmetric,
    has unit [Bool] on both sides, makes every [Z] its own inverse, and
    is associative, through the "curried two-variable equivalences"
    [baut_bool_pairing_ZZ_Z_symm].

    Re-proved from Coq-HoTT Spaces.BAut.Bool (lines 209-368) onto the
    Quince tower, with upstream's definitions and proofs, over the
    Hierarchy/BAut and BAutBool. Differences: the notation
    [Z ** W] is declared outside the section, so that BAutBoolAut reads
    it; upstream's is local to its section.

    Contents:
    1. The pairing
    2. Units, symmetry and inverses
    3. Associativity

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Spaces.BAut.Bool (lines 209–368); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 147 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Pointed.Core.
From Quince.Hierarchy Require Import BAut MerelyRecHSet.
From Quince.SyntheticHomotopy Require Import BAutBool.

Local Open Scope trunc_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** * 1. The pairing *)

Section AssumeUnivalence.
  Context `{Univalence}.

  (** Homotopically, [BAut Bool] is a [K(Z/2,1)].  In particular, it has a
      (coherent) abelian group structure induced from that of [Z/2].  With our
      definition of [BAut Bool], we can construct this operation as follows.
      *)

  Definition baut_bool_pairing : BAut Bool -> BAut Bool -> BAut Bool.
  Proof.
    intros Z W.
    exists (Z <~> W).
    baut_reduce; simpl.
    apply tr, symmetry.
    exact (path_universe equiv_bool_aut_bool).
  Defined. (* data: the pairing *)

End AssumeUnivalence.

Declare Scope baut_bool_scope.
Notation "Z ** W" := (baut_bool_pairing Z W) : baut_bool_scope.
Local Open Scope baut_bool_scope.

Example baut_bool_pairing_carrier `{Univalence} (Z W : BAut Bool)
  : (Z ** W).1 = (Z <~> W)
  := idpath.

(** * 2. Units, symmetry and inverses *)

Section AssumeUnivalence.
  Context `{Univalence}.

  (** Now [equiv_equiv_inhab_baut_bool_bool] is revealed as simply the
      left unit law of this pairing. *)
  Definition baut_bool_pairing_1Z Z : pt ** Z = Z.
  Proof.
    apply path_baut, equiv_inverse, equiv_equiv_inhab_baut_bool_bool.
    exact true.                   (** This is a choice! *)
  Defined. (* data: a path of [BAut Bool], a 1-type *)

  (** The pairing is obviously symmetric. *)
  Definition baut_bool_pairing_symm Z W : Z ** W = W ** Z.
  Proof.
    apply path_baut, equiv_equiv_inverse.
  Defined. (* data: a path of [BAut Bool], a 1-type *)

  (** Whence we get the right unit law as well. *)
  Definition baut_bool_pairing_Z1 Z : Z ** pt = Z
    := baut_bool_pairing_symm Z pt @ baut_bool_pairing_1Z Z.

  (** Every element is its own inverse. *)
  Definition baut_bool_pairing_ZZ Z : Z ** Z = pt.
  Proof.
    apply symmetry, path_baut_bool_inhab.
    exact equiv_idmap.            (** A choice!  Could be the flip. *)
  Defined. (* data: a path of [BAut Bool], a 1-type *)
  (** * 3. Associativity *)

  (** Associativity is easiest to think about in terms of "curried
      2-variable equivalences".  We start with some auxiliary lemmas. *)
  Definition baut_bool_pairing_ZZ_Z_symm_part1 {Y Z W}
             (e : Y ** (Z ** W)) (z : Z)
  : Y ** W.
  Proof.
    simple refine (equiv_adjointify _ _ _ _).
    + exact (fun y => e y z).
    + intros w.
      destruct (path_baut_bool_inhab W w).
      destruct (path_baut_bool_inhab Z z).
      (** It might be tempting to just say [e^-1 (equiv_idmap _)] here,
          but for the rest of the proof to work, we actually need to choose
          between [idmap] and [negb] based on whether [z] and [w] are equal or
          not. *)
      destruct (dec (z=w)).
      * exact (e^-1 (equiv_idmap _)).
      * exact (e^-1 equiv_negb).
    + intros w.
      destruct (path_baut_bool_inhab W w).
      destruct (path_baut_bool_inhab Z z).
      simpl.
      destruct z,w; simpl; exact (ap10_equiv (eisretr e _) _).
    + intros y.
      destruct (path_baut_bool_inhab Y y).
      destruct (path_baut_bool_inhab Z z).
      destruct (path_baut_bool_inhab W (e y z)).
      simpl.
      case (dec (z = e y z)); intros p; apply moveR_equiv_V;
      destruct (aut_bool_idmap_or_negb (e y)) as [q|q].
      * symmetry; assumption.
      * case (not_fixed_negb z (p @ ap10_equiv q z)^).
      * case (p (ap10_equiv q z)^).
      * symmetry; assumption.
  Defined. (* data: an equivalence *)

  Definition baut_bool_pairing_ZZ_Z_symm_lemma {Y Z W}
             (e : Y ** (Z ** W)) (f : Y ** W)
  : merely Y -> Z.
  Proof.
    pose (k := (fun y => (e y)^-1 (f y))).
    refine (merely_rec_hset k); intros y1 y2.
    destruct (path_baut_bool_inhab Y y1).
    destruct (path_baut_bool_inhab W (f y1)).
    destruct (path_baut_bool_inhab Z (k y1)).
    destruct (aut_bool_idmap_or_negb f) as [p|p];
      refine (ap (e y1)^-1 (ap10_equiv p y1) @ _);
      refine (_ @ (ap (e y2)^-1 (ap10_equiv p y2))^);
      clear p f k; simpl.
    + destruct (dec (y1=y2)) as [p|p].
      { exact (ap (fun y => (e y)^-1 y) p). }
      destruct (aut_bool_idmap_or_negb (e y1)) as [q1|q1];
        destruct (aut_bool_idmap_or_negb (e y2)) as [q2|q2].
      * case (p ((ap e)^-1 (q1 @ q2^))).
      * rewrite q1, q2. exact (negb_ne p).
      * rewrite q1, q2. symmetry. exact (negb_ne (fun r => p r^)).
      * case (p ((ap e)^-1 (q1 @ q2^))).
    + destruct (dec (y1=y2)) as [p|p].
      { exact (ap (fun y => (e y)^-1 (negb y)) p). }
      destruct (aut_bool_idmap_or_negb (e y1)) as [q1|q1];
        destruct (aut_bool_idmap_or_negb (e y2)) as [q2|q2].
      * case (p ((ap e)^-1 (q1 @ q2^))).
      * rewrite q1, q2.
        exact (negb_ne (fun r => p ((ap negb)^-1 r))).
      * rewrite q1, q2. symmetry.
        exact (negb_ne (fun r => p ((ap negb)^-1 r)^)).
      * case (p ((ap e)^-1 (q1 @ q2^))).
  Defined. (* data: a map *)

  Definition baut_bool_pairing_ZZ_Z_symm_map Y Z W
  : Y ** (Z ** W) -> Z ** (Y ** W).
  Proof.
    intros e.
    simple refine (equiv_adjointify (baut_bool_pairing_ZZ_Z_symm_part1 e)
                             _ _ _).
    - intros f.
      exact (baut_bool_pairing_ZZ_Z_symm_lemma e f
               (merely_inhab_baut_bool Y)).
    - intros f.
      apply path_equiv, path_arrow; intros y.
      change ((e y)
                (baut_bool_pairing_ZZ_Z_symm_lemma e f
                  (merely_inhab_baut_bool Y)) = f y).
      refine (ap (e y o baut_bool_pairing_ZZ_Z_symm_lemma e f)
                 (path_ishprop _ (tr y)) @ _).
      simpl. apply eisretr.
    - intros z.
      assert (IsHSet Z) by exact _.
      refine (Trunc_rec _ (merely_inhab_baut_bool Y)); intros y.
      refine (ap (baut_bool_pairing_ZZ_Z_symm_lemma e _)
                 (path_ishprop _ (tr y)) @ _).
      simpl. exact (eissect _ _).
  Defined. (* data: a map *)

  Definition baut_bool_pairing_ZZ_Z_symm_inv Y Z W
  : baut_bool_pairing_ZZ_Z_symm_map Y Z W
    o baut_bool_pairing_ZZ_Z_symm_map Z Y W
    == idmap.
  Proof.
    intros e.
    apply path_equiv, path_arrow; intros z.
    apply path_equiv, path_arrow; intros y.
    reflexivity.
  Qed.

  Definition baut_bool_pairing_ZZ_Z_symm Y Z W
  : Y ** (Z ** W) <~> Z ** (Y ** W).
  Proof.
    exact (equiv_adjointify
              (baut_bool_pairing_ZZ_Z_symm_map Y Z W)
              (baut_bool_pairing_ZZ_Z_symm_map Z Y W)
              (baut_bool_pairing_ZZ_Z_symm_inv Y Z W)
              (baut_bool_pairing_ZZ_Z_symm_inv Z Y W)).
  Defined. (* data: an equivalence *)

  (** Finally, we can prove associativity. *)
  Definition baut_bool_pairing_ZZ_Z Z W Y
  : (Z ** W) ** Y = Z ** (W ** Y).
  Proof.
    refine (baut_bool_pairing_symm (Z ** W) Y @ _).
    refine (_ @ ap (fun X => Z ** X) (baut_bool_pairing_symm Y W)).
    apply path_baut, baut_bool_pairing_ZZ_Z_symm.
  Defined. (* data: a path of [BAut Bool], a 1-type *)

End AssumeUnivalence.
