(** Homotopy groups of spheres: the fundamental group of the circle is
    the integers, and the homotopy groups of a sphere vanish below its
    dimension. More generally [π_k X] is trivial when [X] is
    [k]-connected, and [π_(k+1) X] when [X] is [k]-truncated, so the
    circle's groups vanish from [π_2] on.

    Re-proved from Coq-HoTT Homotopy.PiSpheres (section [Pi1S1]:
    [pi1_circle], [pi1_s1]; from section [Pi3S2], the vanishing
    [contr_pi_succ_succ_psphere_1]) onto Quince's [Pi1], [pi_pset] and
    [GroupIso], with the integers [Int] under [plus] (Numbers/Int) in
    place of upstream's [abgroup_Z]. The vanishing below the dimension
    upstream leaves to its connectivity lemmas; here it is
    [contr_pi_sphere], by the connectivity of iterated loop spaces.
    [π_n S^n ≅ ℤ] for [n ≥ 2] and [π_3 S² ≅ ℤ] need the Hopf
    construction and are in SyntheticHomotopy/PiSpheresHopf.

    Contents:
    1. The group of integers
    2. The fundamental group of the circle
    3. Vanishing below the connectivity
    4. Vanishing above the truncation level

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Spheres, LoopsFunctor, Pi1, HomotopyGroup;
    Algebra GroupHom, SubgroupFactor; Numbers Int; Hierarchy
    PointedTrunc, Operations, Monoid, AlgebraStructures; HoTT Basics,
    Types, Pointed, Truncations, Spaces.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From HoTT Require Import Spaces.Nat.Core Spaces.Int Spaces.Circle.
From Quince.SyntheticHomotopy Require Import Spheres.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Operations Monoid AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom SubgroupFactor OoGroup.
From Quince.SyntheticHomotopy Require Import LoopsFunctor Pi1 HomotopyGroup.

Local Open Scope pointed_scope.

(** * 1. The group of integers *)

Definition int_group : Group := Build_Group Int plus zero neg _.

Example int_group_op (x y : Int) : group_op int_group x y = int_add x y := idpath.

(** * 2. The fundamental group of the circle *)

(** A pointed equivalence gives an isomorphism of fundamental groups. *)
Definition grp_iso_pi1_pequiv {X Y : pType} (e : X <~>* Y) : GroupIso (Pi1 X) (Pi1 Y).
Proof.
  snrefine (Build_Equiv _ _ (pi1_fmap e) _; _).
  - exact (isequiv_homotopic (Trunc_functor 0 (loops_fun e))
             (fun a => ltac:(strip_truncations; reflexivity))).
  - exact (isgrouphom_pi1_fmap e).
Defined. (* data: an isomorphism, computed with *)

Example grp_iso_pi1_pequiv_tr {X Y : pType} (e : X <~>* Y) (p : loops X)
  : grp_iso_pi1_pequiv e (tr p) = tr (loops_fun e p) := idpath.

Section Pi1Circle.

  Context `{Univalence}.

  (** From the integers: [z] goes to the class of the [z]-th power of
      [loop]. *)
  Definition grp_iso_int_pi1_circle : GroupIso int_group (Pi1 [Circle, base]).
  Proof.
    exists (equiv_tr 0 (loops [Circle, base]) oE equiv_loopCircle_int^-1).
    split. intros a b. exact (ap tr (loopexp_add loop a b)).
  Defined. (* data: an isomorphism, computed with *)

  Example grp_iso_int_pi1_circle_apply (z : Int)
    : grp_iso_int_pi1_circle z = tr (loopexp loop z) := idpath.

  Definition grp_iso_pi1_circle : GroupIso (Pi1 [Circle, base]) int_group
    := group_iso_inverse grp_iso_int_pi1_circle.

  (** [π_1 S¹ ≅ ℤ], with the circle as the 1-sphere. *)
  Definition grp_iso_pi1_s1 : GroupIso (pi_group 0 (psphere 1)) int_group
    := group_iso_compose grp_iso_pi1_circle (grp_iso_pi1_pequiv pequiv_S1_Circle).

End Pi1Circle.

(** * 3. Vanishing below the connectivity *)

Section Connected.

  Context `{Univalence}.

  (** A [(j + k)]-connected type is [k]-connected. *)
  Lemma isconnected_nat_add_l (j k : nat) (X : Type) `{IsConnected (nat_add j k) X}
    : IsConnected k X.
  Proof.
    induction j as [| j IH]; [assumption |].
    apply IH. exact (isconnected_pred (nat_add j k) X).
  Qed.

  (** Each loop space lowers the connectivity by one. *)
  Lemma isconnected_iterated_loops (k j : nat) (X : pType) `{IsConnected (nat_add k j) X}
    : IsConnected j (iterated_loops k X).
  Proof.
    revert X H0. induction k as [| k IH]; intros X HX; [exact HX |].
    pose proof (isconnected_loops (n := nat_add k j) X) as HL.
    exact (isconnected_equiv' j _ (pequiv_iloops_unfold k X)^-1* (IH (loops X) HL)).
  Qed.

  (** [π_k] of a [k]-connected type is trivial. *)
  Global Instance contr_pi_isconnected (k : nat) (X : pType) `{IsConnected k X}
    : Contr (pi_pset k X).
  Proof.
    exact (@isconnected_iterated_loops k 0 X
             (transport (fun m : nat => IsConnected m X) (nat_add_zero_r k)^ H0)).
  Qed.

  (** The [(j+k+1)]-sphere is [(j+k)]-connected, so [π_k S^n] is trivial
      for [k < n]. *)
  Global Instance contr_pi_sphere (k j : nat) : Contr (pi_pset k (psphere (S (nat_add j k)))).
  Proof.
    pose proof (isconnected_sn (trunc_index_inc minus_two (nat_add j k)).+1).
    pose proof (isconnected_nat_add_l j k (psphere (S (nat_add j k)))).
    exact _.
  Qed.

End Connected.

Example contr_pi_1_s2 `{Univalence} : Contr (pi_pset 1 (psphere 2)) := contr_pi_sphere 1 0.

(** * 4. Vanishing above the truncation level *)

Section Truncated.

  Context `{Funext}.

  (** A [k]-truncated type is [(j + k)]-truncated. *)
  Lemma istrunc_nat_add_l (j k : nat) (X : Type) `{IsTrunc k X} : IsTrunc (nat_add j k) X.
  Proof. induction j as [| j IH]; exact _. Qed.

  (** [π_(k+1)] of a [k]-truncated type is trivial. *)
  Global Instance contr_pi_istrunc (k : nat) (X : pType) `{IsTrunc k X}
    : Contr (pi_pset (S k) X).
  Proof.
    pose proof (equiv_istrunc_contr_iterated_loops (S k) X _ (point X)).
    exact _.
  Qed.

End Truncated.

(** The circle is a 1-type, so its homotopy groups vanish from [π_2] on. *)
Global Instance contr_pi_s1 `{Univalence} (j : nat) : Contr (pi_pset (S (S j)) (psphere 1)).
Proof.
  pose proof (istrunc_nat_add_l j 1 (psphere 1)) as T.
  rewrite nat_add_succ_r, nat_add_zero_r in T.
  exact (contr_pi_istrunc (S j) (psphere 1)).
Qed.
