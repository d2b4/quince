(** [BAut Bool], the type of two-element types: its nontrivial central
    loop [negb_center_baut_bool], whose components flip each [Z]; every
    automorphism of a [Z] is the identity or the flip; each [Z] is
    merely inhabited, and an element [z : Z] gives an equivalence
    [Bool <~> Z], so that [Z <~> (Bool <~> Z)].

    Re-proved from Coq-HoTT Spaces.BAut.Bool (lines 1–208) onto the
    Quince tower, with upstream's definitions and proofs, over the
    Hierarchy/BAut, BAutCenter. BAutBoolPairing makes [BAut Bool] a group
    from it.

    Contents:
    1. The nontrivial central homotopy
    2. Connectedness
    3. Equivalence types

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Spaces.BAut.Bool (lines 1–208); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 181 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Truncations.Connectedness Pointed.Core.
From Quince.Hierarchy Require Import BAut BAutCenter.

Local Open Scope trunc_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section AssumeUnivalence.
  Context `{Univalence}.

  (** * 1. The nontrivial central homotopy *)

  (** The equivalence [Bool <~> (Bool <~> Bool)], and particularly its
      consequence [abelian_aut_bool], implies that [BAut Bool] has a
      nontrivial center.  *)

  Definition negb_center_baut_bool
  : forall (Z:BAut Bool), Z = Z.
  Proof.
    apply center_baut; try exact _.
    exists equiv_negb.
    intros g; apply abelian_aut_bool.
  Defined. (* data: the flip at each [Z], read through [..1] *)

  Definition nontrivial_negb_center_baut_bool
  : negb_center_baut_bool <> (fun Z => idpath Z).
  Proof.
    intros oops.
    pose (p := ap10_equiv
                 ((ap (center_baut Bool))^-1
                  (oops @ (id_center_baut Bool)^))..1 true).
    exact (false_ne_true p).
  Qed.

  (** In particular, every element of [BAut Bool] has a canonical flip
      automorphism.  *)
  Definition negb_baut_bool (Z : BAut Bool) : Z <~> Z
    := equiv_path Z Z (negb_center_baut_bool Z)..1.

  Definition negb_baut_bool_ne_idmap (Z : BAut Bool)
  : negb_baut_bool Z <> equiv_idmap Z.
  Proof.
    intros oops.
    apply nontrivial_negb_center_baut_bool.
    apply path_forall; intros Z'.
    pose (p := merely_path_component Z Z').
    clearbody p. strip_truncations.
    destruct p.
    unfold negb_baut_bool in oops.
    apply moveL_equiv_V in oops.
    refine (_ @ ap (equiv_path_sigma_hprop _ _)
                   (oops @ path_universe_1) @ _).
    - symmetry.
      exact (eisretr (equiv_path_sigma_hprop Z Z) _).
    - apply moveR_equiv_M; reflexivity.
  Qed.

  (** If [Z] is [Bool], then the flip is the usual one. *)
  Definition negb_baut_bool_bool_negb
  : negb_baut_bool pt = equiv_negb.
  Proof.
    pose (c := aut_bool_idmap_or_negb (negb_baut_bool pt)).
    destruct c.
    - pose (negb_baut_bool_ne_idmap pt p).
      contradiction.
    - assumption.
  Qed.

  Definition ap_pr1_negb_baut_bool_bool
  : (negb_center_baut_bool pt)..1 = path_universe negb.
  Proof.
    apply moveL_equiv_V.
    exact negb_baut_bool_bool_negb.
  Qed.

  (** Moreover, we can show that every automorphism of a [Z : BAut Bool]
      must be either the flip or the identity. *)
  Definition aut_baut_bool_idmap_or_negb (Z : BAut Bool) (e : Z <~> Z)
  : (e = equiv_idmap Z) + (e = negb_baut_bool Z).
  Proof.
    assert (IsHProp ((e = equiv_idmap Z) + (e = negb_baut_bool Z))).
    { apply ishprop_sum; try exact _.
      intros p q; exact (negb_baut_bool_ne_idmap Z (q^ @ p)). }
    baut_reduce.
    case (aut_bool_idmap_or_negb e).
    - intros p; exact (inl p).
    - intros q; apply inr.
      exact (q @ negb_baut_bool_bool_negb^).
  Qed.

  (** * 2. Connectedness *)

  #[export] Instance isminusoneconnected_baut_bool `{Funext} (Z : BAut Bool)
  : IsConnected (-1) Z.
  Proof.
    baut_reduce.
    rapply contr_inhabited_hprop.
    exact (tr true).
  Qed.

  Definition merely_inhab_baut_bool `{Funext} (Z : BAut Bool)
  : merely Z
    := center (merely Z).

  (** * 3. Equivalence types *)

  (** As soon as an element of [BAut Bool] is inhabited, it is (purely)
      equivalent to [Bool].  (Of course, every element of [BAut Bool] is
      *merely* inhabited, since [Bool] is.)  In fact, it is equivalent in
      two canonical ways.

      First we define the function that will be the equivalence. *)
  Definition inhab_baut_bool_from_bool (t : Bool)
             (Z : BAut Bool) (z : Z)
  : Bool -> Z
    := fun b => if t then
                  if b then z else negb_baut_bool Z z
                else
                  if b then negb_baut_bool Z z else z.

  (** We compute this in the case when [Z] is [Bool]. *)
  Definition inhab_baut_bool_from_bool_bool (t : Bool)
  : inhab_baut_bool_from_bool t pt =
    fun (z : point (BAut Bool)) (b : Bool) =>
      if t then
        if b then z else negb z
      else
        if b then negb z else z.
  Proof.
    apply path_forall; intros z'; simpl in z'.
    apply path_forall; intros b.
    destruct z', b, t; simpl;
    try reflexivity;
    try apply (ap10_equiv negb_baut_bool_bool_negb).
  Qed.

  (** Now we show that it is an equivalence. *)
  #[export] Instance isequiv_inhab_baut_bool_from_bool (t : Bool)
         (Z : BAut Bool) (z : Z)
  : IsEquiv (inhab_baut_bool_from_bool t Z z).
  Proof.
    baut_reduce.
    refine (transport IsEquiv (ap10 (inhab_baut_bool_from_bool_bool t)^ z) _).
    simpl in z; destruct z, t; simpl.
    - refine (isequiv_homotopic idmap _); intros []; reflexivity.
    - exact isequiv_negb.
    - exact isequiv_negb.
    - refine (isequiv_homotopic idmap _); intros []; reflexivity.
  Defined. (* data: the inverse *)

  Definition equiv_inhab_baut_bool_bool (t : Bool)
             (Z : BAut Bool) (z : Z)
  : Bool <~> Z
    := Build_Equiv _ _ (inhab_baut_bool_from_bool t Z z) _.

  Definition path_baut_bool_inhab (Z : BAut Bool) (z : Z)
  : (point (BAut Bool)) = Z.
  Proof.
    apply path_baut.
    exact (equiv_inhab_baut_bool_bool true Z z). (** [true] is a choice! *)
  Defined. (* data: a path of [BAut Bool], a 1-type *)

  (** In fact, the map sending [z:Z] to this equivalence [Bool <~> Z] is
      also an equivalence.  To assist with computing the result when [Z] is
      [Bool], we prove it with an extra parameter first. *)
  Definition isequiv_equiv_inhab_baut_bool_bool_lemma
             (t : Bool) (Z : BAut Bool) (m : merely (pt = Z))
  : IsEquiv (equiv_inhab_baut_bool_bool t Z).
  Proof.
    strip_truncations. destruct m.
    refine (isequiv_adjointify _ (fun (e : Bool <~> Bool) => e t) _ _).
    + intros e.
      apply path_equiv.
      refine (ap10 (inhab_baut_bool_from_bool_bool t) (e t) @ _).
      apply path_arrow; intros []; destruct t.
      * reflexivity.
      * exact (abelian_aut_bool equiv_negb e false).
      * exact (abelian_aut_bool equiv_negb e true).
      * reflexivity.
    + intros z.
      refine (ap10 (ap10 (inhab_baut_bool_from_bool_bool t) z) t @ _).
      destruct t; reflexivity.
  Defined. (* data: the inverse *)

  #[export] Instance isequiv_equiv_inhab_baut_bool_bool
         (t : Bool) (Z : BAut Bool)
  : IsEquiv (equiv_inhab_baut_bool_bool t Z).
  Proof.
    exact (isequiv_equiv_inhab_baut_bool_bool_lemma t Z
            (merely_path_component _ _)).
  Defined. (* data: the inverse *)

  (** The names are getting pretty ridiculous; below we suggest a better
      name for this. *)
  Definition equiv_equiv_inhab_baut_bool_bool (t : Bool)
             (Z : BAut Bool)
  : Z <~> (Bool <~> Z)
    := Build_Equiv _ _ (equiv_inhab_baut_bool_bool t Z) _.

  (** We compute its inverse in the case of [Bool]. *)
  Definition equiv_equiv_inhab_baut_bool_bool_bool_inv (t : Bool)
             (e : Bool <~> Bool)
  : equiv_inverse (equiv_equiv_inhab_baut_bool_bool t pt) e = e t.
  Proof.
    pose (alt := Build_Equiv _ _ (equiv_inhab_baut_bool_bool t pt)
                   (isequiv_equiv_inhab_baut_bool_bool_lemma
                      t pt (tr 1))).
    assert (p : equiv_equiv_inhab_baut_bool_bool t pt = alt).
    { apply (ap (fun i => Build_Equiv _ _ _ i)).
      apply (ap (isequiv_equiv_inhab_baut_bool_bool_lemma t pt)).
      apply path_ishprop. }
    exact (ap10_equiv (ap equiv_inverse p) e).
  Qed.

  Example inhab_baut_bool_from_bool_true (Z : BAut Bool) (z : Z)
    : inhab_baut_bool_from_bool true Z z true = z
    := idpath.

  Example equiv_inhab_baut_bool_bool_false (Z : BAut Bool) (z : Z)
    : equiv_inhab_baut_bool_bool false Z z true = negb_baut_bool Z z
    := idpath.

End AssumeUnivalence.
