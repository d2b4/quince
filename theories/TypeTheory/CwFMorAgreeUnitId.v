(** Agreement of two strict morphisms of categories with families, in
    the sense of [CwFMorAgree], closed under the unit and identity
    types. When [G1] and [G2] both preserve the unit type, [N₁] and
    [tt] agree in every context; when both preserve the identity types,
    [I(A, a, a')] agrees when [a] and [a'] do, with their type, and so
    does [r(a)]. The terms [tt] and [r(a)] need nothing more, the terms
    of [N₁] and of an identity type forming propositions
    ([agree_tot_prop]).

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), as
    [CwFMorAgree].

    Contents:
    1. Along paths of contexts
    2. Two morphisms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken, CwFUnit, CwFIdentity,
    CwFMorphism, CwFMorUnitId, CwFMorSigma, CwFMorAgree; Categories
    Category, Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFUnit CwFIdentity
  CwFMorphism CwFMorUnitId CwFMorSigma CwFMorAgree.

(** * 1. Along paths of contexts *)

Section Transport.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation TT := (total_tm_ob M).

  (** A term moves to any term of the moved type, when that type's
      terms form a proposition. *)
  Lemma transport_tot_prop {Z Z' : C} (e : Z = Z') (z : TT Z) (z' : TT Z')
    (r : transport (fun W => Ty W) e z.1 = z'.1) `{IsHProp (cwf_tm M (Z'; z'.1))}
    : transport (fun W => TT W) e z = z'.
  Proof.
    destruct e. destruct z as [B b], z' as [B' b']. cbn in *. destruct r.
    apply ap. apply path_ishprop.
  Qed.

  Lemma transport_unit_ty (U : UnitStr M) {Z Z' : C} (e : Z = Z')
    : transport (fun W => Ty W) e (unit_ty U Z) = unit_ty U Z'.
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_id_ty (J : IdStr M) {Z Z' : C} (e : Z = Z') {A : Ty Z} {a a' : cwf_tm M (Z; A)}
    {A2 : Ty Z'} {b b' : cwf_tm M (Z'; A2)}
    (ha : transport (fun W => TT W) e (A; a) = (A2; b))
    (ha' : transport (fun W => TT W) e (A; a') = (A2; b'))
    : transport (fun W => Ty W) e (id_ty J A a a') = id_ty J A2 b b'.
  Proof.
    destruct e. cbn in ha, ha'.
    pose proof (total_path_transport M ha..1 a b ha) as p.
    pose proof (total_path_transport M ha..1 a' b' ha') as p'.
    set (r := ha..1) in p, p'. clearbody r. clear ha ha'.
    destruct p, p'. change (A = A2) in r. destruct r. reflexivity.
  Qed.

End Transport.

(** * 2. Two morphisms *)

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M).

  Local Notation F2 := (cm_fun G2).
  Local Notation AgreeTy := (AgreeTy G1 G2).
  Local Notation AgreeTot := (AgreeTot G1 G2).

  (** A term agrees when its type does and the terms of [G2]'s image
      of the type form a proposition. *)
  Lemma agree_tot_prop {X : C0} {z : total_tm_ob M0 X} (hz : AgreeTy z.1)
    `{IsHProp (cwf_tm M (F2 X; cm_ty G2 z.1))} : AgreeTot z.
  Proof. exact (fun e => transport_tot_prop M e (cm_total G1 z) (cm_total G2 z) (hz e)). Qed.

  Section Unit.

    Context {U0 : UnitStr M0} {U : UnitStr M} (hu1 : PreservesUnit G1 U0 U)
      (hu2 : PreservesUnit G2 U0 U).

    Lemma agree_unit_ty (X : C0) : AgreeTy (unit_ty U0 X).
    Proof. intro e. exact (ap _ (hu1 X) @ transport_unit_ty M U e @ (hu2 X)^). Qed.

    Lemma agree_tt (X : C0) : AgreeTot ((unit_ty U0 X; unit_tt U0 X) : total_tm_ob M0 X).
    Proof.
      exact (@agree_tot_prop _ (unit_ty U0 X; unit_tt U0 X) (agree_unit_ty X)
               (transport (fun B => IsHProp (cwf_tm M (F2 X; B))) (hu2 X)^
                  (@istrunc_succ _ _ (unit_tm_contr U (F2 X))))).
    Qed.

  End Unit.

  Section Identity.

    Context {J0 : IdStr M0} {J : IdStr M} (hi1 : PreservesId G1 J0 J) (hi2 : PreservesId G2 J0 J).

    Lemma agree_id_ty {X : C0} {A : cwf_ty M0 X} {a a' : cwf_tm M0 (X; A)}
      (ha : AgreeTot ((A; a) : total_tm_ob M0 X)) (ha' : AgreeTot ((A; a') : total_tm_ob M0 X))
      : AgreeTy (id_ty J0 A a a').
    Proof.
      intro e. refine (ap _ (hi1 X A a a') @ _ @ (hi2 X A a a')^).
      exact (transport_id_ty M J e (ha e) (ha' e)).
    Qed.

    Lemma agree_refl {X : C0} {A : cwf_ty M0 X} {a : cwf_tm M0 (X; A)}
      (ha : AgreeTot ((A; a) : total_tm_ob M0 X))
      : AgreeTot ((id_ty J0 A a a; id_refl J0 a) : total_tm_ob M0 X).
    Proof.
      exact (@agree_tot_prop _ (id_ty J0 A a a; id_refl J0 a) (agree_id_ty ha ha)
               (transport (fun B => IsHProp (cwf_tm M (F2 X; B))) (hi2 X A a a)^
                  (ishprop_id_tm M J (cm_tm G2 a) (cm_tm G2 a)))).
    Qed.

  End Identity.

End Agree.
