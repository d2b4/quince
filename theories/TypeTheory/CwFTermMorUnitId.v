(** The interpretation of the term model preserves the base type, the
    unit type and the identity types. Over a category with families [M]
    with a unit type, extensional identity types, Π- and Σ-types and a
    closed base type [o], the strict morphism [term_cwf_mor] of
    [CwFTermMor] sends the term model's base type to [o]
    ([term_cwf_mor_base]), its unit type to [M]'s
    ([term_cwf_mor_unit]), and its identity types to [M]'s
    ([term_cwf_mor_id]), in the sense of [CwFMorUnitId]: each is the
    value of the partial interpretation at a member of the type former's
    class, which [CwFInterp] builds from the values of its parts.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43): the morphism out of the term
    model preserves the structures on the nose.

    Contents:
    1. The base type
    2. The unit type
    3. Identity types

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFCalculus, CwFTelescope, CwFInterp, CwFMorphism, CwFMorUnitId,
    CwFTermCategory, CwFTermTypes, CwFTermTerms, CwFTermUnitId,
    CwFTermModel, CwFTermInterp, CwFTermInterpSub, CwFTermMor;
    Categories Category, Functor, Elements; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFMorphism CwFMorUnitId CwFTermCategory CwFTermTypes CwFTermTerms
  CwFTermUnitId CwFTermModel CwFTermInterp CwFTermInterpSub CwFTermMor.

Section TermMorUnitId.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation int_tty := (int_tty M N1 I P S ob).
  Local Notation pdef_int_tty := (pdef_int_tty M N1 I P S ob).
  Local Notation int_ttm := (int_ttm M N1 I P S ob).
  Local Notation pdef_int_ttm := (pdef_int_ttm M N1 I P S ob).
  Local Notation F := (term_cwf_mor M N1 I P S ob).

  (** * 1. The base type *)

  Lemma term_cwf_mor_base : PreservesBase F term_cwf_base ob.
  Proof.
    unfold PreservesBase. cbn.
    refine ((transport_compose (fun Γ : C => Ty Γ) sobj (int_tctx_one M N1 I P S ob) _)^ @ _).
    exact (int_tty_base M N1 I P S ob).
  Qed.

  (** * 2. The unit type *)

  Definition term_cwf_mor_unit : PreservesUnit F term_unit_str N1 := int_tty_unit M N1 I P S ob.

  (** Then the class of [tt] goes to [tt]. *)
  Example term_cwf_mor_tt (X : TCtx)
    : transport (fun B : Ty (cm_fun F X) => cwf_tm M (cm_fun F X; B)) (term_cwf_mor_unit X)
        (cm_tm F (unit_tt term_unit_str X))
      = unit_tt N1 (cm_fun F X)
    := preserves_unit_tt F term_cwf_mor_unit X.

  (** * 3. Identity types *)

  (** The class of [Id_A(a, a')] goes to [Id], by the value of [rt_eq]. *)
  Lemma term_cwf_mor_id : PreservesId F term_id_str I.
  Proof.
    intros X A t t'. cbn.
    pose proof (ttm_rep t) as w. pose proof (ttm_rep t') as w'. strip_truncations.
    destruct w as [Γ [B [a [[[m mA] mt] _]]]], w' as [Γ' [B' [a' [[[_ _] mt'] _]]]].
    refine (pdef_unique (pdef_int_tty m (pin_teq mA mt mt')) _).
    refine (pdef_pbind (pdef_int_tty m mA) (pdef_pbind (pdef_int_ttm m mA mt) _)).
    refine (pdef_pbind (pdef_pcheck M _ _) (pdef_pbind (pdef_int_ttm m mA mt') _)).
    exact (pdef_pbind (pdef_pcheck M _ _) (pdef_pret (id_ty I (int_tty A) (int_ttm t) (int_ttm t')))).
  Qed.

End TermMorUnitId.
