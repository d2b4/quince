(** The fundamental pregroupoid of a type and the homotopy precategory
    of types. For any type [X], the set-truncated paths [∥a = b∥₀] are
    the morphisms of a precategory on [X], composed by concatenation
    under the truncation (the HoTT Book's example 9.1.17); every
    morphism is an isomorphism, inverted by inverting paths, and for a
    1-type it is isomorphic to the groupoid precategory. The types of a
    universe, with the set-truncated maps [∥X → Y∥₀] as morphisms, form
    the homotopy precategory (example 9.1.18).

    Re-proved from Coq-HoTT Categories.FundamentalPreGroupoidCategory
    ([fundamental_pregroupoid_category]) and
    Categories.HomotopyPreCategory ([homotopy_precategory]); Jason
    Gross. Composition is diagrammatic. That the fundamental
    pregroupoid is a groupoid, and isomorphic to the groupoid
    precategory of a 1-type, is added.

    The HoTT Book: The Univalent Foundations Program, Homotopy Type
    Theory, first edition, online build, examples 9.1.17 and 9.1.18,
    pp. 312-313.

    Contents:
    1. The fundamental pregroupoid
    2. Its comparison with the groupoid precategory
    3. The homotopy precategory

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.FundamentalPreGroupoidCategory, HomotopyPreCategory;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 152 upstream lines;
    reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Categories Require Import Category Functor Iso CategoryIso
  GroupoidCategory.

(** * 1. The fundamental pregroupoid *)

Section Fundamental.

  Context (X : Type).

  Local Definition FundOb : Type := X.

  #[local] Instance hom_fund : Hom FundOb := fun a b => Trunc 0 (a = b).
  #[local] Instance catid_fund : CatId FundOb := fun a => tr (idpath a).
  #[local] Instance catcomp_fund : CatComp FundOb
    := fun a b c m n => Trunc_rec (fun p : a = b => Trunc_rec (fun q : b = c => tr (p @ q)) n) m.

  #[local] Instance isprecategory_fund : IsPreCategory FundOb.
  Proof.
    snapply Build_IsPreCategory; cbn.
    - intros a b. exact _.
    - intros a b m. strip_truncations. exact (ap tr (concat_1p m)).
    - intros a b m. strip_truncations. exact (ap tr (concat_p1 m)).
    - intros a b c d m n k. strip_truncations. exact (ap tr (concat_p_pp m n k)).
  Qed.

  Definition fundamental_pregroupoid : PreCategory := Build_PreCategory FundOb _ _ _ _.

  Example fundamental_pregroupoid_comp (a b c : X) (p : a = b) (q : b = c)
    : @cat_comp fundamental_pregroupoid _ _ a b c (tr p) (tr q) = tr (p @ q) := idpath.

  (** Every morphism is invertible. *)
  Global Instance isgroupoid_fundamental_pregroupoid : IsGroupoid fundamental_pregroupoid.
  Proof.
    intros a b m.
    snapply (Build_IsIso fundamental_pregroupoid a b m
               (Trunc_functor 0 inverse m : @hom fundamental_pregroupoid _ b a)).
    - strip_truncations. exact (ap tr (concat_pV m)).
    - strip_truncations. exact (ap tr (concat_Vp m)).
  Defined. (* data: its inverse is computed with *)

End Fundamental.

(** * 2. Its comparison with the groupoid precategory *)

Section Comparison.

  Context (X : Type) `{IsTrunc 1 X}.

  (** For a 1-type, truncating paths is the identity on objects and
      fully faithful. *)
  Definition groupoid_to_fundamental
    : Functor (groupoid_precategory X) (fundamental_pregroupoid X).
  Proof.
    snapply (Build_Functor (groupoid_precategory X) (fundamental_pregroupoid X) idmap
               (fun a b (p : a = b) => (tr p : @hom (fundamental_pregroupoid X) _ a b))).
    - intro a. reflexivity.
    - intros a b c p q. reflexivity.
  Defined. (* data: its value is computed with *)

  Example groupoid_to_fundamental_fmor (a b : X) (p : a = b)
    : @fmor _ _ groupoid_to_fundamental a b p = tr p := idpath.

  Definition catiso_groupoid_fundamental
    : Catiso (groupoid_precategory X) (fundamental_pregroupoid X).
  Proof.
    snapply (Build_Catiso _ _ groupoid_to_fundamental).
    - intros a b. exact (isequiv_tr 0 (a = b)).
    - exact (isequiv_idmap X).
  Defined. (* data: its value is computed with *)

End Comparison.

(** * 3. The homotopy precategory *)

Section Homotopy.

  Local Definition HomotopyOb : Type := Type.

  #[local] Instance hom_homotopy : Hom HomotopyOb := fun A B => Trunc 0 (A -> B).
  #[local] Instance catid_homotopy : CatId HomotopyOb := fun A => tr idmap.
  #[local] Instance catcomp_homotopy : CatComp HomotopyOb
    := fun A B C m n => Trunc_rec (fun f : A -> B => Trunc_rec (fun g : B -> C => tr (g o f)) n) m.

  #[local] Instance isprecategory_homotopy : IsPreCategory HomotopyOb.
  Proof.
    snapply Build_IsPreCategory; cbn.
    - intros A B. exact _.
    - intros A B m. strip_truncations. reflexivity.
    - intros A B m. strip_truncations. reflexivity.
    - intros A B C D m n k. strip_truncations. reflexivity.
  Qed.

  Definition homotopy_precategory : PreCategory := Build_PreCategory HomotopyOb _ _ _ _.

  Example homotopy_precategory_comp (A B C : Type) (f : A -> B) (g : B -> C)
    : @cat_comp homotopy_precategory _ _ A B C (tr f) (tr g) = tr (g o f) := idpath.

End Homotopy.
