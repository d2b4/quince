(** Products and equivalences in the wild category of pointed types.
    [pType] has binary products, the pointed product with its
    projections ([hasbinaryproducts_ptype]), and, under function
    extensionality, indexed products ([hasallproducts_ptype]). Its
    equivalences are the pointed equivalences ([hasequivs_ptype]); under
    function extensionality pointed homotopies are paths of pointed maps
    ([hasmorext_ptype], and in the core, [hasmorext_core_ptype]), and
    under univalence pointed equivalences are paths of pointed types
    ([isunivalent_ptype]).

    Adapted from Coq-HoTT (commit fd312335), module Pointed.Core (lines
    720-768, 989-1033); the Coq-HoTT contributors. The module is in the
    closed core of Coq-HoTT and is imported (docs/standards/kernel.md),
    but its wild-category instances are named in Coq-HoTT's WildCat,
    above the kernel line, so they are re-proved here onto Quince's wild
    categories, with upstream's proofs, over the module's pointed
    products, pointed equivalences and their laws. Composition is
    diagrammatic, as in [WildCore].

    Contents:
    1. Products
    2. Equivalences and morphism extensionality

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Pointed.Core (lines 720–768, 989–1033:
    binary and indexed products, hasmorext_ptype, hasequivs_ptype,
    hasmorext_core_ptype, isunivalent_ptype); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 90 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Categories Require Import WildStrong WildEquiv WildEquivFunctor
  WildEquivCore WildProducts WildBinProducts WildPType.

Local Open Scope pointed_scope.
Local Open Scope wild_scope.

(** * 1. Products *)

Global Instance hasbinaryproducts_ptype : HasBinaryProducts pType.
Proof.
  intros X Y.
  snapply Build_BinaryProduct.
  - exact (X * Y).
  - exact pfst.
  - exact psnd.
  - exact pprod_corec.
  - exact pprod_corec_beta_fst.
  - exact pprod_corec_beta_snd.
  - intros Z f g p q.
    simpl.
    snapply Build_pHomotopy.
    { intros a.
      apply path_prod'; cbn.
      - exact (p a).
      - exact (q a). }
    simpl.
    by pelim p q f g.
Defined. (* computes: the Example below reduces through it *)

Example cat_pr1_ptype (X Y : pType) (z : X * Y)
  : cat_pr1 (A := pType) (x := X) (y := Y) z = fst z
  := idpath.

Global Instance hasallproducts_ptype `{Funext} : HasAllProducts pType.
Proof.
  intros I x.
  snapply Build_Product.
  - exact (pproduct x).
  - exact pproduct_proj.
  - exact (pproduct_corec x).
  - intros Z f i.
    snapply Build_pHomotopy.
    1: reflexivity.
    apply moveL_pV.
    apply equiv_1p_q1.
    exact (apD10_path_forall _ _ (fun a => point_eq (f a)) i)^.
  - intros Z f g p.
    snapply Build_pHomotopy.
    1: intros z; funext i; apply p.
    cbn; apply moveR_equiv_V.
    funext i.
    rhs napply ap_pp.
    lhs exact (dpoint_eq (p i)).
    cbn; f_ap.
    + apply concat_p1.
    + rhs napply (ap_V _ (dpoint_eq g)).
      apply inverse2.
      apply concat_p1.
Defined. (* data: a wild-category structure or cell *)

(** * 2. Equivalences and morphism extensionality *)

Global Instance hasequivs_ptype : HasEquivs pType.
Proof.
  srefine (Build_HasEquivs pType _ _ _ _ _ pEquiv
    (fun A B (f : A ->* B) => IsEquiv f)
    _ _ _ _ _ _ _ _);
  intros A B f; cbn; intros.
  - exact f.
  - exact _.
  - exact (Build_pEquiv f _).
  - reflexivity.
  - exact (pequiv_inverse f).
  - apply peissect.
  - exact (peisretr f).
  - rename X into r, X0 into s.
    rapply (isequiv_adjointify f g).
    + intros x; exact (r x).
    + intros x; exact (s x).
Defined. (* computes: the Example below reduces through it *)

Example cate_fun_ptype {A B : pType} (f : A <~>* B) (a : A)
  : cate_fun (A := pType) f a = f a
  := idpath.

Global Instance hasmorext_ptype `{Funext} : HasMorExt pType.
Proof.
  intros A B f g.
  refine (isequiv_homotopic (equiv_path_pforall f g)^-1%equiv _).
  intros []; reflexivity.
Defined. (* data: a wild-category structure or cell *)

Global Instance hasmorext_core_ptype `{Funext} : HasMorExt (core pType).
Proof.
  rapply hasmorext_core.
  intros A B f g.
  snapply isequiv_homotopic'.
  1: exact (equiv_path_pequiv' f g)^-1%equiv.
  by intros [].
Defined. (* data: a wild-category structure or cell *)

Global Instance isunivalent_ptype `{Univalence} : IsUnivalent1Cat pType.
Proof.
  intros A B.
  (* [cat_equiv_path] and [pequiv_path] both send [idpath A] to an
     identity equivalence; their underlying pointed maps agree
     definitionally. *)
  refine (isequiv_homotopic pequiv_path _).
  intros [].
  apply equiv_path_pequiv'.
  reflexivity.
Defined. (* data: a wild-category structure or cell *)
