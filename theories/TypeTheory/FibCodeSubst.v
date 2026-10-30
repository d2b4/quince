(** Codes along a substitution. For a small type [A] over [Γ] with a
    Kan structure [K] and a map [σ : Δ → Γ], the code of [A[σ]] with
    [K] substituted is the code of [A] composed with [σ]: [⌜A[σ]⌝ =
    ⌜A⌝ ∘ σ]. Decoding is injective, since [⌜El T⌝ = T]
    ([FibCodeDecode.fib_code_decode]), so it is enough that both sides
    decode to the same fibrant type: decoding [⌜A⌝ ∘ σ] is decoding
    [⌜A⌝], which is [(A, K)] ([FibCode.fib_el_code]), substituted along
    [σ], by the substitution law of the cwf of fibrant types
    ([KanCwF.fib_cwf], [CwF.ty_subst_comp]).

    Original over FibCodeDecode, FibCode and KanCwF, following Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory", TYPES 2015
    (LIPIcs 69, 2018), arXiv 1611.02108v1, section 8.2, page 21: the
    code is given by "likewise for restrictions", which here is this
    lemma.

    Contents:
    1. Decoding a composite
    2. Codes along a substitution

    Layer: TypeTheory.
    Dependencies: FibCodeDecode, FibCode, FibDecode, FibUniverse,
    KanCwF, KanSubst, KanStructure, PresheafCwF, PresheafTypes, CwF,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF CartesianCube PresheafTypes PresheafCwF KanStructure
  KanSubst KanCwF FibUniverse FibDecode FibCode FibCodeDecode.

Section FibCodeSubst.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation E := (fib_el U0 El0).
  Local Notation FTy := (cwf_ty (fib_cwf U0 El0)).

  (** The fibrant type a map into the universe decodes to. *)
  Definition fib_decode {Γ : Psh} (T : NatTrans Γ F) : FTy Γ
    := (psh_ty_mor U0 El0 cart_cube T E; fib_decode_kan U0 El0 T).

  Example fib_decode_kan_def {Γ : Psh} (T : NatTrans Γ F)
    : (fib_decode T).2 = kan_subst T E (fib_el_kan U0 El0) := idpath.

  (** * 1. Decoding a composite *)

  (** Decoding [T ∘ σ] is decoding [T], substituted along [σ]. *)
  Lemma fib_decode_comp {Γ Δ : Psh} (σ : NatTrans Δ Γ) (T : NatTrans Γ F)
    : fib_decode (nattrans_comp σ T) = ty_subst FTy σ (fib_decode T).
  Proof. exact (ty_subst_comp FTy σ T (E; fib_el_kan U0 El0)). Qed.

  (** * 2. Codes along a substitution *)

  (** [⌜A[σ]⌝ = ⌜A⌝ ∘ σ]. *)
  Theorem fib_code_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A : CodePsh U0 El0 (elements Γ))
    (K : KanStr A)
    : fib_code U0 El0 (psh_ty_mor U0 El0 cart_cube σ A) (kan_subst σ A K)
      = nattrans_comp σ (fib_code U0 El0 A K).
  Proof.
    refine (_ @ fib_code_decode U0 El0 (nattrans_comp σ (fib_code U0 El0 A K))).
    refine (ap (fun B : FTy Δ => fib_code U0 El0 B.1 B.2)
              (x := (psh_ty_mor U0 El0 cart_cube σ A; kan_subst σ A K))
              (y := fib_decode (nattrans_comp σ (fib_code U0 El0 A K))) _).
    refine (_ @ (fib_decode_comp σ (fib_code U0 El0 A K))^).
    exact (ap (ty_subst FTy σ) (fib_el_code U0 El0 A K)^).
  Qed.

End FibCodeSubst.

Arguments fib_decode {_ U0 El0 Γ} T.
Arguments fib_decode_comp {_ U0 El0 Γ Δ} σ T.
Arguments fib_code_subst {_ U0 El0 Γ Δ} σ A K.
