(** The natural model of a universe of sets. For codes [U] with
    decoding [El], let [Ũ] be the set of pairs of a code and an element
    of its decoding. On the category of sets, the image under the
    Yoneda embedding of the first projection [Ũ -> U] is representable:
    a type in [Γ] is a map [A : Γ -> U], a term a map [Γ -> Ũ], typed by
    its first component, and the fibre of [A] is [Σ γ, El (A γ)], the
    pullback of [Ũ -> U] along [A].

    Original, following Awodey, "Natural models of homotopy type
    theory", arXiv 1406.3219v4, page 3: a map of sets [Ũ -> U] that is
    a universe in the sense of Voevodsky gives a natural model on sets
    through the Yoneda embedding. [TypeTheory/CwFFamilies] is the same
    model as a cwf, with terms dependent functions.

    Contents:
    1. Types and terms
    2. The fibres
    3. Computations

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Terminal, Yoneda; TypeTheory CwF, NaturalModel; Hierarchy Operations,
    Notations; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Terminal Yoneda.
From Quince.TypeTheory Require Import CwF NaturalModel.

Section Universe.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  (** * 1. Types and terms *)

  (** [Ũ], pairs of a code and an element of its decoding. *)
  Definition univ_total : HSet := Build_HSet {a : U & El a}.

  Definition univ_typing
    : NatTrans (yoneda_obj hset_precategory univ_total) (yoneda_obj hset_precategory U)
    := yoneda_mor hset_precategory (pr1 : univ_total -> U).

  Example univ_typing_term (Γ : HSet) (t : Γ -> univ_total) : univ_typing Γ t = pr1 o t := idpath.

  Example univ_ty_subst {Γ Δ : HSet} (s : Δ -> Γ) (A : Γ -> U)
    : ty_subst (yoneda_obj hset_precategory U) s A = A o s := idpath.

  (** * 2. The fibres *)

  Definition univ_ext (Γ : HSet) (A : Γ -> U) : HSet := Build_HSet {γ : Γ & El (A γ)}.

  Definition univ_el (Γ : HSet) (A : Γ -> U) : univ_ext Γ A -> univ_total
    := fun z => (A z.1; z.2).

  Definition univ_pair {Γ Δ : HSet} {A : Γ -> U}
    (w : repn_fiber univ_typing (A : yoneda_obj hset_precategory U Γ) Δ) : Δ -> univ_ext Γ A
    := fun δ => (w.1 δ; transport El (ap10 w.2.2 δ) (w.2.1 δ).2).

  Lemma isequiv_univ_map (Γ : HSet) (A : Γ -> U) (Δ : HSet)
    : IsEquiv (repn_map univ_typing (x := A) (pr1 : univ_ext Γ A -> Γ) (univ_el Γ A) idpath Δ).
  Proof.
    snapply (isequiv_adjointify _ univ_pair).
    - intros [s [y e]]. apply path_repn_fiber; cbn.
      + reflexivity.
      + apply path_forall. intro δ.
        exact (path_sigma' El (ap10 e δ)^ (transport_Vp El (ap10 e δ) (y δ).2)).
    - intro u. apply path_forall. intro δ.
      exact (path_sigma' (fun γ : Γ => El (A γ)) idpath
               (ap (fun h => transport El h (u δ).2) (path_ishprop _ idpath))).
  Defined. (* computes: pairing is univ_pair, and the Examples reduce through it *)

  Definition univ_representability : Representability univ_typing
    := @Build_Representability _ hset_precategory _ _ univ_typing univ_ext
         (fun Γ A => pr1) univ_el (fun Γ A => idpath) isequiv_univ_map.

  Definition univ_nm : NaturalModel hset_precategory
    := Build_NaturalModel _ hset_precategory _ _ univ_typing univ_representability.

  (** * 3. Computations *)

  Example univ_nm_ext (Γ : HSet) (A : Γ -> U) : nm_ext univ_nm Γ A = univ_ext Γ A := idpath.

  Example univ_nm_q (Γ : HSet) (A : Γ -> U) (z : univ_ext Γ A) : nm_q univ_nm Γ A z = (A z.1; z.2)
    := idpath.

  (** Pairing [σ] with a term over [A σ] by its code. *)
  Example univ_nm_pair {Γ Δ : HSet} (A : Γ -> U) (σ : Δ -> Γ) (a : Δ -> univ_total)
    (e : pr1 o a = A o σ) (δ : Δ)
    : nm_pair univ_nm σ a e δ = (σ δ; transport El (ap10 e δ) (a δ).2) := idpath.

End Universe.

(** Over the codes [Bool] for [nat] and [Unit], the term [3] of the type
    constantly [nat] in the empty context, paired with the identity. *)
Example univ_nm_pair_nat `{Funext}
  : (nm_pair (univ_nm (Build_HSet Bool) (fun b => if b then Build_HSet nat else unit_hset))
       (Γ := unit_hset) (Δ := unit_hset) (A := fun _ => true) idmap
       (fun _ => (true; 3%nat)) idpath tt).2 = 3%nat
  := idpath.
