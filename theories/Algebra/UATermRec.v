(** The universal property of the term algebra. A family of maps from
    the variables to an algebra extends to terms by recursion: a
    variable goes to its value and an application of a symbol to the
    operation of the algebra on the values of the arguments. The
    extension is a homomorphism out of the term algebra, and it is the
    only one agreeing with the family on variables, since two
    homomorphisms agreeing on variables agree on every term by
    induction. So restricting to variables is an equivalence between
    homomorphisms out of the term algebra and families of maps on the
    variables: the term algebra is the absolutely free algebra on the
    variables.

    Re-proved from Coq-HoTT Algebra.Universal.TermAlgebra
    ([map_term_algebra], [is_homomorphism_map_term_algebra],
    [hom_term_algebra], [precomp_var_term_algebra],
    [path_precomp_var_term_algebra_to_hom_term_algebra],
    [path_hom_term_algebra_to_precomp_var_term_algebra],
    [isequiv_precomp_var_term_algebra], [ump_term_algebra]; the module
    names no author), for the finite arities of [UAlgebra]. The
    agreement of two homomorphisms on variables as a separate lemma,
    and uniqueness as a corollary, are added.

    Contents:
    1. The homomorphism determined by values on variables
    2. The universal property

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.TermAlgebra; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 392 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import UAlgebra UAHom UATerm UATermSet.

(** * 1. The homomorphism determined by values on variables *)

Definition term_map {σ : Signature} {C : Carriers σ} (A : UAlgebra σ) (f : forall s, C s -> A s)
  (s : ua_sort σ) (T : Term C s)
  : A s
  := Term_rec C A f (fun u _ r => ops A u r) s T.

Example term_map_var {σ : Signature} {C : Carriers σ} (A : UAlgebra σ)
  (f : forall s, C s -> A s) (s : ua_sort σ) (x : C s)
  : term_map A f s (tvar s x) = f s x := idpath.

Section TermRec.

  Context `{Funext} {σ : Signature} {C : Carriers σ} `{!forall s, IsHSet (C s)}
    (A : UAlgebra σ).

  Global Instance isuahom_term_map (f : forall s, C s -> A s)
    : @IsUAHom σ (term_algebra C) A (term_map A f).
  Proof. intros u a. reflexivity. Qed.

  Definition term_rec (f : forall s, C s -> A s) : UAHom (term_algebra C) A
    := @Build_UAHom σ (term_algebra C) A (term_map A f) _.

  Lemma uahom_term_ext (g h : UAHom (term_algebra C) A)
    (e : forall s x, g s (tvar s x) = h s (tvar s x))
    : forall s (T : Term C s), g s T = h s T.
  Proof.
    intros s T. induction T as [s x | u c IH].
    - exact (e s x).
    - refine (oppreserving_hom g u c @ _ @ (oppreserving_hom h u c)^).
      apply (ap (ops A u)). funext i. apply IH.
  Qed.

  (** * 2. The universal property *)

  Definition term_restrict (g : UAHom (term_algebra C) A) : forall s, C s -> A s
    := fun s x => g s (tvar s x).

  Lemma term_rec_restrict (g : UAHom (term_algebra C) A) : term_rec (term_restrict g) = g.
  Proof.
    apply path_uahom. funext s T.
    exact (uahom_term_ext (term_rec (term_restrict g)) g (fun _ _ => idpath) s T).
  Qed.

  Lemma term_restrict_rec (f : forall s, C s -> A s) : term_restrict (term_rec f) = f.
  Proof. by funext s x. Qed.

  Global Instance isequiv_term_restrict : IsEquiv term_restrict.
  Proof.
    srapply isequiv_adjointify.
    - exact term_rec.
    - exact term_restrict_rec.
    - exact term_rec_restrict.
  Defined. (* data: an instance whose fields are computed with *)

  Theorem term_algebra_ump : UAHom (term_algebra C) A <~> (forall s, C s -> A s).
  Proof. exact (Build_Equiv _ _ term_restrict _). Qed.

  Corollary term_rec_unique (f : forall s, C s -> A s) (g : UAHom (term_algebra C) A)
    (e : forall s x, g s (tvar s x) = f s x)
    : g = term_rec f.
  Proof.
    refine ((term_rec_restrict g)^ @ ap term_rec _). funext s x. exact (e s x).
  Qed.

End TermRec.
