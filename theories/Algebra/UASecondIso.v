(** The second isomorphism theorem of universal algebra. Let [P] pick
    out a subalgebra of [A] and let [Φ] be a congruence of [A]. The
    trace of [Φ] on the subalgebra, relating elements related in [A],
    is a congruence of the subalgebra. The classes of [Φ] that meet
    the subalgebra are the image of the homomorphism from the
    subalgebra to the quotient of [A], so they form a subalgebra of the
    quotient. The class under the trace of an element of the
    subalgebra goes to its class under [Φ]; this map is a homomorphism,
    surjective onto the classes meeting the subalgebra, and injective
    because equal classes have related representatives, which needs
    the effectiveness of set quotients and so Univalence. So the
    subalgebra modulo the trace is isomorphic to the classes of [Φ]
    meeting it.

    Re-proved from Coq-HoTT Classes.theory.ua_second_isomorphism
    ([cong_trace], [is_congruence_trace], [is_subalgebra_class],
    [def_second_isomorphism], [is_homomorphism_second_isomorphism],
    [embedding_second_isomorphism], [surjection_second_isomorphism],
    [is_isomorphism_second_isomorphism]; the module names no author),
    for the uncurried finite arities of [UAlgebra]. The classes meeting
    the subalgebra are restated as the image of the homomorphism from
    the subalgebra to the quotient, rather than through [in_class], so
    that only injectivity uses Univalence; the isomorphism is stated as
    [IsUAIso], the path of algebras left out.

    Contents:
    1. The trace of a congruence on a subalgebra
    2. The classes meeting the subalgebra
    3. The second isomorphism theorem

    Layer: Algebra.
    Dependencies: FinQuotient, UAlgebra, UAHom, UACongruence,
    UAQuotient, UASubalgebra; Hierarchy Orders; HoTT Basics, Types,
    Truncations, Universes.HSet, Spaces.Finite.Fin, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness Universes.HSet
  Spaces.Finite.Fin Colimits.Quotient.
From Quince.Hierarchy Require Import Orders.
From Quince.Algebra Require Import FinQuotient UAlgebra UAHom UACongruence UAQuotient
  UASubalgebra.

(** * 1. The trace of a congruence on a subalgebra *)

Section Trace.

  Context {σ : Signature} (A : UAlgebra σ) (P : forall s, A s -> Type)
    `{!IsSubalgebraPredicate A P} (Φ : forall s, Relation (A s)) `{!IsCongruence A Φ}.

  Definition cong_trace (s : ua_sort σ) : Relation (subalgebra A P s)
    := fun x y => Φ s x.1 y.1.

  Global Instance isequivrel_cong_trace (s : ua_sort σ) : IsEquivRel (cong_trace s).
  Proof.
    constructor; unfold cong_trace.
    - exact _.
    - intro x. reflexivity.
    - intros x y r. by symmetry.
    - intros x y z r t. by transitivity y.1.
  Defined.

  Global Instance iscongruence_cong_trace : IsCongruence (subalgebra A P) cong_trace.
  Proof.
    constructor; [exact _ |]. intros u a b r. exact (@ops_compatible σ A Φ _ u _ _ r).
  Defined.

End Trace.

Example cong_trace_paths `{Funext} {σ : Signature} (A : UAlgebra σ) (P : forall s, A s -> Type)
  `{!IsSubalgebraPredicate A P} (s : ua_sort σ) (x y : subalgebra A P s) (p : x.1 = y.1)
  : cong_trace A P (fun s => paths) s x y := p.

Section SecondIsomorphism.

  Context `{Univalence} {σ : Signature} (A : UAlgebra σ) (P : forall s, A s -> Type)
    `{!IsSubalgebraPredicate A P} (Φ : forall s, Relation (A s)) `{!IsCongruence A Φ}.

  Local Notation Ψ := (cong_trace A P Φ).

  (** * 2. The classes meeting the subalgebra *)

  Definition sub_to_quotient (s : ua_sort σ) : subalgebra A P s -> quotient_algebra A Φ s
    := qa_class Φ s o sub_inc P s.

  Global Instance isuahom_sub_to_quotient : IsUAHom sub_to_quotient.
  Proof. exact (isuahom_compose (qa_class Φ) (sub_inc P)). Defined.

  Definition meets_sub (s : ua_sort σ) : quotient_algebra A Φ s -> Type
    := in_image sub_to_quotient s.

  Example meets_sub_class (s : ua_sort σ) (x : subalgebra A P s)
    : meets_sub s (qa_class Φ s x.1) := tr (x; idpath).

  (** * 3. The second isomorphism theorem *)

  Local Notation S := (subalgebra (quotient_algebra A Φ) meets_sub).

  Definition second_iso_map (s : ua_sort σ) : quotient_algebra (subalgebra A P) Ψ s -> S s
    := Quotient_rec (Ψ s) (S s) (fun x => (qa_class Φ s x.1; tr (x; idpath)))
         (fun x y r => path_sigma_hprop (qa_class Φ s x.1; _) (qa_class Φ s y.1; _)
                            (qglue (R := Φ s) r)).

  Global Instance isuahom_second_iso_map : IsUAHom second_iso_map.
  Proof.
    intro u. refine (fin_quotient_ind_hprop _ (fun i => Ψ (ua_dom u i)) _ _). intro a.
    refine (ap (second_iso_map _) (qa_op_beta (subalgebra A P) Ψ u a) @ _).
    apply path_sigma_hprop. exact (qa_op_beta A Φ u (fun i => (a i).1))^.
  Defined.

  Lemma isinj_second_iso_map (s : ua_sort σ) (x y : quotient_algebra (subalgebra A P) Ψ s)
    : second_iso_map s x = second_iso_map s y -> x = y.
  Proof.
    revert x. refine (Quotient_ind_hprop _ _ _). intro x.
    revert y. refine (Quotient_ind_hprop _ _ _). intros y p.
    apply qglue. exact (related_quotient_paths (Φ s) _ _ (ap pr1 p)).
  Defined.

  Global Instance issurj_second_iso_map (s : ua_sort σ) : IsSurjection (second_iso_map s).
  Proof.
    apply BuildIsSurjection. intros [q m]. refine (Trunc_rec _ m). intros [x p].
    apply tr. exists (qa_class Ψ s x). by apply path_sigma_hprop.
  Defined.

  Theorem second_isomorphism : IsUAIso second_iso_map.
  Proof.
    constructor; [exact _ |]. intro s. apply isequiv_surj_emb; [exact _ |].
    apply isembedding_isinj_hset. intros x y. exact (isinj_second_iso_map s x y).
  Defined.

End SecondIsomorphism.
