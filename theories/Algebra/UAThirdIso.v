(** The third isomorphism theorem of universal algebra. Let [Ψ] and [Φ]
    be congruences of [A] with [Ψ] finer than [Φ]: elements related by
    [Ψ] are related by [Φ]. Sending the class of [x] under [Ψ] to its
    class under [Φ] is well defined, a homomorphism and surjective. Its
    kernel relates two classes under [Ψ] exactly when their
    representatives are related by [Φ] (one direction needs the
    effectiveness of set quotients, so Univalence): it is the
    congruence [Φ / Ψ] on [A / Ψ]. By the first isomorphism theorem for
    a surjective homomorphism, the quotient of [A / Ψ] by [Φ / Ψ] is
    isomorphic to [A / Φ].

    Re-proved from Coq-HoTT Classes.theory.ua_third_isomorphism
    ([cong_quotient], [is_congruence_quotient], [def_third_surjection],
    [is_homomorphism_third_surjection], [surjection_third_surjection],
    [path_quotient_algebras_third_surjection], [hom_third_isomorphism],
    [is_isomorphism_third_isomorphism]; the module names no author),
    for the uncurried finite arities of [UAlgebra]. The congruence on
    [A / Ψ] is defined as the kernel of the surjection, rather than
    through [in_class], and shown to relate classes of [Φ]-related
    elements; so the theorem is the first isomorphism theorem itself,
    with no transport along a path of quotient algebras, and is stated
    as [IsUAIso].

    Contents:
    1. The surjection from the finer quotient
    2. The congruence on the finer quotient
    3. The third isomorphism theorem

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.ua_third_isomorphism;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 195 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Truncations.Connectedness Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Orders FinQuotient.
From Quince.Algebra Require Import UAlgebra UAHom UACongruence UAQuotient
  UASubalgebra UAFirstIso.

Section ThirdIsomorphism.

  Context {σ : Signature} (A : UAlgebra σ) (Φ Ψ : forall s, Relation (A s))
    `{!IsCongruence A Φ} `{!IsCongruence A Ψ} (subrel : forall s x y, Ψ s x y -> Φ s x y).

  (** * 1. The surjection from the finer quotient *)

  Definition third_map `{Funext} (s : ua_sort σ) : quotient_algebra A Ψ s -> quotient_algebra A Φ s
    := Quotient_rec (Ψ s) _ (qa_class Φ s) (fun x y r => qglue (subrel s x y r)).

  Example third_map_class `{Funext} (s : ua_sort σ) (x : A s)
    : third_map s (qa_class Ψ s x) = qa_class Φ s x := idpath.

  Global Instance isuahom_third_map `{Funext} : IsUAHom third_map.
  Proof.
    intro u. refine (fin_quotient_ind_hprop _ (fun i => Ψ (ua_dom u i)) _ _). intro a.
    refine (ap (third_map _) (qa_op_beta A Ψ u a) @ _).
    exact (qa_op_beta A Φ u a)^.
  Qed.

  Global Instance issurj_third_map `{Funext} (s : ua_sort σ) : IsSurjection (third_map s).
  Proof.
    apply BuildIsSurjection. refine (Quotient_ind_hprop (Φ s) _ _). intro x.
    exact (tr (qa_class Ψ s x; idpath)).
  Qed.

  (** * 2. The congruence on the finer quotient *)

  Definition cong_quotient `{Funext} (s : ua_sort σ) : Relation (quotient_algebra A Ψ s)
    := cong_ker third_map s.

  Global Instance iscongruence_cong_quotient `{Funext}
    : IsCongruence (quotient_algebra A Ψ) cong_quotient
    := iscongruence_cong_ker third_map.

  Lemma cong_quotient_class `{Univalence} (s : ua_sort σ) (x y : A s)
    : cong_quotient s (qa_class Ψ s x) (qa_class Ψ s y) <-> Φ s x y.
  Proof.
    split.
    - exact (related_quotient_paths (Φ s) x y).
    - exact qglue.
  Qed.

  (** * 3. The third isomorphism theorem *)

  Definition third_iso_map `{Funext} (s : ua_sort σ)
    : quotient_algebra (quotient_algebra A Ψ) cong_quotient s -> quotient_algebra A Φ s
    := first_iso_surj_map third_map s.

  Example third_iso_map_class `{Funext} (s : ua_sort σ) (x : A s)
    : third_iso_map s (qa_class cong_quotient s (qa_class Ψ s x)) = qa_class Φ s x := idpath.

  Theorem third_isomorphism `{Funext} : IsUAIso third_iso_map.
  Proof. exact (first_isomorphism_surj third_map _). Qed.

End ThirdIsomorphism.
