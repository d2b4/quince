(** Surjections, injections and functoriality of pushouts of abelian
    groups. The pushout of a surjection is a surjection, and under
    Univalence the pushout of an injection is an injection. A map of
    spans induces a homomorphism of AbPushout's pushouts, commuting with
    the first inclusions.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbPushout
    ([ab_pushout_embedding_inl], [functor_ab_pushout],
    [ab_pushout_surjection_inr]) onto the Quince tower. Differences:
    embeddings of sets are injective maps.

    Contents:
    1. Surjections and injections
    2. Functoriality

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.AbPushout
    (`ab_pushout_embedding_inl`, `ab_pushout_surjection_inr`,
    `functor_ab_pushout`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    193 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom NormalSubgroup QuotientGroup Biproduct AbPushout.

(** * 1. Surjections and injections *)

Section Properties.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsAbGroup opA eA invA} `{!IsAbGroup opB eB invB} `{!IsAbGroup opC eC invC}
    (f : A -> B) (g : A -> C) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opC g}.

  (** The pushout of a surjection is a surjection. *)
  Global Instance issurj_ab_pushout_inr `{!IsSurjection f}
    : IsSurjection (ab_pushout_inr (opB := opB) (opC := opC) (eB := eB) (invB := invB) (invC := invC) f g).
  Proof.
    apply BuildIsSurjection.
    srapply Quotient_ind_hprop. intros [x y].
    refine (Trunc_functor (-1) _ (@center _ (IsSurjection0 x))). intros [a q].
    exists (opC (g a) y).
    refine (grouphom_op _ _ _ @ _ @ (ab_pushout_split f g (x, y))^).
    exact (ap (fun w => ab_pushout_mul f g w _) ((ab_pushout_commsq f g a)^ @ ap _ q)).
  Qed.

  (** Under Univalence, the pushout of an injection is an injection. *)
  Theorem isinj_ab_pushout_inl `{Univalence} (inj : forall a a', g a = g a' -> a = a')
    (x x' : B) : ab_pushout_inl (opB := opB) (opC := opC) (eC := eC) (invB := invB) (invC := invC) f g x
                 = ab_pushout_inl (opB := opB) (opC := opC) (eC := eC) (invB := invB) (invC := invC) f g x'
      -> x = x'.
  Proof.
    intro q. pose proof (qclass_path_coset _ _ _ q) as m. unfold coset in m.
    refine (Trunc_rec _ m). intros [a r].
    assert (za : a = eA).
    { apply inj. refine (ap snd r @ _ @ (grouphom_unit g)^). cbn.
      exact (ap (fun w => opC w eC) group_inv_unit @ monoid_unit_l eC). }
    refine ((group_inv_inv x)^ @ (group_inv_unique (invB x) x' _)^).
    exact ((ap fst r)^ @ ap invB (ap f za @ grouphom_unit f) @ group_inv_unit).
  Qed.

End Properties.

(** * 2. Functoriality *)

Section Functor.

  Context {A B C A' B' C' : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    {opA' : A' -> A' -> A'} {eA' : A'} {invA' : A' -> A'}
    {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    {opC' : C' -> C' -> C'} {eC' : C'} {invC' : C' -> C'}
    `{!IsAbGroup opA eA invA} `{!IsAbGroup opB eB invB} `{!IsAbGroup opC eC invC}
    `{!IsAbGroup opA' eA' invA'} `{!IsAbGroup opB' eB' invB'} `{!IsAbGroup opC' eC' invC'}
    (f : A -> B) (g : A -> C) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opC g}
    (f' : A' -> B') (g' : A' -> C') `{!IsGroupHom opA' opB' f'} `{!IsGroupHom opA' opC' g'}
    (alpha : A -> A') (beta : B -> B') (gamma : C -> C')
    `{!IsGroupHom opB opB' beta} `{!IsGroupHom opC opC' gamma}
    (h : forall a, beta (f a) = f' (alpha a)) (k : forall a, g' (alpha a) = gamma (g a)).

  Definition functor_ab_pushout : ab_pushout_carrier f g -> ab_pushout_carrier f' g'
    := ab_pushout_rec f g (ab_pushout_inl f' g' o beta) (ab_pushout_inr f' g' o gamma)
         (fun a => ap (ab_pushout_inl f' g') (h a) @ ab_pushout_commsq f' g' (alpha a)
                   @ ap (ab_pushout_inr f' g') (k a)).

  Global Instance isgrouphom_functor_ab_pushout
    : IsGroupHom (ab_pushout_mul f g) (ab_pushout_mul f' g') functor_ab_pushout
    := isgrouphom_ab_pushout_rec f g _ _ _.

  Lemma functor_ab_pushout_inl (x : B)
    : functor_ab_pushout (ab_pushout_inl (eC := eC) f g x)
      = ab_pushout_inl (eC := eC') f' g' (beta x).
  Proof. exact (ab_pushout_rec_beta_inl f g _ _ _ x). Qed.

End Functor.
