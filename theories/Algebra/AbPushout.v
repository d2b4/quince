(** Pushouts of abelian groups. For homomorphisms [f : A -> B] and
    [g : A -> C] of abelian groups, the pushout is the quotient of the
    biproduct [B × C] by the image of [a ↦ (-f a, g a)]. The two maps
    [b ↦ [(b, 0)]] and [c ↦ [(0, c)]] are homomorphisms agreeing on [A].
    Two homomorphisms [b : B -> Y], [c : C -> Y] into an abelian group
    with [b ∘ f = c ∘ g] give [(x, y) ↦ b x + c y], which kills the
    image and so descends to the pushout, uniquely; under Funext this is
    an equivalence. The pushout of a surjection is a surjection, and
    under Univalence the pushout of an injection is an injection. Maps
    of spans induce maps of pushouts.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbPushout
    ([ab_pushout_subgroup], [ab_pushout], [ab_pushout_rec],
    [ab_pushout_rec_uncurried], [ab_pushout_inl], [ab_pushout_inr],
    [ab_pushout_commsq], [ab_pushout_rec_beta_left],
    [ab_pushout_rec_beta_right], [isequiv_ab_pushout_rec],
    [ab_pushout_embedding_inl], [functor_ab_pushout],
    [ab_pushout_surjection_inr]) onto the Quince tower. Differences:
    the uniqueness of the induced map is stated for any homomorphism
    restricting to [b] and [c], as Presentation's is, in place of
    [ab_pushout_rec_beta]; embeddings of sets are injective maps;
    [path_ab_pushout] is QuotientGroup's [qclass_path_coset].

    Contents:
    1. The pushout
    2. The universal property
    3. Surjections and injections
    4. Functoriality

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, Subgroup, KernelImage,
    NormalSubgroup, QuotientGroup, Biproduct; Hierarchy Operations,
    Notations, Monoid, Group, AlgebraStructures; HoTT Basics, Types,
    Truncations, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom Subgroup KernelImage NormalSubgroup
  QuotientGroup Biproduct.

Section AbPushout.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsAbGroup opA eA invA} `{!IsAbGroup opB eB invB} `{!IsAbGroup opC eC invC}
    (f : A -> B) (g : A -> C) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opC g}.

  Local Notation op := (biprod_op (opA := opB) (opB := opC)).
  Local Notation e := (biprod_unit (eA := eB) (eB := eC)).
  Local Notation inv := (biprod_inv (invA := invB) (invB := invC)).

  (** * 1. The pushout *)

  Definition ab_pushout_diff (a : A) : B * C := (invB (f a), g a).

  Example ab_pushout_diff_snd (a : A) : snd (ab_pushout_diff a) = g a := idpath.

  Global Instance isgrouphom_ab_pushout_diff : IsGroupHom opA op ab_pushout_diff.
  Proof.
    constructor. intros x y. apply path_prod'; cbn.
    - exact (ap invB (grouphom_op f x y) @ abgroup_inv_op _ _).
    - exact (grouphom_op g x y).
  Qed.

  Definition ab_pushout_subgroup : B * C -> Type := image ab_pushout_diff.

  Global Instance isnormal_ab_pushout_subgroup : IsNormalSubgroup op e inv ab_pushout_subgroup
    := isnormal_abelian ab_pushout_subgroup.

  Local Notation N := ab_pushout_subgroup.

  Definition ab_pushout_carrier : Type := quotient (op := op) (inv := inv) N.

  Definition ab_pushout_mul : ab_pushout_carrier -> ab_pushout_carrier -> ab_pushout_carrier
    := qmul (op := op) (e := e) (inv := inv) N.

  Definition ab_pushout : AbGroup := quotient_abgroup (op := op) (e := e) (inv := inv) N.

  Example ab_pushout_op : abgroup_op ab_pushout = ab_pushout_mul := idpath.

  Definition ab_pushout_inl (b : B) : ab_pushout_carrier := qclass N (biprod_inl (eB := eC) b).

  Definition ab_pushout_inr (c : C) : ab_pushout_carrier := qclass N (biprod_inr (eA := eB) c).

  Example ab_pushout_inl_unfold (b : B) : ab_pushout_inl b = qclass N (b, eC) := idpath.

  Global Instance isgrouphom_ab_pushout_inl : IsGroupHom opB ab_pushout_mul ab_pushout_inl
    := isgrouphom_compose (biprod_inl (eB := eC)) (qclass N).

  Global Instance isgrouphom_ab_pushout_inr : IsGroupHom opC ab_pushout_mul ab_pushout_inr
    := isgrouphom_compose (biprod_inr (eA := eB)) (qclass N).

  Lemma ab_pushout_commsq (a : A) : ab_pushout_inl (f a) = ab_pushout_inr (g a).
  Proof.
    apply qglue. apply tr. exists a. apply path_prod'; cbn.
    - exact (monoid_unit_r _)^.
    - exact (ap (fun w => opC w (g a)) group_inv_unit @ monoid_unit_l _)^.
  Qed.

  (** Every element is the sum of an element from [B] and one from
      [C]. *)
  Lemma ab_pushout_split (x : B * C)
    : qclass N x = ab_pushout_mul (ab_pushout_inl (fst x)) (ab_pushout_inr (snd x)).
  Proof. exact (ap (qclass N) (biprod_split x)). Qed.

  (** * 2. The universal property *)

  Context {Y : Type} {opY : Y -> Y -> Y} {eY : Y} {invY : Y -> Y} `{!IsAbGroup opY eY invY}.

  Section Rec.

    Context (b : B -> Y) (c : C -> Y) `{!IsGroupHom opB opY b} `{!IsGroupHom opC opY c}
      (p : forall a, b (f a) = c (g a)).

    Lemma ab_pushout_vanish (x : B * C) : N x -> biprod_rec (opY := opY) b c x = eY.
    Proof.
      intro m. refine (Trunc_rec _ m). intros [a q]. destruct q. cbn.
      exact (ap (fun w => opY w (c (g a))) (grouphom_inv b (f a) @ ap invY (p a)) @ group_inv_l _).
    Qed.

    Definition ab_pushout_rec : ab_pushout_carrier -> Y
      := quotient_rec N (biprod_rec (opY := opY) b c) ab_pushout_vanish.

    Example ab_pushout_rec_class (x : B) (y : C)
      : ab_pushout_rec (qclass N (x, y)) = opY (b x) (c y) := idpath.

    Global Instance isgrouphom_ab_pushout_rec : IsGroupHom ab_pushout_mul opY ab_pushout_rec
      := isgrouphom_quotient_rec N _ ab_pushout_vanish.

    Lemma ab_pushout_rec_beta_inl (x : B) : ab_pushout_rec (ab_pushout_inl x) = b x.
    Proof. exact (biprod_rec_beta_inl b c x). Qed.

    Lemma ab_pushout_rec_beta_inr (y : C) : ab_pushout_rec (ab_pushout_inr y) = c y.
    Proof. exact (biprod_rec_beta_inr b c y). Qed.

    Theorem ab_pushout_rec_unique (h : ab_pushout_carrier -> Y) `{!IsGroupHom ab_pushout_mul opY h}
      (qb : forall x, h (ab_pushout_inl x) = b x) (qc : forall y, h (ab_pushout_inr y) = c y)
      : forall z, h z = ab_pushout_rec z.
    Proof.
      apply (quotient_rec_unique N _ ab_pushout_vanish h). intro x.
      exact (ap h (ab_pushout_split x) @ grouphom_op h _ _ @ ap011 opY (qb _) (qc _)).
    Qed.

  End Rec.

  Corollary ab_pushout_ind_homotopy (h k : ab_pushout_carrier -> Y)
    `{!IsGroupHom ab_pushout_mul opY h} `{!IsGroupHom ab_pushout_mul opY k}
    (qb : forall x, h (ab_pushout_inl x) = k (ab_pushout_inl x))
    (qc : forall y, h (ab_pushout_inr y) = k (ab_pushout_inr y))
    : forall z, h z = k z.
  Proof.
    intro z.
    exact (ab_pushout_rec_unique (k o ab_pushout_inl) (k o ab_pushout_inr)
             (fun a => ap k (ab_pushout_commsq a)) h qb qc z
           @ (ab_pushout_rec_unique (k o ab_pushout_inl) (k o ab_pushout_inr)
                (fun a => ap k (ab_pushout_commsq a)) k (fun _ => idpath) (fun _ => idpath) z)^).
  Qed.

  Definition ab_pushout_cocone : Type
    := {bc : hom_carrier (opA := opB) (opB := opY) * hom_carrier (opA := opC) (opB := opY) &
        forall a, (fst bc).1 (f a) = (snd bc).1 (g a)}.

  Definition ab_pushout_rec_hom (bcp : ab_pushout_cocone)
    : hom_carrier (opA := ab_pushout_mul) (opB := opY)
    := (@ab_pushout_rec (fst bcp.1).1 (snd bcp.1).1 (fst bcp.1).2 (snd bcp.1).2 bcp.2;
        @isgrouphom_ab_pushout_rec (fst bcp.1).1 (snd bcp.1).1 (fst bcp.1).2 (snd bcp.1).2 bcp.2).

  Theorem isequiv_ab_pushout_rec `{Funext} : IsEquiv ab_pushout_rec_hom.
  Proof.
    srapply isequiv_adjointify.
    - intros [h hh].
      refine (((h o ab_pushout_inl; _), (h o ab_pushout_inr; _));
              fun a => ap h (ab_pushout_commsq a)); exact _.
    - intros [h hh]. apply path_sigma_hprop. apply path_forall. intro z. symmetry.
      exact (ab_pushout_rec_unique _ _ _ h (fun _ => idpath) (fun _ => idpath) z).
    - intros [[[b hb] [c hc]] p]. apply path_sigma_hprop. apply path_prod';
        apply path_sigma_hprop; apply path_forall; intro x.
      + exact (@ab_pushout_rec_beta_inl b c hb hc p x).
      + exact (@ab_pushout_rec_beta_inr b c hb hc p x).
  Qed.

End AbPushout.

(** * 3. Surjections and injections *)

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

(** * 4. Functoriality *)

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
