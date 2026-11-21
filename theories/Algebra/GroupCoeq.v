(** Coequalisers of groups. For homomorphisms [f g : A -> B], the
    coequaliser is the quotient of [B] by the normal closure of the
    elements [f a · (g a)⁻¹]. The projection from [B] is a homomorphism
    identifying [f a] with [g a]. A homomorphism [h : B -> C] with
    [h ∘ f = h ∘ g] kills those elements, so it kills their normal
    closure and descends to the coequaliser, uniquely; under Funext
    this is an equivalence of such homomorphisms with the homomorphisms
    out of the coequaliser. A map of parallel pairs induces a
    homomorphism of coequalisers; identities induce identities,
    composites composites, and isomorphisms equivalences.

    Re-proved from Coq-HoTT Algebra.Groups.GroupCoeq ([GroupCoeq],
    [groupcoeq_in], [groupcoeq_glue], [groupcoeq_rec],
    [equiv_groupcoeq_rec], [groupcoeq_ind_hprop],
    [groupcoeq_ind_homotopy], [functor_groupcoeq]) onto the Quince
    tower. Differences: the coequaliser is a quotient by a normal
    closure, as Presentation's presented groups are, rather than an
    amalgamated free product of [B] with itself over [A * A]; so it
    needs neither free products nor [Funext] for its universal
    property. The functor laws of section 3 are re-proved from
    Algebra.AbGroups.Coequalizer ([functor_ab_coeq_id],
    [functor_ab_coeq_compose], [grp_iso_ab_coeq]), where upstream
    states them for abelian groups; they hold for any groups.

    Contents:
    1. The coequaliser
    2. The universal property
    3. Functoriality

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.GroupCoeq; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 115 upstream lines; reproved.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.Coequalizer
    (`functor_ab_coeq_id`, `functor_ab_coeq_compose`, `grp_iso_ab_coeq`, for
    any groups); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 125 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom Subgroup NormalSubgroup QuotientGroup
  NormalClosure.

Section GroupCoeq.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    (f g : A -> B) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opB g}.

  (** * 1. The coequaliser *)

  (** The relators [f a · (g a)⁻¹], as a family over [B]. *)
  Definition groupcoeq_relator (y : B) : Type := {a : A & opB (f a) (invB (g a)) = y}.

  Example groupcoeq_relator_in (a : A) : groupcoeq_relator (opB (f a) (invB (g a)))
    := (a; idpath).

  Local Notation N := (normal_closure (op := opB) (e := eB) (inv := invB) groupcoeq_relator).

  Definition groupcoeq_carrier : Type := quotient (op := opB) (inv := invB) N.

  Definition groupcoeq_mul : groupcoeq_carrier -> groupcoeq_carrier -> groupcoeq_carrier
    := qmul (op := opB) (e := eB) (inv := invB) N.

  Definition group_coeq : Group := quotient_group (op := opB) (e := eB) (inv := invB) N.

  Definition groupcoeq_in (b : B) : groupcoeq_carrier := qclass N b.

  Example group_coeq_unit : group_unit group_coeq = groupcoeq_in eB := idpath.

  Global Instance isgrouphom_groupcoeq_in : IsGroupHom opB groupcoeq_mul groupcoeq_in := _.

  Lemma groupcoeq_glue (a : A) : groupcoeq_in (f a) = groupcoeq_in (g a).
  Proof.
    apply (group_eq_of_op_inv (op := groupcoeq_mul)
             (unit := qone (op := opB) (e := eB) (inv := invB) N)
             (inv := qinv (op := opB) (e := eB) (inv := invB) N)).
    exact (qclass_normal N _ (normal_closure_in groupcoeq_relator _ (a; idpath))).
  Qed.

  (** Every element is the class of an element of [B], so a family of
      propositions holding on classes holds everywhere. *)
  Definition groupcoeq_ind_hprop (P : groupcoeq_carrier -> Type) `{forall z, IsHProp (P z)}
    (h : forall b, P (groupcoeq_in b)) : forall z, P z
    := Quotient_ind_hprop _ P h.

  (** * 2. The universal property *)

  Context {C : Type} {opC : C -> C -> C} {eC : C} {invC : C -> C} `{!IsGroup opC eC invC}.

  Section Rec.

    Context (h : B -> C) `{!IsGroupHom opB opC h} (p : forall a, h (f a) = h (g a)).

    Lemma groupcoeq_vanish (y : B) : N y -> h y = eC.
    Proof.
      apply (normal_closure_vanish groupcoeq_relator h). intros z [a q]. destruct q.
      refine (grouphom_op h _ _ @ ap011 opC (p a) (grouphom_inv h (g a)) @ _).
      exact (group_inv_r _).
    Qed.

    Definition groupcoeq_rec : groupcoeq_carrier -> C
      := quotient_rec (op := opB) (e := eB) (inv := invB) N h groupcoeq_vanish.

    Example groupcoeq_rec_in (b : B) : groupcoeq_rec (groupcoeq_in b) = h b := idpath.

    Global Instance isgrouphom_groupcoeq_rec : IsGroupHom groupcoeq_mul opC groupcoeq_rec := _.

    Theorem groupcoeq_rec_unique (k : groupcoeq_carrier -> C)
      (q : forall b, k (groupcoeq_in b) = h b) : forall z, k z = groupcoeq_rec z.
    Proof. exact (quotient_rec_unique N h groupcoeq_vanish k q). Qed.

  End Rec.

  (** Two homomorphisms out of the coequaliser agreeing on classes are
      equal. *)
  Lemma groupcoeq_ind_homotopy (k l : groupcoeq_carrier -> C)
    (q : forall b, k (groupcoeq_in b) = l (groupcoeq_in b)) : forall z, k z = l z.
  Proof. exact (groupcoeq_ind_hprop _ q). Qed.

  Definition groupcoeq_cocone : Type
    := {h : hom_carrier (opA := opB) (opB := opC) & forall a, h.1 (f a) = h.1 (g a)}.

  Example groupcoeq_cocone_unfold
    : groupcoeq_cocone = {h : hom_carrier (opA := opB) (opB := opC) & forall a, h.1 (f a) = h.1 (g a)}
    := idpath.

  Definition groupcoeq_rec_hom (hp : groupcoeq_cocone) : hom_carrier (opA := groupcoeq_mul) (opB := opC)
    := (groupcoeq_rec hp.1.1 (IsGroupHom2 := hp.1.2) hp.2;
        isgrouphom_groupcoeq_rec hp.1.1 (IsGroupHom2 := hp.1.2) hp.2).

  Theorem isequiv_groupcoeq_rec `{Funext} : IsEquiv groupcoeq_rec_hom.
  Proof.
    srapply isequiv_adjointify.
    - intros [k hk]. refine ((k o groupcoeq_in; _); fun a => ap k (groupcoeq_glue a)). exact _.
    - intros [k hk]. apply path_sigma_hprop. apply path_forall. intro z. cbn.
      exact (groupcoeq_ind_homotopy _ k (fun b => idpath) z).
    - intros [[h hh] p]. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity.
  Qed.

End GroupCoeq.

(** * 3. Functoriality *)

Section Functor.

  Context {A B A' B' : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opA' : A' -> A' -> A'} {eA' : A'} {invA' : A' -> A'}
    {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    `{!IsGroup opA' eA' invA'} `{!IsGroup opB' eB' invB'}
    (f g : A -> B) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opB g}
    (f' g' : A' -> B') `{!IsGroupHom opA' opB' f'} `{!IsGroupHom opA' opB' g'}
    (alpha : A -> A') (beta : B -> B') `{!IsGroupHom opB opB' beta}
    (p : forall a, f' (alpha a) = beta (f a)) (q : forall a, g' (alpha a) = beta (g a)).

  Definition functor_groupcoeq : groupcoeq_carrier f g -> groupcoeq_carrier f' g'
    := groupcoeq_rec f g (groupcoeq_in f' g' o beta)
         (fun a => ap (groupcoeq_in f' g') (p a)^ @ groupcoeq_glue f' g' (alpha a)
                   @ ap (groupcoeq_in f' g') (q a)).

  Example functor_groupcoeq_in (b : B)
    : functor_groupcoeq (groupcoeq_in f g b) = groupcoeq_in f' g' (beta b) := idpath.

  Global Instance isgrouphom_functor_groupcoeq
    : IsGroupHom (groupcoeq_mul f g) (groupcoeq_mul f' g') functor_groupcoeq := _.

End Functor.

(** The identity of a parallel pair induces the identity, and composites
    induce composites; so isomorphisms of parallel pairs induce
    equivalences of coequalisers. *)
Section FunctorLaws.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    (f g : A -> B) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opB g}.

  Lemma functor_groupcoeq_id (z : groupcoeq_carrier f g)
    : functor_groupcoeq f g f g idmap idmap (fun _ => idpath) (fun _ => idpath) z = z.
  Proof. revert z. srapply groupcoeq_ind_hprop. intro b. reflexivity. Qed.

  Context {A' B' : Type} {opA' : A' -> A' -> A'} {eA' : A'} {invA' : A' -> A'}
    {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    `{!IsGroup opA' eA' invA'} `{!IsGroup opB' eB' invB'}
    (f' g' : A' -> B') `{!IsGroupHom opA' opB' f'} `{!IsGroupHom opA' opB' g'}
    {A'' B'' : Type} {opA'' : A'' -> A'' -> A''} {eA'' : A''} {invA'' : A'' -> A''}
    {opB'' : B'' -> B'' -> B''} {eB'' : B''} {invB'' : B'' -> B''}
    `{!IsGroup opA'' eA'' invA''} `{!IsGroup opB'' eB'' invB''}
    (f'' g'' : A'' -> B'') `{!IsGroupHom opA'' opB'' f''} `{!IsGroupHom opA'' opB'' g''}
    (alpha : A -> A') (beta : B -> B') `{!IsGroupHom opB opB' beta}
    (p : forall a, f' (alpha a) = beta (f a)) (q : forall a, g' (alpha a) = beta (g a))
    (alpha' : A' -> A'') (beta' : B' -> B'') `{!IsGroupHom opB' opB'' beta'}
    (p' : forall a, f'' (alpha' a) = beta' (f' a)) (q' : forall a, g'' (alpha' a) = beta' (g' a)).

  Lemma functor_groupcoeq_compose (z : groupcoeq_carrier f g)
    : functor_groupcoeq f' g' f'' g'' alpha' beta' p' q'
        (functor_groupcoeq f g f' g' alpha beta p q z)
      = functor_groupcoeq f g f'' g'' (alpha' o alpha) (beta' o beta)
          (fun a => p' (alpha a) @ ap beta' (p a)) (fun a => q' (alpha a) @ ap beta' (q a)) z.
  Proof. revert z. srapply groupcoeq_ind_hprop. intro b. reflexivity. Qed.

End FunctorLaws.

Section FunctorEquiv.

  Context {A B A' B' : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opA' : A' -> A' -> A'} {eA' : A'} {invA' : A' -> A'}
    {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    `{!IsGroup opA' eA' invA'} `{!IsGroup opB' eB' invB'}
    (f g : A -> B) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opB g}
    (f' g' : A' -> B') `{!IsGroupHom opA' opB' f'} `{!IsGroupHom opA' opB' g'}
    (alpha : A -> A') (beta : B -> B') `{!IsGroupHom opB opB' beta}
    `{!IsEquiv alpha} `{!IsEquiv beta}
    (p : forall a, f' (alpha a) = beta (f a)) (q : forall a, g' (alpha a) = beta (g a)).

  Local Instance isgrouphom_groupcoeq_beta_inverse : IsGroupHom opB' opB beta^-1
    := isgrouphom_inverse beta.

  Theorem isequiv_functor_groupcoeq : IsEquiv (functor_groupcoeq f g f' g' alpha beta p q).
  Proof.
    assert (pi : forall a, f (alpha^-1 a) = beta^-1 (f' a)).
    { intro a. apply (equiv_inj beta). refine ((p _)^ @ ap f' (eisretr alpha a) @ (eisretr beta _)^). }
    assert (qi : forall a, g (alpha^-1 a) = beta^-1 (g' a)).
    { intro a. apply (equiv_inj beta). refine ((q _)^ @ ap g' (eisretr alpha a) @ (eisretr beta _)^). }
    srapply isequiv_adjointify.
    - exact (functor_groupcoeq f' g' f g alpha^-1 beta^-1 pi qi).
    - srapply groupcoeq_ind_hprop. intro b. exact (ap (groupcoeq_in f' g') (eisretr beta b)).
    - srapply groupcoeq_ind_hprop. intro b. exact (ap (groupcoeq_in f g) (eissect beta b)).
  Qed.

End FunctorEquiv.
