(** Pullbacks of groups. For homomorphisms [f : B -> A] and
    [g : C -> A], the pairs [(b, c)] with [f b = g c] form a subgroup of
    the direct product [B × C], the pullback; its two projections are
    homomorphisms with [f ∘ pr1 = g ∘ pr2]. Two homomorphisms
    [b : X -> B], [c : X -> C] with [f ∘ b = g ∘ c] pair to a
    homomorphism into the pullback, and every homomorphism into it is
    the pairing of its two projections; under Funext this is an
    equivalence of such cones with the homomorphisms into the pullback.
    Homomorphisms between two cospans commuting with them induce a
    homomorphism between the pullbacks, an equivalence when the three
    components are, and pulling back along [g] and then along [g'] is
    pulling back along [g ∘ g'].

    Re-proved from Coq-HoTT Algebra.Groups.GrpPullback
    ([grp_pullback], [grp_pullback_pr1], [grp_pullback_pr2],
    [grp_pullback_corec], [grp_pullback_corec'],
    [isequiv_grp_pullback_corec], [functor_grp_pullback],
    [equiv_functor_grp_pullback], [equiv_grp_pullback_compose_r]) onto
    the Quince tower. Differences: the pullback is the subgroup of the
    direct product cut out by [f ∘ fst = g ∘ snd], not the kernel's
    [Pullback] with a group structure built on it; the equivalences of
    groups are homomorphisms that are equivalences of carriers; the
    wild-category instance [haspullbacks_group] is left out.

    Contents:
    1. The pullback
    2. Maps into the pullback
    3. Functoriality

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, Subgroup, Biproduct; Hierarchy
    Operations, Notations, Monoid, Group, AlgebraStructures; HoTT
    Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom Subgroup Biproduct.

Section GroupPullback.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB} `{!IsGroup opC eC invC}
    (f : B -> A) (g : C -> A) `{!IsGroupHom opB opA f} `{!IsGroupHom opC opA g}.

  (** * 1. The pullback *)

  Definition grp_pullback_pred (x : B * C) : Type := f (fst x) = g (snd x).

  Example grp_pullback_pred_pair (b : B) (c : C) : grp_pullback_pred (b, c) = (f b = g c)
    := idpath.

  Global Instance issubgroup_grp_pullback
    : IsSubgroup (biprod_op (opA := opB) (opB := opC)) (biprod_unit (eA := eB) (eB := eC))
        (biprod_inv (invA := invB) (invB := invC)) grp_pullback_pred.
  Proof.
    apply issubgroup_criterion.
    - intro x. exact _.
    - exact (grouphom_unit f @ (grouphom_unit g)^).
    - intros [b c] [b' c'] p q. unfold grp_pullback_pred in *. cbn in *.
      refine (grouphom_op f _ _ @ ap011 opA p (grouphom_inv f b') @ _ @ (grouphom_op g _ _)^).
      exact (ap (opA (g c)) (ap invA q @ (grouphom_inv g c')^)).
  Qed.

  Definition grp_pullback_carrier : Type := subgroup_carrier grp_pullback_pred.

  Definition grp_pullback_mul : grp_pullback_carrier -> grp_pullback_carrier -> grp_pullback_carrier
    := subgroup_mul grp_pullback_pred.

  Definition grp_pullback : Group := subgroup_group grp_pullback_pred.

  Definition grp_pullback_pr1 (x : grp_pullback_carrier) : B := fst x.1.

  Definition grp_pullback_pr2 (x : grp_pullback_carrier) : C := snd x.1.

  Definition grp_pullback_commsq (x : grp_pullback_carrier)
    : f (grp_pullback_pr1 x) = g (grp_pullback_pr2 x) := x.2.

  Example grp_pullback_unit_pr1 : grp_pullback_pr1 (group_unit grp_pullback) = eB := idpath.

  Global Instance isgrouphom_grp_pullback_pr1 : IsGroupHom grp_pullback_mul opB grp_pullback_pr1
    := Build_IsGroupHom _ _ grp_pullback_mul opB grp_pullback_pr1 (fun _ _ => idpath).

  Global Instance isgrouphom_grp_pullback_pr2 : IsGroupHom grp_pullback_mul opC grp_pullback_pr2
    := Build_IsGroupHom _ _ grp_pullback_mul opC grp_pullback_pr2 (fun _ _ => idpath).

  (** * 2. Maps into the pullback *)

  Context {X : Type} {opX : X -> X -> X} {eX : X} {invX : X -> X} `{!IsGroup opX eX invX}.

  Definition grp_pullback_corec (b : X -> B) (c : X -> C) (p : forall x, f (b x) = g (c x))
    (x : X) : grp_pullback_carrier
    := ((b x, c x); p x).

  Example grp_pullback_corec_pr1 (b : X -> B) (c : X -> C) (p : forall x, f (b x) = g (c x))
    (x : X) : grp_pullback_pr1 (grp_pullback_corec b c p x) = b x := idpath.

  Example grp_pullback_corec_pr2 (b : X -> B) (c : X -> C) (p : forall x, f (b x) = g (c x))
    (x : X) : grp_pullback_pr2 (grp_pullback_corec b c p x) = c x := idpath.

  Global Instance isgrouphom_grp_pullback_corec (b : X -> B) (c : X -> C)
    (p : forall x, f (b x) = g (c x)) `{!IsGroupHom opX opB b} `{!IsGroupHom opX opC c}
    : IsGroupHom opX grp_pullback_mul (grp_pullback_corec b c p).
  Proof.
    constructor. intros x y. apply path_sigma_hprop.
    exact (path_prod' (grouphom_op b x y) (grouphom_op c x y)).
  Qed.

  Lemma grp_pullback_corec_eta (h : X -> grp_pullback_carrier) (x : X)
    : h x = grp_pullback_corec (grp_pullback_pr1 o h) (grp_pullback_pr2 o h)
              (fun x => grp_pullback_commsq (h x)) x.
  Proof. reflexivity. Qed.

  (** A cone over the cospan: two homomorphisms out of [X] with
      [f ∘ b = g ∘ c]. *)
  Definition grp_pullback_cone : Type
    := {b : hom_carrier (opA := opX) (opB := opB) &
        {c : hom_carrier (opA := opX) (opB := opC) & forall x, f (b.1 x) = g (c.1 x)}}.

  Example grp_pullback_cone_unfold
    : grp_pullback_cone = {b : hom_carrier (opA := opX) (opB := opB) &
        {c : hom_carrier (opA := opX) (opB := opC) & forall x, f (b.1 x) = g (c.1 x)}}
    := idpath.

  Definition grp_pullback_corec_hom (bcp : grp_pullback_cone)
    : hom_carrier (opA := opX) (opB := grp_pullback_mul)
    := (grp_pullback_corec bcp.1.1 bcp.2.1.1 bcp.2.2;
        @isgrouphom_grp_pullback_corec _ _ _ bcp.1.2 bcp.2.1.2).

  Theorem isequiv_grp_pullback_corec `{Funext} : IsEquiv grp_pullback_corec_hom.
  Proof.
    srapply isequiv_adjointify.
    - intros [h hh].
      refine ((grp_pullback_pr1 o h; _); (grp_pullback_pr2 o h; _);
              fun x => grp_pullback_commsq (h x)); exact _.
    - intro h. apply path_sigma_hprop. apply path_forall. intro x.
      exact (grp_pullback_corec_eta h.1 x)^.
    - intros [[b hb] [[c hc] p]]. cbn.
      rewrite (path_ishprop (isgrouphom_compose (grp_pullback_corec b c p) grp_pullback_pr1) hb),
        (path_ishprop (isgrouphom_compose (grp_pullback_corec b c p) grp_pullback_pr2) hc).
      reflexivity.
  Qed.

End GroupPullback.

(** * 3. Functoriality *)

Section Functor.

  Context {A B C A' B' C' : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    {opA' : A' -> A' -> A'} {eA' : A'} {invA' : A' -> A'}
    {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    {opC' : C' -> C' -> C'} {eC' : C'} {invC' : C' -> C'}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB} `{!IsGroup opC eC invC}
    `{!IsGroup opA' eA' invA'} `{!IsGroup opB' eB' invB'} `{!IsGroup opC' eC' invC'}
    (f : B -> A) (g : C -> A) `{!IsGroupHom opB opA f} `{!IsGroupHom opC opA g}
    (f' : B' -> A') (g' : C' -> A') `{!IsGroupHom opB' opA' f'} `{!IsGroupHom opC' opA' g'}
    (alpha : A -> A') (beta : B -> B') (gamma : C -> C')
    `{!IsGroupHom opB opB' beta} `{!IsGroupHom opC opC' gamma}
    (h : forall b, f' (beta b) = alpha (f b)) (k : forall c, alpha (g c) = g' (gamma c)).

  Definition functor_grp_pullback
    : grp_pullback_carrier f g -> grp_pullback_carrier f' g'
    := grp_pullback_corec f' g' (beta o grp_pullback_pr1 f g) (gamma o grp_pullback_pr2 f g)
         (fun x => h _ @ ap alpha (grp_pullback_commsq f g x) @ k _).

  Example functor_grp_pullback_pr1 (x : grp_pullback_carrier f g)
    : grp_pullback_pr1 f' g' (functor_grp_pullback x) = beta (grp_pullback_pr1 f g x) := idpath.

  Global Instance isgrouphom_functor_grp_pullback
    : IsGroupHom (grp_pullback_mul f g) (grp_pullback_mul f' g') functor_grp_pullback
    := isgrouphom_grp_pullback_corec f' g' _ _ _.

  (** When [alpha], [beta] and [gamma] are equivalences, the inverses
      form a map of cospans the other way, and the two induced maps are
      inverse. *)
  Theorem isequiv_functor_grp_pullback `{!IsEquiv alpha} `{!IsEquiv beta} `{!IsEquiv gamma}
    : IsEquiv functor_grp_pullback.
  Proof.
    srapply isequiv_adjointify.
    - refine (grp_pullback_corec f g (beta^-1 o grp_pullback_pr1 f' g')
                (gamma^-1 o grp_pullback_pr2 f' g') _).
      intro x. apply (equiv_inj alpha).
      refine ((h _)^ @ ap f' (eisretr beta _) @ grp_pullback_commsq f' g' x @ _).
      exact (ap g' (eisretr gamma _)^ @ (k _)^).
    - intros [[b c] p]. apply path_sigma_hprop. exact (path_prod' (eisretr beta b) (eisretr gamma c)).
    - intros [[b c] p]. apply path_sigma_hprop. exact (path_prod' (eissect beta b) (eissect gamma c)).
  Qed.

End Functor.

(** Pulling back along [g] and then along [g'] is pulling back along
    the composite. *)
Section Compose.

  Context {X Y Y' Z : Type} {opX : X -> X -> X} {eX : X} {invX : X -> X}
    {opY : Y -> Y -> Y} {eY : Y} {invY : Y -> Y}
    {opY' : Y' -> Y' -> Y'} {eY' : Y'} {invY' : Y' -> Y'}
    {opZ : Z -> Z -> Z} {eZ : Z} {invZ : Z -> Z}
    `{!IsGroup opX eX invX} `{!IsGroup opY eY invY} `{!IsGroup opY' eY' invY'}
    `{!IsGroup opZ eZ invZ}
    (f : X -> Z) (g' : Y' -> Y) (g : Y -> Z)
    `{!IsGroupHom opX opZ f} `{!IsGroupHom opY' opY g'} `{!IsGroupHom opY opZ g}.

  Definition grp_pullback_compose_r
    : grp_pullback_carrier (grp_pullback_pr2 f g) g' -> grp_pullback_carrier f (g o g')
    := grp_pullback_corec f (g o g') (grp_pullback_pr1 f g o grp_pullback_pr1 _ g')
         (grp_pullback_pr2 _ g')
         (fun x => grp_pullback_commsq f g _ @ ap g (grp_pullback_commsq _ g' x)).

  Example grp_pullback_compose_r_pr2 (x : grp_pullback_carrier (grp_pullback_pr2 f g) g')
    : grp_pullback_pr2 f (g o g') (grp_pullback_compose_r x) = grp_pullback_pr2 _ g' x := idpath.

  Global Instance isgrouphom_grp_pullback_compose_r
    : IsGroupHom (grp_pullback_mul (grp_pullback_pr2 f g) g') (grp_pullback_mul f (g o g'))
        grp_pullback_compose_r
    := isgrouphom_grp_pullback_corec f (g o g') _ _ _.

  Theorem isequiv_grp_pullback_compose_r : IsEquiv grp_pullback_compose_r.
  Proof.
    srapply isequiv_adjointify.
    - intros [[x y'] p]. exact ((((x, g' y'); p), y'); idpath).
    - intros [[x y'] p]. apply path_sigma_hprop. reflexivity.
    - intros [[[[x y] p] y'] q]. apply path_sigma_hprop.
      refine (path_prod' _ idpath). apply path_sigma_hprop. exact (path_prod' idpath q^).
  Qed.

End Compose.
