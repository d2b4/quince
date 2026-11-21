(** The splittings of a relative monad and their morphisms. For a
    relative monad [T] on [J : C -> D], a splitting is a precategory
    [E] with a relative adjunction [(L, R, φ)] between [J] and [E]
    whose relative monad is [T]. A morphism of splittings from
    [(E, L, R, φ)] to [(E', L', R', φ')] is a functor [V : E -> E'] with
    [V·L = L'], [R = R'·V] and [φ' (V g) = φ g]. The two equalities of
    functors are recorded as what [path_functor] takes, object paths and
    squares, and [φ' (V g) = φ g] reads through those paths. Splittings
    and their morphisms have identities and composites; when the base
    [D] has a set of objects, the splittings whose precategory has a
    set of objects form a precategory, a morphism determined by its
    functor.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    2.12 (page 8), its first three sentences: the splittings "form a
    category", a morphism a functor [V] with [V·L = L'], [R = R'·V] and
    [V (φ_{X,Y} k) = φ'_{X,V Y} k]. The paper's [φ] is the inverse of
    the equivalence here (as in [RelAdjunction]); the condition here is
    the paper's with [φ'] applied to both sides. The paper's categories
    are set-theoretic, where equality of functors is a proposition; here
    the category is the one of the splittings with a set of objects over
    a base with a set of objects, where it is one too, and the identity
    and composite are defined for every splitting.

    Contents:
    1. Splittings and their morphisms
    2. The functor equalities
    3. Identity and composition
    4. The precategory of strict splittings

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor FunctorPath FunctorUnitors StrictCategory
  SectionCategory IdtomorSquare RelativeMonad RelativeAdjunction.

(** * 1. Splittings and their morphisms *)

Section Splitting.

  Context {C D : PreCategory} {J : Functor C D} (T : RelMonad J).

  Record RelSplitting := {
    spl_cat : PreCategory ;
    spl_left : Functor C spl_cat ;
    spl_right : Functor spl_cat D ;
    spl_adj : RelAdjunction J spl_left spl_right ;
    spl_splits : RelSplits spl_adj T }.

  Record IsSplitMor (S S' : RelSplitting) (V : Functor (spl_cat S) (spl_cat S')) := {
    sm_left_ob : forall c : C, V (spl_left S c) = spl_left S' c ;
    sm_left_mor : forall (c c' : C) (f : hom c c'),
      cat_comp (fmor V (fmor (spl_left S) f)) (idtomor (sm_left_ob c'))
      = cat_comp (idtomor (sm_left_ob c)) (fmor (spl_left S') f) ;
    sm_right_ob : forall e : spl_cat S, spl_right S e = spl_right S' (V e) ;
    sm_right_mor : forall (e e' : spl_cat S) (h : hom e e'),
      cat_comp (fmor (spl_right S) h) (idtomor (sm_right_ob e'))
      = cat_comp (idtomor (sm_right_ob e)) (fmor (spl_right S') (fmor V h)) ;
    sm_equiv : forall (c : C) (e : spl_cat S) (g : hom (spl_left S c) e),
      radj_equiv (spl_adj S') c (V e) (cat_comp (idtomor (sm_left_ob c)^) (fmor V g))
      = cat_comp (radj_equiv (spl_adj S) c e g) (idtomor (sm_right_ob e)) }.

  Definition SplitMor (S S' : RelSplitting) : Type
    := {V : Functor (spl_cat S) (spl_cat S') & IsSplitMor S S' V}.

End Splitting.

Arguments spl_cat {C D J T} _.
Arguments spl_left {C D J T} _.
Arguments spl_right {C D J T} _.
Arguments spl_adj {C D J T} _.
Arguments spl_splits {C D J T} _.
Arguments Build_IsSplitMor {C D J T S S' V} _ _ _ _ _.
Arguments sm_left_ob {C D J T S S' V} _ c.
Arguments sm_left_mor {C D J T S S' V} _ {c c'} f.
Arguments sm_right_ob {C D J T S S' V} _ e.
Arguments sm_right_mor {C D J T S S' V} _ {e e'} h.
Arguments sm_equiv {C D J T S S' V} _ {c e} g.
Arguments IsSplitMor {C D J T} S S' V.
Arguments SplitMor {C D J T} S S'.

(** A splitting's relative monad is [T]. *)
Example relsplitting_relmonad {C D : PreCategory} {J : Functor C D} {T : RelMonad J}
  (S : RelSplitting T)
  : reladj_relmonad (spl_adj S) = T
  := spl_splits S.

(** A relative adjunction splits its own relative monad. *)
Definition reladj_splitting {C D E : PreCategory} {J : Functor C D} {L : Functor C E}
  {R : Functor E D} (P : RelAdjunction J L R)
  : RelSplitting (reladj_relmonad P)
  := Build_RelSplitting _ E L R P idpath.

Example reladj_splitting_cat {C D E : PreCategory} {J : Functor C D} {L : Functor C E}
  {R : Functor E D} (P : RelAdjunction J L R)
  : spl_cat (reladj_splitting P) = E
  := idpath.

(** * 2. The functor equalities *)

Section Paths.

  Context `{Funext} {C D : PreCategory} {J : Functor C D} {T : RelMonad J}
    {S S' : RelSplitting T}.

  (** The paper's [V·L = L']. *)
  Definition splitmor_left_path (m : SplitMor S S')
    : functor_compose (spl_left S) m.1 = spl_left S'
    := path_functor (functor_compose (spl_left S) m.1) (spl_left S') (sm_left_ob m.2)
         (fun c c' f => sm_left_mor m.2 f).

  (** The paper's [R = R'·V]. *)
  Definition splitmor_right_path (m : SplitMor S S')
    : spl_right S = functor_compose m.1 (spl_right S')
    := path_functor (spl_right S) (functor_compose m.1 (spl_right S')) (sm_right_ob m.2)
         (fun e e' h => sm_right_mor m.2 h).

  Lemma splitmor_left_path_ob (m : SplitMor S S') (c : C)
    : ap10 (ap fobj (splitmor_left_path m)) c = sm_left_ob m.2 c.
  Proof. exact (ap_fobj_path_functor _ _ _ _ c). Qed.

End Paths.

(** * 3. Identity and composition *)

Section IdComp.

  Context {C D : PreCategory} {J : Functor C D} {T : RelMonad J}.

  Definition splitmor_id (S : RelSplitting T) : SplitMor S S.
  Proof.
    refine (functor_identity _; _).
    snapply Build_IsSplitMor.
    - intro c. exact idpath.
    - intros c c' f. exact (id_right _ @ (id_left _)^).
    - intro e. exact idpath.
    - intros e e' h. exact (id_right _ @ (id_left _)^).
    - intros c e g. exact (ap _ (id_left g) @ (id_right _)^).
  Defined. (* data: the identity of the precategory *)

  Example splitmor_id_fun (S : RelSplitting T) : (splitmor_id S).1 = functor_identity _
    := idpath.

  Definition splitmor_comp {S S' S'' : RelSplitting T} (m : SplitMor S S')
    (m' : SplitMor S' S'') : SplitMor S S''.
  Proof.
    refine (functor_compose m.1 m'.1; _).
    snapply Build_IsSplitMor.
    - intro c. exact (ap m'.1 (sm_left_ob m.2 c) @ sm_left_ob m'.2 c).
    - intros c c' f. cbn.
      rewrite !idtomor_pp, <- !fmor_idtomor.
      refine (assoc _ _ _ @ _ @ assoc _ _ _).
      refine (ap (fun w => cat_comp w _) ((fmor_comp m'.1 _ _)^
                @ ap (fmor m'.1) (sm_left_mor m.2 f) @ fmor_comp m'.1 _ _) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (sm_left_mor m'.2 f)).
    - intro e. exact (sm_right_ob m.2 e @ sm_right_ob m'.2 (m.1 e)).
    - intros e e' h. cbn.
      rewrite !idtomor_pp.
      refine (assoc _ _ _ @ _ @ assoc _ _ _).
      refine (ap (fun w => cat_comp w _) (sm_right_mor m.2 h) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (sm_right_mor m'.2 (fmor m.1 h))).
    - intros c e g. cbn.
      rewrite inv_pp, idtomor_pp, <- ap_V, <- fmor_idtomor, assoc'.
      rewrite <- fmor_comp, (sm_equiv m'.2 (cat_comp (idtomor (sm_left_ob m.2 c)^) (fmor m.1 g))).
      rewrite (sm_equiv m.2 g), idtomor_pp. exact (assoc' _ _ _).
  Defined. (* data: the composition of the precategory *)

  Example splitmor_comp_fun {S S' S'' : RelSplitting T} (m : SplitMor S S')
    (m' : SplitMor S' S'')
    : (splitmor_comp m m').1 = functor_compose m.1 m'.1
    := idpath.

End IdComp.

(** * 4. The precategory of strict splittings *)

Section Strict.

  Context `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
    `{IsStrictCategory D}.

  Local Definition issig_issplitmor (S S' : RelSplitting T)
    (V : Functor (spl_cat S) (spl_cat S'))
    : _ <~> IsSplitMor S S' V
    := ltac:(issig).

  (** Over a strict base, the conditions on a functor into a strict
      splitting are a proposition. *)
  Global Instance ishprop_issplitmor (S S' : RelSplitting T) `{IsStrictCategory (spl_cat S')}
    (V : Functor (spl_cat S) (spl_cat S'))
    : IsHProp (IsSplitMor S S' V).
  Proof. exact (istrunc_equiv_istrunc _ (issig_issplitmor S S' V)). Qed.

  Definition path_splitmor {S S' : RelSplitting T} `{IsStrictCategory (spl_cat S')}
    (m m' : SplitMor S S') (p : m.1 = m'.1)
    : m = m'
    := path_sigma_hprop m m' p.

  Record StrictSplitting := {
    ss_splitting :> RelSplitting T ;
    ss_strict : IsStrictCategory (spl_cat ss_splitting) }.

  Local Existing Instance ss_strict.

  #[local] Instance hom_relsplit : Hom StrictSplitting := fun S S' => SplitMor S S'.
  #[local] Instance catid_relsplit : CatId StrictSplitting := fun S => splitmor_id S.
  #[local] Instance catcomp_relsplit : CatComp StrictSplitting
    := fun S S' S'' m m' => splitmor_comp m m'.

  #[local] Instance isprecategory_relsplit : IsPreCategory StrictSplitting.
  Proof.
    snapply Build_IsPreCategory.
    - intros S S'. unfold hom, hom_relsplit, SplitMor. exact _.
    - intros S S' m. apply path_splitmor. exact (functor_compose_id_left _).
    - intros S S' m. apply path_splitmor. exact (functor_compose_id_right _).
    - intros S1 S2 S3 S4 m m' m''. apply path_splitmor. exact (functor_compose_assoc _ _ _).
  Qed.

  (** Altenkirch, Chapman and Uustalu's category of splittings. *)
  Definition relsplit_precategory : PreCategory := Build_PreCategory StrictSplitting _ _ _ _.

  Example relsplit_precategory_comp {S S' S'' : relsplit_precategory} (m : hom S S')
    (m' : hom S' S'')
    : (cat_comp m m').1 = functor_compose m.1 m'.1
    := idpath.

End Strict.


Arguments ishprop_issplitmor {_ C D J T _} S S' {_} V.
Arguments path_splitmor {_ C D J T _ S S' _} m m' p.
Arguments Build_StrictSplitting {C D J T} _ _.
