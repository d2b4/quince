(** Composition factors up to isomorphism. For subgroups [x] and [y] of
    a finite group with [x] normal in [x ⊔ y], the meet [x ⊓ y] is
    normal in [y], and the inclusion of [y] in [x ⊔ y] induces an
    isomorphism [y / (x ⊓ y) ≅ (x ⊔ y) / x], the second isomorphism
    theorem inside [x ⊔ y]: every element of [y] normalises [x] and
    every element of [x ⊔ y] is [k m] with [k] in [y] and [m] in [x], so
    under Univalence the map is [NormaliserSecondIso]'s
    [second_iso_normalising] between quotients by predicates with the
    same elements. So the intervals that [JHIso] relates have isomorphic factors,
    and two composition series of a finite group have the same factors
    up to order and isomorphism, every factor of a series of normal
    steps being a group.

    Original. The isomorphism is Mathlib's
    [QuotientGroup.quotientInfEquivProdNormalizerQuotient]
    (GroupTheory.QuotientGroup.Basic; its case [x] normal in the group
    is [quotientInfEquivProdNormalQuotient]), and the theorem is
    [CompositionSeries.jordan_holder] (Order.JordanHolder) read through
    the isomorphism of factors; nothing is copied. The isomorphism is
    derived as [FactorAnyGroup.factor_second_iso] is.

    Contents:
    1. The second isomorphism inside the join
    2. Intervals related by [JHIso]
    3. The factors of composition series

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Colimits.Quotient.
From Quince.Hierarchy Require Import List Operations Notations Monoid
  AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup NormalClosure QuotientGroup
  Normaliser SylowSet SubgroupLattice SubgroupNormalising MaximalNormal JordanHolderLattice
  CompositionSeries JordanHolderGroup SubgroupFactor NormaliserSecondIso FactorAnyGroup.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

Section FactorSecondIso.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).

  (** * 1. The second isomorphism inside the join *)

  Lemma normalin_meet_of_join (x y : SB) (hn : IsNormalIn x (x ⊔ y)) : IsNormalIn (x ⊓ y) y.
  Proof.
    split.
    - intros a ha. exact (snd (fst (bool_pred_meet x y a) ha)).
    - intros g hg k hk. apply (snd (bool_pred_meet x y _)).
      destruct (fst (bool_pred_meet x y k) hk) as [kx ky]. split.
      + exact (snd hn g (sb_sub_join_r x y g hg) k kx).
      + unfold conj_by. exact (subgroup_op (bool_pred y.1) _ _ hg
                 (subgroup_op (bool_pred y.1) _ _ ky (subgroup_inv (bool_pred y.1) _ hg))).
  Qed.

  (** Every element of [y] normalises [x], when [x] is normal in [x ⊔ y]. *)
  Lemma join_normaliser (x y : SB) (hn : IsNormalIn x (x ⊔ y)) (k : A) (hk : bool_pred y.1 k)
    : normaliser (op := op) (inv := inv) (bool_pred x.1) k.
  Proof.
    apply (fst (normaliser_pred_iff x k)). split.
    - exact (snd hn k (sb_sub_join_r x y k hk)).
    - exact (snd hn (inv k) (sb_sub_join_r x y _ (subgroup_inv (bool_pred y.1) k hk))).
  Qed.

  (** The elements of [x ⊔ y] are the products of [y] and [x], when [x]
      is normal in [x ⊔ y]: [FactorAnyGroup.join_products_normalin] for
      subgroups as maps to [Bool]. *)
  Lemma join_products_bool (x y : SB) (hn : IsNormalIn x (x ⊔ y)) (a : A)
    : bool_pred (x ⊔ y).1 a <-> products (op := op) (bool_pred y.1) (bool_pred x.1) a.
  Proof.
    split.
    - intro ha.
      pose proof (join_in_product y x (fun k hk => snd hn k (sb_sub_join_r x y k hk)) a
                    (sb_join_least x y (y ⊔ x) (sb_sub_join_r y x) (sb_sub_join_l y x) a ha)) as q.
      unfold in_product in q. strip_truncations. destruct q as [k [hk hka]].
      refine (tr (k; (op (inv k) a; ((hk, hka), _)))). group_paths op e inv.
    - apply Trunc_rec. intros [h [m [[ph pm] p]]]. refine (transport (bool_pred (x ⊔ y).1) p^ _).
      exact (subgroup_op (bool_pred (x ⊔ y).1) _ _ (sb_sub_join_r x y h ph) (sb_sub_join_l x y m pm)).
  Qed.

  Section Second.
    Context (x y : SB) (hn : IsNormalIn x (x ⊔ y)) (hm : IsNormalIn (x ⊓ y) y).

    Local Notation Y := (subgroup_carrier (bool_pred y.1)).
    Local Notation J := (subgroup_carrier (bool_pred (x ⊔ y).1)).
    Local Notation mulY := (subgroup_mul (op := op) (e := e) (inv := inv) (bool_pred y.1)).
    Local Notation mulJ := (subgroup_mul (op := op) (e := e) (inv := inv) (bool_pred (x ⊔ y).1)).

    (** [y] as a subgroup of [x ⊔ y]. *)
    Definition join_incl (u : Y) : J := (u.1; sb_sub_join_r x y u.1 u.2).

    Example join_incl_pr1 (u : Y) : (join_incl u).1 = u.1 := idpath.

    Global Instance isgrouphom_join_incl : IsGroupHom mulY mulJ join_incl
      := Build_IsGroupHom _ _ _ _ join_incl
           (fun u v => path_sigma_hprop (join_incl (mulY u v)) (mulJ (join_incl u) (join_incl v))
                         idpath).

    Definition second_factor_proj (u : Y) : sb_factor x (x ⊔ y) hn
      := factor_class x (x ⊔ y) hn (join_incl u).

    Example second_factor_proj_at (u : Y) : second_factor_proj u = factor_class x (x ⊔ y) hn (join_incl u)
      := idpath.

    Global Instance isgrouphom_second_factor_proj
      : IsGroupHom mulY (group_op (sb_factor x (x ⊔ y) hn)) second_factor_proj
      := isgrouphom_compose join_incl (factor_class x (x ⊔ y) hn).

    Definition second_factor_map : sb_factor (x ⊓ y) y hm -> sb_factor x (x ⊔ y) hn.
    Proof.
      refine (quotient_rec (op := mulY) (e := subgroup_one (bool_pred y.1))
                (inv := subgroup_neg (bool_pred y.1)) (factor_pred (x ⊓ y) y) second_factor_proj _).
      intros u hu. apply (@qclass_normal _ _ _ _ _ _ (isnormal_factor_pred _ _ hn)).
      exact (fst (fst (bool_pred_meet x y u.1) hu)).
    Defined. (* data: the map of the isomorphism *)

    Example second_factor_map_class (u : Y)
      : second_factor_map (factor_class (x ⊓ y) y hm u) = second_factor_proj u
      := idpath.

    Global Instance isgrouphom_second_factor_map
      : IsGroupHom (group_op (sb_factor (x ⊓ y) y hm)) (group_op (sb_factor x (x ⊔ y) hn))
          second_factor_map.
    Proof. unfold second_factor_map. exact _. Qed.
  End Second.

End FactorSecondIso.

(** Under Univalence, which gives [Funext]. *)
Section FactorSecondIsoUA.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).

  Section Second.
    Context (x y : SB) (hn : IsNormalIn x (x ⊔ y)) (hm : IsNormalIn (x ⊓ y) y).

    Local Notation Y := (subgroup_carrier (bool_pred y.1)).

    Local Notation hHN := (join_normaliser x y hn).
    Local Notation hK := (join_products_bool x y hn).

    (** The map is [NormaliserSecondIso.second_iso_normalising_map] at
        [y], [x] and [x ⊔ y], between quotients by predicates with the
        same elements, as [FactorAnyGroup.factor_second_iso] is. *)
    Theorem second_factor_isequiv : IsEquiv (second_factor_map x y hn hm).
    Proof.
      pose (iL := isnormal_restrict_normalising_l (bool_pred y.1) (bool_pred x.1) hHN).
      pose (iK := isnormal_restrict_normalising (bool_pred y.1) (bool_pred x.1) hHN
                    (bool_pred (x ⊔ y).1) hK).
      pose (f := quotient_iso_iff _ _ (iP := isnormal_factor_pred _ _ hm) (iQ := iL)
                   (fun u => (fun hu => fst (fst (bool_pred_meet x y u.1) hu),
                              fun hu => snd (bool_pred_meet x y u.1) (hu, u.2)))).
      pose (g := quotient_iso_iff _ _ (iP := iK) (iQ := isnormal_factor_pred _ _ hn)
                   (fun u => (idmap, idmap))).
      pose (s := Build_Equiv _ _ _ (second_iso_normalising _ _ hHN _ hK)).
      snrefine (isequiv_homotopic (g o s o f) _).
      - exact (equiv_isequiv (group_iso_equiv g oE s oE group_iso_equiv f)).
      - srapply Quotient_ind_hprop. intro u. cbn beta. refine (ap (qclass _) _).
        apply path_sigma_hprop. reflexivity.
    Qed.

    (** The second isomorphism theorem: [y / (x ⊓ y) ≅ (x ⊔ y) / x]. *)
    Definition second_factor_iso : GroupIso (sb_factor (x ⊓ y) y hm) (sb_factor x (x ⊔ y) hn)
      := (Build_Equiv _ _ (second_factor_map x y hn hm) second_factor_isequiv;
          isgrouphom_second_factor_map x y hn hm).

    Example second_factor_iso_class (u : Y)
      : second_factor_iso (factor_class (x ⊓ y) y hm u) = factor_class x (x ⊔ y) hn (join_incl x y u)
      := idpath.
  End Second.

  (** * 2. Intervals related by [JHIso] *)

  Lemma factoriso_second (x y : SB) (m : IsMaximalNormal x (x ⊔ y))
    : FactorIso (x, x ⊔ y) (x ⊓ y, y).
  Proof.
    pose (hn := fst (fst m)). refine ((fun _ => normalin_meet_of_join x y hn, fun _ => hn), _).
    intros ha hb. exact (group_iso_inverse (second_factor_iso x y ha hb)).
  Defined. (* data: the isomorphism of factors *)

  (** Intervals related by [JHIso] have isomorphic factors. *)
  Theorem jhiso_factoriso (a b : SB * SB) (h : JHIso IsMaximalNormal a b) : FactorIso a b.
  Proof.
    exact (jhiso_rel FactorIso factorisoby_refl factorisoby_symm factorisoby_trans factoriso_second
             a b h).
  Defined. (* data: the isomorphism of factors *)

  (** * 3. The factors of composition series *)

  (** Every factor of a series of normal steps is a normal step. *)
  Lemma factors_normal {b t : SB} (s : NormalSeries b t) (a : SB * SB)
    (i : InList a (factors s))
    : IsMaximalNormal (fst a) (snd a).
  Proof.
    induction s as [|u v s IH m].
    - destruct i.
    - destruct i as [p | i].
      + destruct p. exact m.
      + exact (IH i).
  Defined. (* data: a factor's proof of maximal normality *)

  (** Lists of intervals equal up to order and isomorphic factors. *)
  Definition PermFactor : list (SB * SB) -> list (SB * SB) -> Type := PermRel FactorIso.

  Example permfactor_one `{Funext} (a : SB * SB) : PermFactor (a :: nil) (a :: nil)
    := permrel_cons a a nil nil (factorisoby_refl a) permrel_nil.

  (** The Jordan–Hölder theorem for finite groups: two composition series
      have the same factors up to order and isomorphism, under
      Univalence. *)
  Theorem jordan_holder_factors (s1 s2 : CompositionSeries) : PermFactor (factors s1) (factors s2).
  Proof. exact (permrel_map _ _ jhiso_factoriso _ _ (jordan_holder_group s1 s2)). Defined. (* data: the permutation and the isomorphisms *)

End FactorSecondIsoUA.
