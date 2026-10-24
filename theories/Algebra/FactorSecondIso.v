(** Composition factors up to isomorphism. For subgroups [x] and [y] of
    a finite group with [x] normal in [x ⊔ y], the meet [x ⊓ y] is
    normal in [y], and the inclusion of [y] in [x ⊔ y] induces an
    isomorphism [y / (x ⊓ y) ≅ (x ⊔ y) / x], the second isomorphism
    theorem inside [x ⊔ y]: it is surjective because every element of
    [x ⊔ y] is [k m] with [k] in [y] and [m] in [x], and injective
    because, the quotient being effective under Univalence, two classes
    equal in [(x ⊔ y) / x] differ by an element of [x], which lies in
    [y]. So the intervals that [JHIso] relates have isomorphic factors,
    and two composition series of a finite group have the same factors
    up to order and isomorphism, every factor of a series of normal
    steps being a group.

    Original. The isomorphism is Mathlib's
    [QuotientGroup.quotientInfEquivProdNormalQuotient]
    (GroupTheory.QuotientGroup.Basic), and the theorem is
    [CompositionSeries.jordan_holder] (Order.JordanHolder) read through
    the isomorphism of factors; nothing is copied. The surjectivity and
    injectivity arguments follow [SecondIsomorphism].

    Contents:
    1. The second isomorphism inside the join
    2. Intervals related by [JHIso]
    3. The factors of composition series

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, NormalSubgroup, QuotientGroup,
    SylowSet, SubgroupLattice, SubgroupNormalising, MaximalNormal,
    JordanHolderLattice, CompositionSeries, JordanHolderGroup,
    SubgroupFactor; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types, Truncations, Universes,
    Colimits.Quotient, Spaces.List, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Colimits.Quotient Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup SylowSet
  SubgroupLattice SubgroupNormalising MaximalNormal JordanHolderLattice CompositionSeries
  JordanHolderGroup SubgroupFactor.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

Section FactorSecondIso.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).
  Local Notation conj g k := (op g (op k (inv g))).

  (** * 1. The second isomorphism inside the join *)

  Lemma normalin_meet_of_join (x y : SB) (hn : IsNormalIn x (x ⊔ y)) : IsNormalIn (x ⊓ y) y.
  Proof.
    split.
    - intros a ha. exact (snd (fst (bool_pred_meet x y a) ha)).
    - intros g hg k hk. apply (snd (bool_pred_meet x y _)).
      destruct (fst (bool_pred_meet x y k) hk) as [kx ky]. split.
      + exact (snd hn g (sb_sub_join_r x y g hg) k kx).
      + exact (subgroup_op (bool_pred y.1) _ _ hg
                 (subgroup_op (bool_pred y.1) _ _ ky (subgroup_inv (bool_pred y.1) _ hg))).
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

    Context `{Univalence}.

    Theorem second_factor_isequiv : IsEquiv second_factor_map.
    Proof.
      apply isequiv_surj_emb.
      - apply BuildIsSurjection. srapply Quotient_ind_hprop. intros [a ha].
        assert (n : forall k, bool_pred y.1 k -> Normalises k x).
        { intros k hk. exact (snd hn k (sb_sub_join_r x y k hk)). }
        assert (ha' : bool_pred (y ⊔ x).1 a).
        { refine (sb_join_least x y (y ⊔ x) (sb_sub_join_r y x) (sb_sub_join_l y x) a ha). }
        pose proof (join_in_product y x n a ha') as q. strip_truncations.
        destruct q as [k [hk hka]].
        refine (tr (factor_class (x ⊓ y) y hm (k; hk); qglue _)). exact hka.
      - apply isembedding_isinj_hset. hnf. srapply Quotient_ind2_hprop.
        intros u v p. apply qglue.
        pose proof (@qclass_path_coset _ _ _ _ _ _ _ (isnormal_factor_pred _ _ hn) _ _ p) as c.
        apply (snd (bool_pred_meet x y _)). split.
        + exact c.
        + exact (subgroup_op (bool_pred y.1) _ _ (subgroup_inv (bool_pred y.1) _ u.2) v.2).
    Qed.

    (** The second isomorphism theorem: [y / (x ⊓ y) ≅ (x ⊔ y) / x]. *)
    Definition second_factor_iso : GroupIso (sb_factor (x ⊓ y) y hm) (sb_factor x (x ⊔ y) hn)
      := (Build_Equiv _ _ second_factor_map second_factor_isequiv; isgrouphom_second_factor_map).

    Example second_factor_iso_class (u : Y)
      : second_factor_iso (factor_class (x ⊓ y) y hm u) = factor_class x (x ⊔ y) hn (join_incl u)
      := idpath.
  End Second.

  (** * 2. Intervals related by [JHIso] *)

  Context `{Univalence}.

  Lemma factoriso_second (x y : SB) (m : IsMaximalNormal x (x ⊔ y))
    : FactorIso (x, x ⊔ y) (x ⊓ y, y).
  Proof.
    pose (hn := fst (fst m)). refine ((fun _ => normalin_meet_of_join x y hn, fun _ => hn), _).
    intros ha hb. exact (group_iso_inverse (second_factor_iso x y ha hb)).
  Defined. (* data: the isomorphism of factors *)

  (** Intervals related by [JHIso] have isomorphic factors. *)
  Theorem jhiso_factoriso (a b : SB * SB) (h : JHIso IsMaximalNormal a b) : FactorIso a b.
  Proof.
    exact (jhiso_rel FactorIso factoriso_refl factoriso_symm factoriso_trans factoriso_second a b h).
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
  Inductive PermFactor : list (SB * SB) -> list (SB * SB) -> Type :=
  | permfactor_nil : PermFactor nil nil
  | permfactor_cons (a a' : SB * SB) (l l' : list (SB * SB))
    : FactorIso a a' -> PermFactor l l' -> PermFactor (a :: l) (a' :: l')
  | permfactor_swap (a a' : SB * SB) (l : list (SB * SB))
    : PermFactor (a :: a' :: l) (a' :: a :: l)
  | permfactor_trans (l l' l'' : list (SB * SB))
    : PermFactor l l' -> PermFactor l' l'' -> PermFactor l l''.

  Example permfactor_one (a : SB * SB) : PermFactor (a :: nil) (a :: nil)
    := permfactor_cons a a nil nil (factoriso_refl a) permfactor_nil.

  Lemma permfactor_of_permiso (l l' : list (SB * SB)) (h : PermIso IsMaximalNormal l l')
    : PermFactor l l'.
  Proof.
    induction h as [|a a' l l' i h IH|a a' l|l l' l'' h1 IH1 h2 IH2].
    - exact permfactor_nil.
    - exact (permfactor_cons a a' l l' (jhiso_factoriso a a' i) IH).
    - exact (permfactor_swap a a' l).
    - exact (permfactor_trans _ _ _ IH1 IH2).
  Defined. (* data: the permutation and the isomorphisms of factors *)

  (** The Jordan–Hölder theorem for finite groups: two composition series
      have the same factors up to order and isomorphism. *)
  Theorem jordan_holder_factors (s1 s2 : CompositionSeries) : PermFactor (factors s1) (factors s2).
  Proof. exact (permfactor_of_permiso _ _ (jordan_holder_group s1 s2)). Defined. (* data: the permutation and the isomorphisms *)

End FactorSecondIso.
