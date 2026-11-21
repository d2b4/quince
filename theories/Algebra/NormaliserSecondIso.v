(** The second isomorphism theorem in its normaliser form. Let [H] and
    [N] be subgroups of a group with every element of [H] in the
    normaliser of [N] ([Algebra.Normaliser]), so [h n h⁻¹ ∈ N] for
    [h ∈ H] and [n ∈ N]; [N] need not be normal in the group. Then the
    products [h n] form a subgroup [HN]
    ([issubgroup_products_normalising]), as
    [h n h' n' = (h h') (h'⁻¹ n h') n'] and
    [(h n)⁻¹ = h⁻¹ (h n⁻¹ h⁻¹)], and it has the elements of the join
    [H ⊔ N] of the lattice of subgroups ([join_products]), so under
    Univalence it is that join ([join_products_path]). [N] is normal in
    [H] and in any subgroup [K] with the elements of [HN], and the
    inclusion [H -> K] induces an equivalence of groups
    [H / (H ∩ N) ≃ K / N] ([second_iso_normalising]); for [K = H ⊔ N]
    this is [H / (H ∩ N) ≃ (H ⊔ N) / N] ([second_iso_join]).
    [Algebra.SecondIsomorphism] is the case of [N] normal in the group
    ([normal_normaliser]), there with [K = HN], and takes [products]
    from here.

    Original. The statements are Mathlib's
    [Subgroup.coe_mul_of_left_le_normalizer_right]
    (Algebra/Group/Subgroup/Pointwise.lean) and
    [QuotientGroup.quotientInfEquivProdNormalizerQuotient]
    (GroupTheory/QuotientGroup/Basic.lean), at commit [56a00585]; nothing
    is copied. Mathlib's hypothesis is [H ≤ normalizer N], here
    [forall h, H h -> normaliser N h]; its [N.subgroupOf H] is here [N]
    restricted to the carrier of [H], and its equivalence of groups a
    homomorphism ([isgrouphom_second_iso_normalising_map]) that is an
    equivalence.

    Contents:
    1. The subgroup of products
    2. The join is the subgroup of products
    3. The theorem

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Notations Monoid.
From Quince.Algebra Require Import GroupHom Subgroup SubgroupGenerated NormalSubgroup NormalClosure
  QuotientGroup Normaliser SubgroupCompleteLattice.

Local Open Scope hierarchy_scope.

(** The products [h n] with [h ∈ H] and [n ∈ N]. *)
Definition products {A : Type} {op : A -> A -> A} (H N : A -> Type) (x : A) : Type
  := merely {h : A & {n : A & (H h * N n * (x = op h n))%type}}.

(** Every element normalises a normal subgroup, so a normal [N] is the
    case of [hHN] that [Algebra.SecondIsomorphism] takes. *)
Lemma normal_normaliser {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (N : A -> Type) `{!IsNormalSubgroup op e inv N} (g : A)
  : normaliser (op := op) (inv := inv) N g.
Proof.
  intro x. split; intro p.
  - refine (transport N _ (normal_conj N (inv g) _ p)). unfold conj_by. group_paths op e inv.
  - exact (normal_conj N g x p).
Qed.

Section Products.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (H : A -> Type) `{!IsSubgroup op e inv H} (N : A -> Type) `{!IsSubgroup op e inv N}
    (hHN : forall h, H h -> normaliser (op := op) (inv := inv) N h).

  (** * 1. The subgroup of products *)

  (** [h n h⁻¹ ∈ N] for [h ∈ H] and [n ∈ N]. *)
  Lemma normalising_conj (h n : A) (ph : H h) (pn : N n) : N (op h (op n (inv h))).
  Proof. exact (snd (hHN h ph n) pn). Qed.

  Global Instance issubgroup_products_normalising : IsSubgroup op e inv (products (op := op) H N).
  Proof.
    srefine (Build_IsSubgroup A op e inv (products (op := op) H N) _ _ _ _).
    - exact (tr (e; (e; (subgroup_unit H, subgroup_unit N, (monoid_unit_l e)^)))).
    - intros x y px py. unfold products in *. strip_truncations.
      destruct px as [h [n [[ph pn] px]]], py as [h' [n' [[ph' pn'] py]]].
      refine (tr (op h h'; (op (op (inv h') (op n (inv (inv h')))) n'; _))).
      refine (subgroup_op H _ _ ph ph',
              subgroup_op N _ _ (normalising_conj _ n (subgroup_inv H h' ph') pn) pn', _).
      rewrite px, py. group_paths op e inv.
    - intros x px. unfold products in *. strip_truncations. destruct px as [h [n [[ph pn] px]]].
      refine (tr (inv h; (op h (op (inv n) (inv h)); _))).
      refine (subgroup_inv H _ ph, normalising_conj h _ ph (subgroup_inv N _ pn), _).
      rewrite px. group_paths op e inv.
  Qed.

  Definition products_in_l (h : A) (ph : H h) : products (op := op) H N h
    := tr (h; (e; (ph, subgroup_unit N, (monoid_unit_r h)^))).

  Definition products_in_r (n : A) (pn : N n) : products (op := op) H N n
    := tr (e; (n; (subgroup_unit H, pn, (monoid_unit_l n)^))).

  Example products_in_l_unit : products (op := op) H N e := products_in_l e (subgroup_unit H).

  Example products_in_r_unit : products (op := op) H N e := products_in_r e (subgroup_unit N).

End Products.

(** * 2. The join is the subgroup of products *)

Section Join.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation SG := (Subgroups (op := op) (e := e) (inv := inv)).

  (** Mathlib's [Subgroup.coe_mul_of_left_le_normalizer_right]. *)
  Theorem join_products (H N : SG)
    (hHN : forall h, H.1 h -> normaliser (op := op) (inv := inv) N.1 h) (x : A)
    : (H ⊔ N).1 x <-> products (op := op) H.1 N.1 x.
  Proof.
    destruct H as [H iH], N as [N iN]. cbn in hHN |- *. split.
    - pose proof (issubgroup_products_normalising H N hHN).
      apply (generated_rec _ (products (op := op) H N)). intros y [hy|ny].
      + exact (products_in_l H N y hy).
      + exact (products_in_r H N y ny).
    - intro p. unfold products in p. strip_truncations. destruct p as [h [n [[ph pn] p]]].
      rewrite p. exact (subgroup_op _ _ _ (generated_in _ h (inl ph)) (generated_in _ n (inr pn))).
  Qed.

  Context {ua : Univalence}.

  Theorem join_products_path (H N : SG)
    (hHN : forall h, H.1 h -> normaliser (op := op) (inv := inv) N.1 h)
    : H ⊔ N
      = (products (op := op) H.1 N.1;
         @issubgroup_products_normalising _ _ _ _ _ H.1 H.2 N.1 N.2 hHN).
  Proof. apply path_subgroups. exact (join_products H N hHN). Qed.

End Join.

(** * 3. The theorem *)

Section Second.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (H : A -> Type) `{!IsSubgroup op e inv H} (N : A -> Type) `{!IsSubgroup op e inv N}
    (hHN : forall h, H h -> normaliser (op := op) (inv := inv) N h)
    (K : A -> Type) `{!IsSubgroup op e inv K} (hK : forall x, K x <-> products (op := op) H N x).

  (** [N] restricted to [H], the subgroup [H ∩ N] of [H], is normal in [H]. *)
  Definition isnormal_restrict_normalising_l
    : IsNormalSubgroup (subgroup_mul H) (subgroup_one H) (subgroup_neg H)
        (fun u : subgroup_carrier H => N u.1).
  Proof.
    constructor.
    - exact (issubgroup_preimage pr1 N).
    - intros g n p. exact (normalising_conj H N hHN g.1 n.1 g.2 p).
  Defined. (* data: an instance whose fields are computed with *)

  (** [N] restricted to [K] is normal in [K]: [h m n m⁻¹ h⁻¹ ∈ N]. *)
  Definition isnormal_restrict_normalising
    : IsNormalSubgroup (subgroup_mul K) (subgroup_one K) (subgroup_neg K)
        (fun u : subgroup_carrier K => N u.1).
  Proof.
    constructor.
    - exact (issubgroup_preimage pr1 N).
    - intros g n p. change (N (op g.1 (op n.1 (inv g.1)))).
      pose proof (fst (hK g.1) g.2) as q. unfold products in q.
      revert q; apply Trunc_rec; intros [h [m [[ph pm] q]]]. rewrite q.
      refine (transport N _ (normalising_conj H N hHN h _ ph
                (subgroup_op N _ _ (subgroup_op N _ _ pm p) (subgroup_inv N _ pm)))).
      group_paths op e inv.
  Defined. (* data: an instance whose fields are computed with *)

  #[local] Existing Instances isnormal_restrict_normalising_l isnormal_restrict_normalising.

  Example normalising_restrict_conj (g n : subgroup_carrier K) (p : N n.1)
    : N (op g.1 (op n.1 (inv g.1)))
    := normal_conj (fun u : subgroup_carrier K => N u.1) g n p.

  Local Notation SH := (subgroup_carrier H).
  Local Notation SK := (subgroup_carrier K).
  Local Notation NH := (fun u : SH => N u.1).
  Local Notation NK := (fun u : SK => N u.1).
  Local Notation mulH := (subgroup_mul (op := op) (e := e) (inv := inv) H).
  Local Notation mulK := (subgroup_mul (op := op) (e := e) (inv := inv) K).
  Local Notation QH := (quotient (op := mulH) (inv := subgroup_neg H) NH).
  Local Notation QK := (quotient (op := mulK) (inv := subgroup_neg K) NK).
  Local Notation clsH := (qclass (op := mulH) (inv := subgroup_neg H) NH).
  Local Notation clsK := (qclass (op := mulK) (inv := subgroup_neg K) NK).

  (** The inclusion [H -> K]. *)
  Definition normalising_incl (u : SH) : SK := (u.1; snd (hK u.1) (products_in_l H N u.1 u.2)).

  Example normalising_incl_pr1 (u : SH) : (normalising_incl u).1 = u.1 := idpath.

  Global Instance isgrouphom_normalising_incl : IsGroupHom mulH mulK normalising_incl
    := Build_IsGroupHom _ _ _ _ normalising_incl
         (fun u v => path_sigma_hprop (normalising_incl (mulH u v))
                      (mulK (normalising_incl u) (normalising_incl v)) idpath).

  Global Instance isgrouphom_normalising_proj
    : IsGroupHom mulH (qmul NK) (fun u => clsK (normalising_incl u))
    := isgrouphom_compose _ _.

  (** The map [H / (H ∩ N) -> K / N] the inclusion induces. *)
  Definition second_iso_normalising_map : QH -> QK
    := quotient_rec NH (fun u => clsK (normalising_incl u))
         (fun u p => qclass_normal NK (normalising_incl u) p).

  Example second_iso_normalising_map_class (u : SH)
    : second_iso_normalising_map (clsH u) = clsK (normalising_incl u) := idpath.

  Global Instance isgrouphom_second_iso_normalising_map
    : IsGroupHom (qmul NH) (qmul NK) second_iso_normalising_map
    := isgrouphom_quotient_rec NH _ _.

  Context {ua : Univalence}.

  (** Mathlib's [QuotientGroup.quotientInfEquivProdNormalizerQuotient],
      for any [K] with the elements of [HN]. *)
  Theorem second_iso_normalising : IsEquiv second_iso_normalising_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. srapply Quotient_ind_hprop. intros [x px].
      pose proof (fst (hK x) px) as q. unfold products in q. strip_truncations.
      destruct q as [h [n [[ph pn] p]]].
      refine (tr (clsH (h; ph); qglue _)). change (N (op (inv h) x)).
      rewrite p. refine (transport N _ pn). group_paths op e inv.
    - apply isembedding_isinj_hset. hnf. srapply Quotient_ind2_hprop.
      intros u v p. apply qglue. exact (qclass_path_coset NK _ _ p).
  Qed.

  Definition second_iso_normalising_equiv : QH <~> QK
    := Build_Equiv _ _ second_iso_normalising_map second_iso_normalising.

End Second.

Section SecondJoin.

  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv}.

  Local Notation SG := (Subgroups (op := op) (e := e) (inv := inv)).

  (** [H / (H ∩ N) ≃ (H ⊔ N) / N] when [H] normalises [N]: Mathlib's
      [QuotientGroup.quotientInfEquivProdNormalizerQuotient]. *)
  Theorem second_iso_join (H N : SG)
    (hHN : forall h, H.1 h -> normaliser (op := op) (inv := inv) N.1 h)
    : IsEquiv (@second_iso_normalising_map _ _ _ _ _ H.1 H.2 N.1 N.2 hHN (H ⊔ N).1 (H ⊔ N).2
                 (join_products H N hHN)).
  Proof. exact (second_iso_normalising _ _ _ _ _). Qed.

End SecondJoin.
