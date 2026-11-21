(** Biproducts of abelian groups. The product [A × B] of two abelian
    groups under the componentwise operations is an abelian group, with
    injections [a ↦ (a, 0)], [b ↦ (0, b)] and the two projections as
    homomorphisms. It is a coproduct: two homomorphisms [f : A -> Y],
    [g : B -> Y] into an abelian group give [(a, b) ↦ f a + g b], a
    homomorphism restricting to [f] and [g], and every homomorphism out
    of [A × B] is so given by its restrictions; under Funext this is an
    equivalence of the pairs of homomorphisms with the homomorphisms
    out of [A × B]. It is a product: two homomorphisms from a group pair
    to a homomorphism into [A × B]. The diagonal and codiagonal are
    homomorphisms. The componentwise operations make the product of any
    two groups a group, the direct product, with the projections, the
    injections and the pairing of homomorphisms as homomorphisms.

    Re-proved from Coq-HoTT Algebra.AbGroups.Biproduct ([ab_biprod],
    [ab_biprod_inl], [ab_biprod_inr], [ab_biprod_pr1], [ab_biprod_pr2],
    [ab_biprod_rec], [ab_biprod_rec_beta_inl], [ab_biprod_rec_beta_inr],
    [ab_biprod_rec_eta], [isequiv_ab_biprod_rec], [ab_biprod_corec],
    [ab_diagonal], [ab_codiagonal]) and Algebra.Groups.Group
    ([grp_prod], [grp_prod_corec]) onto the Quince tower: a product of
    carriers with explicit componentwise operations.

    Contents:
    1. The biproduct
    2. Injections and projections
    3. Maps out of the biproduct
    4. Maps into the biproduct; diagonal and codiagonal
    5. The direct product of groups

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.Biproduct (injections,
    projections, its beta and eta laws); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 338 upstream lines; reproved.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Group (`grp_prod`,
    `grp_prod_corec`: the direct product of groups, section 5); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1311 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom.

Section Biproduct.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsAbGroup opA eA invA} `{!IsAbGroup opB eB invB}.

  (** * 1. The biproduct *)

  Definition biprod_op (x y : A * B) : A * B := (opA (fst x) (fst y), opB (snd x) (snd y)).
  Definition biprod_unit : A * B := (eA, eB).
  Definition biprod_inv (x : A * B) : A * B := (invA (fst x), invB (snd x)).

  Example biprod_inv_pair (a : A) (b : B) : biprod_inv (a, b) = (invA a, invB b) := idpath.

  Example biprod_op_pair (a a' : A) (b b' : B)
    : biprod_op (a, b) (a', b') = (opA a a', opB b b') := idpath.

  Global Instance isabgroup_biprod : IsAbGroup biprod_op biprod_unit biprod_inv.
  Proof.
    snrefine (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
               (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _).
    - exact _.
    - intros [a b] [c d] [f g]. exact (path_prod' (sg_assoc a c f) (sg_assoc b d g)).
    - intros [a b]. exact (path_prod' (monoid_unit_l a) (monoid_unit_l b)).
    - intros [a b]. exact (path_prod' (monoid_unit_r a) (monoid_unit_r b)).
    - intros [a b]. exact (path_prod' (group_inv_l a) (group_inv_l b)).
    - intros [a b]. exact (path_prod' (group_inv_r a) (group_inv_r b)).
    - intros [a b] [c d]. exact (path_prod' (abgroup_comm a c) (abgroup_comm b d)).
  Qed.

  Definition ab_biprod : AbGroup
    := Build_AbGroup (A * B) biprod_op biprod_unit biprod_inv isabgroup_biprod.

  (** * 2. Injections and projections *)

  Definition biprod_inl (a : A) : A * B := (a, eB).
  Definition biprod_inr (b : B) : A * B := (eA, b).

  Example biprod_inl_fst (a : A) : fst (biprod_inl a) = a := idpath.

  Example biprod_inr_snd (b : B) : snd (biprod_inr b) = b := idpath.

  Example ab_biprod_unit : abgroup_unit ab_biprod = (eA, eB) := idpath.

  Global Instance isgrouphom_biprod_inl : IsGroupHom opA biprod_op biprod_inl
    := Build_IsGroupHom _ _ opA biprod_op biprod_inl (fun a a' => path_prod' idpath (monoid_unit_l eB)^).

  Global Instance isgrouphom_biprod_inr : IsGroupHom opB biprod_op biprod_inr
    := Build_IsGroupHom _ _ opB biprod_op biprod_inr (fun b b' => path_prod' (monoid_unit_l eA)^ idpath).

  Global Instance isgrouphom_fst : IsGroupHom biprod_op opA fst
    := Build_IsGroupHom _ _ biprod_op opA fst (fun _ _ => idpath).

  Global Instance isgrouphom_snd : IsGroupHom biprod_op opB snd
    := Build_IsGroupHom _ _ biprod_op opB snd (fun _ _ => idpath).

  Lemma biprod_split (x : A * B) : x = biprod_op (biprod_inl (fst x)) (biprod_inr (snd x)).
  Proof. destruct x as [a b]. exact (path_prod' (monoid_unit_r a)^ (monoid_unit_l b)^). Qed.

  (** * 3. Maps out of the biproduct *)

  Context {Y : Type} {opY : Y -> Y -> Y} {eY : Y} {invY : Y -> Y} `{!IsAbGroup opY eY invY}.

  Definition biprod_rec (f : A -> Y) (g : B -> Y) (x : A * B) : Y := opY (f (fst x)) (g (snd x)).

  Example biprod_rec_pair (f : A -> Y) (g : B -> Y) (a : A) (b : B)
    : biprod_rec f g (a, b) = opY (f a) (g b) := idpath.

  Global Instance isgrouphom_biprod_rec (f : A -> Y) (g : B -> Y)
    `{!IsGroupHom opA opY f} `{!IsGroupHom opB opY g} : IsGroupHom biprod_op opY (biprod_rec f g).
  Proof.
    constructor. intros x y. unfold biprod_rec. cbn.
    rewrite (grouphom_op f), (grouphom_op g). exact (abgroup_interchange _ _ _ _).
  Qed.

  Lemma biprod_rec_beta_inl (f : A -> Y) (g : B -> Y) `{!IsGroupHom opB opY g} (a : A)
    : biprod_rec f g (biprod_inl a) = f a.
  Proof. exact (ap (opY (f a)) (grouphom_unit g) @ monoid_unit_r _). Qed.

  Lemma biprod_rec_beta_inr (f : A -> Y) (g : B -> Y) `{!IsGroupHom opA opY f} (b : B)
    : biprod_rec f g (biprod_inr b) = g b.
  Proof. exact (ap (fun w => opY w (g b)) (grouphom_unit f) @ monoid_unit_l _). Qed.

  Lemma biprod_rec_eta (h : A * B -> Y) `{!IsGroupHom biprod_op opY h} (x : A * B)
    : h x = biprod_rec (h o biprod_inl) (h o biprod_inr) x.
  Proof. exact (ap h (biprod_split x) @ grouphom_op h _ _). Qed.

  Definition biprod_rec_hom (fg : hom_carrier (opA := opA) (opB := opY)
                                  * hom_carrier (opA := opB) (opB := opY))
    : hom_carrier (opA := biprod_op) (opB := opY)
    := (biprod_rec (fst fg).1 (snd fg).1;
        @isgrouphom_biprod_rec _ _ (fst fg).2 (snd fg).2).

  Theorem isequiv_biprod_rec `{Funext} : IsEquiv biprod_rec_hom.
  Proof.
    srapply isequiv_adjointify.
    - intro h. exact ((h.1 o biprod_inl; @isgrouphom_compose _ _ _ _ _ _ _ _ _ h.2),
                      (h.1 o biprod_inr; @isgrouphom_compose _ _ _ _ _ _ _ _ _ h.2)).
    - intro h. apply path_hom. intro x. exact (@biprod_rec_eta h.1 h.2 x)^.
    - intros [f g]. apply path_prod'; apply path_hom; intro x.
      + exact (@biprod_rec_beta_inl f.1 g.1 g.2 x).
      + exact (@biprod_rec_beta_inr f.1 g.1 f.2 x).
  Qed.

  (** * 4. Maps into the biproduct; diagonal and codiagonal *)

  Definition biprod_corec {X : Type} (f : X -> A) (g : X -> B) (x : X) : A * B := (f x, g x).

  Global Instance isgrouphom_biprod_corec {X : Type} {opX : X -> X -> X} (f : X -> A) (g : X -> B)
    `{!IsGroupHom opX opA f} `{!IsGroupHom opX opB g} : IsGroupHom opX biprod_op (biprod_corec f g)
    := Build_IsGroupHom _ _ opX biprod_op (biprod_corec f g) (fun x y => path_prod' (grouphom_op f x y) (grouphom_op g x y)).

  Example biprod_corec_fst {X : Type} (f : X -> A) (g : X -> B) (x : X)
    : fst (biprod_corec f g x) = f x := idpath.

End Biproduct.

Section Diagonal.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsAbGroup op e inv}.

  Definition ab_diagonal (a : A) : A * A := (a, a).

  Example ab_diagonal_fst (a : A) : fst (ab_diagonal a) = a := idpath.

  Global Instance isgrouphom_ab_diagonal : IsGroupHom op (biprod_op (opA := op) (opB := op)) ab_diagonal
    := Build_IsGroupHom _ _ op (biprod_op (opA := op) (opB := op)) ab_diagonal (fun _ _ => idpath).

  Definition ab_codiagonal : A * A -> A := biprod_rec (opY := op) idmap idmap.

  Example ab_codiagonal_pair (a b : A) : ab_codiagonal (a, b) = op a b := idpath.

  Global Instance isgrouphom_ab_codiagonal : IsGroupHom (biprod_op (opA := op) (opB := op)) op ab_codiagonal
    := isgrouphom_biprod_rec (eY := e) (invY := inv) idmap idmap.

End Diagonal.

(** * 5. The direct product of groups *)

(** The operations of section 1 do not use commutativity, so they make
    the product of any two groups a group; the injections, projections
    and pairings of section 2 and 4 are homomorphisms between groups. *)
Section DirectProduct.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}.

  Global Instance isgroup_biprod
    : IsGroup (biprod_op (opA := opA) (opB := opB)) (biprod_unit (eA := eA) (eB := eB))
        (biprod_inv (invA := invA) (invB := invB)).
  Proof.
    snrefine (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact _.
    - intros [a b] [c d] [f g]. exact (path_prod' (sg_assoc a c f) (sg_assoc b d g)).
    - intros [a b]. exact (path_prod' (monoid_unit_l a) (monoid_unit_l b)).
    - intros [a b]. exact (path_prod' (monoid_unit_r a) (monoid_unit_r b)).
    - intros [a b]. exact (path_prod' (group_inv_l a) (group_inv_l b)).
    - intros [a b]. exact (path_prod' (group_inv_r a) (group_inv_r b)).
  Qed.

  Definition grp_prod : Group
    := Build_Group (A * B) biprod_op biprod_unit biprod_inv isgroup_biprod.

  Example grp_prod_unit : group_unit grp_prod = (eA, eB) := idpath.

End DirectProduct.
