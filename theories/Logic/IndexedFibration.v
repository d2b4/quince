(** The total fibration of an indexed preorder. An indexed preorder
    [(P, rx)] over [C] ([Logic/Hyperdoctrine]) has a total category
    ([ipf_total]): an object is an object [c] of [C] with [x : P c], a
    morphism [(a, x) -> (b, y)] a map [f : a -> b] with [x ≤ f^* y].
    The first projection ([ipf_proj]) has preordered fibres and a
    cleaving ([ipf_cleaving]) lifting [f] at [(b, y)] to
    [(a, f^* y) -> (b, y)]. Its fibre over [a] has the order of [P a]
    ([ipf_le_iff]), read through [ipf_val], and its reindexing that of
    [P] ([ipf_val_rx_le], [ipf_rx_le_val]), so a first-order
    hyperdoctrine on [P] makes the projection a first-order fibration
    ([ipf_first_order]); the powerset hyperdoctrine gives one over
    sets ([pow_first_order]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 1.10.1, p. 107 (the Grothendieck
    completion of an indexed category, here of an indexed preorder,
    whose fibre morphisms [X -> u^*(Y)] are instances of the order),
    and Definition 4.2.1 (iii), p. 233; the powerset case is
    [Logic/PowersetHyperdoctrine]'s. [Categories/Grothendieck] builds
    the construction for a pseudofunctor into categories; an indexed
    preorder is functorial only up to the order's equivalence, so it
    is built here directly, and Jacobs's isomorphisms [η], [μ] of the
    identity and composite become the order's [ipo_le_id] and
    [ipo_le_comp].

    Contents:
    1. The total category and its projection
    2. The cleaving
    3. The fibres and their reindexing
    4. First-order hyperdoctrines give first-order fibrations
    5. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets.
From Quince.Categories Require Import Category Functor BinProduct Exponential Terminal CartesianMorphism
  Fibration.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws FibredPreorder
  FirstOrderFibration PowersetHyperdoctrine.

Local Open Scope hierarchy_scope.

Section Total.

  Context {C : PreCategory} {P : C -> Type} `{forall c, Le (P c)}
    (rx0 : forall a b : C, hom a b -> P b -> P a) (HP : IsIndexedPreorder P rx0).

  Local Notation rx := (rx0 _ _).

  Local Instance ipf_preorder_fibre (c : C) : IsPreOrder (P c) := ipo_preorder HP c.

  Definition ipf_trans {c : C} {x y w : P c} : x ≤ y -> y ≤ w -> x ≤ w
    := fun h k => transitivity h k.

  Lemma ipf_rx_path {a b : C} {f g : hom a b} (e : f = g) (x : P b) : rx f x ≤ rx g x.
  Proof. destruct e. reflexivity. Qed.

  (** * 1. The total category and its projection *)

  Definition ipf_ob : Type := {c : C & P c}.

  Definition ipf_hom (s d : ipf_ob) : Type := {f : hom s.1 d.1 & s.2 ≤ rx f d.2}.

  Definition ipf_mor {s d : ipf_ob} (f : hom s.1 d.1) (h : s.2 ≤ rx f d.2) : ipf_hom s d
    := exist (fun f => s.2 ≤ rx f d.2) f h.

  Definition ipf_id (s : ipf_ob) : ipf_hom s s := ipf_mor (cat_id s.1) (ipo_le_id HP s.2).

  Definition ipf_comp {s d e : ipf_ob} (m : ipf_hom s d) (n : ipf_hom d e) : ipf_hom s e
    := ipf_mor (cat_comp m.1 n.1)
         (ipf_trans m.2 (ipf_trans (ipo_mono HP m.1 n.2) (ipo_le_comp HP m.1 n.1 e.2))).

  Lemma path_ipf_hom {s d : ipf_ob} (m n : ipf_hom s d) : m.1 = n.1 -> m = n.
  Proof. exact (path_sigma_hprop m n). Qed.

  Definition ipf_total : PreCategory.
  Proof.
    refine {| cat_ob := ipf_ob ; cat_hom := ipf_hom ;
              cat_idm := ipf_id ; cat_compm := fun _ _ _ => ipf_comp |}.
    snapply Build_IsPreCategory.
    - intros s d. exact _.
    - intros s d m. apply path_ipf_hom. exact (id_left m.1).
    - intros s d m. apply path_ipf_hom. exact (id_right m.1).
    - intros s d e t m1 m2 m3. apply path_ipf_hom. exact (assoc m1.1 m2.1 m3.1).
  Defined. (* data: its value is computed with *)

  Definition ipf_proj : Functor ipf_total C.
  Proof.
    snapply (Build_Functor ipf_total C pr1 (fun _ _ m => m.1)); intros; reflexivity.
  Defined. (* data: its value is computed with *)

  Lemma ipf_fibred_preorder : IsFibredPreorder ipf_proj.
  Proof.
    intros s d u. apply hprop_allpath. intros [m r] [n r'].
    apply path_sigma_hprop. apply path_ipf_hom. exact (r @ r'^).
  Qed.

  (** * 2. The cleaving *)

  Lemma ipf_lift_cart {a : C} {d : ipf_ob} (f : hom a d.1)
    : IsCartesian ipf_proj (e₁ := (a; rx f d.2)) (e₂ := d) (ipf_mor (s := (a; rx f d.2)) f (reflexivity _)).
  Proof.
    snapply build_iscartesian.
    - intros s g h q. cbn in q.
      exists (ipf_mor h (ipf_trans g.2
        (ipf_trans (ipf_rx_path q d.2) (ipo_comp_le HP h f d.2)))).
      split; [reflexivity | apply path_ipf_hom; exact q^].
    - intros s k k' e _. exact (path_ipf_hom k k' e).
  Qed.

  (** A morphism [(f, x ≤ f^*y)] with [f^*y ≤ x] is cartesian. *)
  Lemma ipf_cart_of_le {s d : ipf_ob} (m : ipf_hom s d) (h : rx m.1 d.2 ≤ s.2)
    : IsCartesian ipf_proj m.
  Proof.
    snapply build_iscartesian.
    - intros w g k q. cbn in q.
      exists (ipf_mor k (ipf_trans g.2 (ipf_trans (ipf_rx_path q d.2)
        (ipf_trans (ipo_comp_le HP k m.1 d.2) (ipo_mono HP k h))))).
      split; [reflexivity | apply path_ipf_hom; exact q^].
    - intros w k k' e _. exact (path_ipf_hom k k' e).
  Qed.

  Definition ipf_cleaving : Cleaving ipf_proj
    := fun d a f => Build_CartesianLift _ _ ipf_proj d a f (a; rx f d.2) idpath
         (ipf_mor (s := (a; rx f d.2)) f (reflexivity _)) (id_left f)^ (ipf_lift_cart f).

  (** * 3. The fibres and their reindexing *)

  Local Notation F := (FibreOver ipf_proj).

  Definition ipf_val {a : C} (x : F a) : P a := transport P x.2 x.1.2.

  Definition ipf_mk {a : C} (v : P a) : F a := ((a; v); idpath).

  Lemma ipf_le_iff {a : C} (x y : F a) : x ≤ y <-> ipf_val x ≤ ipf_val y.
  Proof.
    destruct x as [[a' x] q], y as [[b' y] r]. cbn in q, r. destruct r, q. cbn. split.
    - intros K. strip_truncations. destruct K as [[g Hg] pg]. cbn in pg.
      refine (ipf_trans Hg (ipf_trans (ipf_rx_path pg y) _)).
      refine (ipf_trans (ipf_rx_path (id_left _) y) _).
      refine (ipf_trans (ipf_rx_path (id_left _) y) _).
      exact (ipo_id_le HP y).
    - intros K. apply tr. exists (ipf_mor (s := (a'; x)) (d := (a'; y)) (cat_id a') (ipf_trans K (ipo_le_id HP y))). cbn.
      exact (id_left _ @ id_left _)^.
  Qed.

  Lemma ipf_val_rx_le {a b : C} (u : hom a b) (y : F b)
    : ipf_val (fpo_rx ipf_cleaving u y) ≤ rx u (ipf_val y).
  Proof. destruct y as [[b' y] q]. destruct q. exact (ipf_rx_path (id_right u) y). Qed.

  Lemma ipf_rx_le_val {a b : C} (u : hom a b) (y : F b)
    : rx u (ipf_val y) ≤ ipf_val (fpo_rx ipf_cleaving u y).
  Proof. destruct y as [[b' y] q]. destruct q. exact (ipf_rx_path (id_right u)^ y). Qed.

  (** * 4. First-order hyperdoctrines give first-order fibrations *)

  Section FirstOrder.

    Context (BP : forall a b : C, BinProduct a b)
      `{forall c, Meet (P c), forall c, Join (P c), forall c, Top (P c), forall c, Bot (P c)}
      (imp0 : forall c : C, P c -> P c -> P c)
      (ex0 all0 : forall a b : C, P (hd_prod BP a b) -> P a)
      (eq0 : forall a b : C, P (hd_prod BP a b) -> P (hd_prod BP (hd_prod BP a b) b))
      (D : IsFoHyperdoctrine BP P rx0 imp0 ex0 all0 eq0).

    Local Notation imp := (imp0 _).
    Local Notation ex := (ex0 _ _).
    Local Notation all := (all0 _ _).
    Local Notation eq := (eq0 _ _).

    Definition ipf_top (a : C) : F a := ipf_mk ⊤.
    Definition ipf_bot (a : C) : F a := ipf_mk ⊥.
    Definition ipf_meet {a : C} (x y : F a) : F a := ipf_mk (ipf_val x ⊓ ipf_val y).
    Definition ipf_join {a : C} (x y : F a) : F a := ipf_mk (ipf_val x ⊔ ipf_val y).
    Definition ipf_imp {a : C} (x y : F a) : F a := ipf_mk (imp (ipf_val x) (ipf_val y)).
    Definition ipf_ex {a b : C} (x : F (hd_prod BP a b)) : F a := ipf_mk (ex (ipf_val x)).
    Definition ipf_all {a b : C} (x : F (hd_prod BP a b)) : F a := ipf_mk (all (ipf_val x)).
    Definition ipf_eq {a b : C} (x : F (hd_prod BP a b)) : F (hd_prod BP (hd_prod BP a b) b)
      := ipf_mk (eq (ipf_val x)).

    Local Instance ipf_top_op (a : C) : Top (F a) := ipf_top a.
    Local Instance ipf_bot_op (a : C) : Bot (F a) := ipf_bot a.
    Local Instance ipf_meet_op (a : C) : Meet (F a) := @ipf_meet a.
    Local Instance ipf_join_op (a : C) : Join (F a) := @ipf_join a.
    Local Instance ipf_heyting_fibre (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

    (** [x ≤ f^* y] in the fibres is [x ≤ f^* y] in [P]. *)
    Lemma ipf_le_rx_iff {a b : C} (u : hom a b) (x : F a) (y : F b)
      : x ≤ fpo_rx ipf_cleaving u y <-> ipf_val x ≤ rx u (ipf_val y).
    Proof.
      split.
      - intros K. exact (ipf_trans (fst (ipf_le_iff _ _) K) (ipf_val_rx_le u y)).
      - intros K. exact (snd (ipf_le_iff _ _) (ipf_trans K (ipf_rx_le_val u y))).
    Qed.

    Lemma ipf_rx_le_iff {a b : C} (u : hom a b) (x : F b) (y : F a)
      : fpo_rx ipf_cleaving u x ≤ y <-> rx u (ipf_val x) ≤ ipf_val y.
    Proof.
      split.
      - intros K. exact (ipf_trans (ipf_rx_le_val u x) (fst (ipf_le_iff _ _) K)).
      - intros K. exact (snd (ipf_le_iff _ _) (ipf_trans (ipf_val_rx_le u x) K)).
    Qed.

    Local Ltac ipf_simp :=
      repeat first [ apply (snd (ipf_le_rx_iff _ _ _)) | apply (snd (ipf_rx_le_iff _ _ _))
                   | apply (snd (ipf_le_iff _ _)) ].

    Lemma ipf_heyting (c : C) : IsHeytingPreorder (F c) (@ipf_imp c).
    Proof.
      split; [exact _ | ..]; intros; ipf_simp; cbn.
      - exact (hpo_top (imp := imp0 _) _).
      - exact (hpo_meet_l (imp := imp0 _) _ _).
      - exact (hpo_meet_r (imp := imp0 _) _ _).
      - apply hpo_meet_intro; apply (fst (ipf_le_iff _ _)); assumption.
      - exact (hpo_bot (imp := imp0 _) _).
      - exact (hpo_join_l (imp := imp0 _) _ _).
      - exact (hpo_join_r (imp := imp0 _) _ _).
      - apply hpo_join_elim; apply (fst (ipf_le_iff _ _)); assumption.
      - apply hpo_imp_intro. exact (fst (ipf_le_iff _ _) X).
      - exact (hpo_imp_elim (imp := imp0 _) _ _).
    Qed.

    Theorem ipf_hyperdoctrine
      : IsFoHyperdoctrine BP F (@fpo_rx _ _ _ ipf_cleaving) (@ipf_imp) (@ipf_ex) (@ipf_all)
          (@ipf_eq).
    Proof.
      split.
      - exact (fpo_indexed ipf_cleaving).
      - exact ipf_heyting.
      - intros a b f. apply (snd (ipf_le_rx_iff _ _ _)). exact (hd_rx_top D f).
      - intros a b f x y. apply (snd (ipf_le_rx_iff _ _ _)). cbn.
        exact (ipf_trans (hpo_meet_mono (imp := imp0 _) (ipf_val_rx_le f x) (ipf_val_rx_le f y))
                 (hd_rx_meet D f _ _)).
      - intros a b f. apply (snd (ipf_rx_le_iff _ _ _)). exact (hd_rx_bot D f).
      - intros a b f x y. apply (snd (ipf_rx_le_iff _ _ _)). cbn.
        exact (ipf_trans (hd_rx_join D f _ _)
                 (hpo_join_mono (imp := imp0 _) (ipf_rx_le_val f x) (ipf_rx_le_val f y))).
      - intros a b f x y. apply (snd (ipf_le_rx_iff _ _ _)). cbn.
        exact (ipf_trans (hpo_imp_mono (imp := imp0 _) (ipf_rx_le_val f x) (ipf_val_rx_le f y))
                 (hd_rx_imp D f _ _)).
      - intros a b x y.
        exact (iff_compose (ipf_le_iff (ipf_ex x) y) (iff_compose
                 (hd_ex_adj D (ipf_val x) (ipf_val y)) (iff_inverse (ipf_le_rx_iff _ x y)))).
      - intros a b x y.
        exact (iff_compose (ipf_le_iff y (ipf_all x)) (iff_compose
                 (hd_all_adj D (ipf_val x) (ipf_val y)) (iff_inverse (ipf_rx_le_iff _ y x)))).
      - intros a b x y.
        exact (iff_compose (ipf_le_iff (ipf_eq x) y) (iff_compose
                 (hd_eq_adj D (ipf_val x) (ipf_val y)) (iff_inverse (ipf_le_rx_iff _ x y)))).
      - intros c a b s x. apply (snd (ipf_rx_le_iff _ _ _)). cbn.
        exact (ipf_trans (hd_ex_bc D s _) (hd_ex_mono D (ipf_rx_le_val _ x))).
      - intros c a b s x. apply (snd (ipf_le_rx_iff _ _ _)). cbn.
        exact (ipf_trans (hd_all_mono D (ipf_val_rx_le _ x)) (hd_all_bc D s _)).
      - intros c a b s x. apply (snd (ipf_rx_le_iff _ _ _)). cbn.
        exact (ipf_trans (hd_eq_bc D s _) (hd_eq_mono D (ipf_rx_le_val _ x))).
    Qed.

    Theorem ipf_first_order {z : C} (Hz : IsTerminal z)
      : IsFirstOrderFibration ipf_cleaving BP z ipf_top (@ipf_meet) ipf_bot (@ipf_join)
          (@ipf_imp) (@ipf_eq) (@ipf_ex) (@ipf_all).
    Proof.
      exact (fo_fibration_of_hyperdoctrine ipf_cleaving BP z _ _ _ _ _ _ _ _
               ipf_fibred_preorder Hz ipf_hyperdoctrine).
    Qed.

  End FirstOrder.

End Total.

(** * 5. Examples *)

Section Powerset.

  Context `{Funext}.

  (** The powerset hyperdoctrine on sets as a first-order fibration
      over sets: a predicate over [X] is an object [(X, U)] of the
      total category. *)
  Local Notation PI := (hd_indexed pow_hyperdoctrine).

  Theorem pow_first_order
    : IsFirstOrderFibration (ipf_cleaving _ PI) binproducts_hset unit_hset
        (ipf_top _ PI (H2 := fun _ => _)) (@ipf_meet _ _ _ _ PI (fun _ => _))
        (ipf_bot _ PI (H3 := fun _ => _)) (@ipf_join _ _ _ _ PI (fun _ => _))
        (@ipf_imp _ _ _ _ PI (fun X => pow_imp)) (@ipf_eq _ _ _ _ PI binproducts_hset (@pow_eq))
        (@ipf_ex _ _ _ _ PI binproducts_hset (@pow_ex)) (@ipf_all _ _ _ _ PI binproducts_hset (@pow_all _)).
  Proof. exact (ipf_first_order _ PI _ _ _ _ _ pow_hyperdoctrine isterminal_unit). Qed.

  (** The existential quantifier of a predicate [(X × Y, U)] is
      [(X, ∃ U)], and reindexing [(Y, V)] along [f] is the preimage. *)
  Example pow_total_ex {X Y : HSet} (U : X * Y -> HProp)
    : ipf_val _ PI (@ipf_ex _ _ _ _ PI binproducts_hset (@pow_ex) X Y (ipf_mk _ PI U))
      = pow_ex U
    := idpath.

  Example pow_total_rx {X Y : HSet} (f : X -> Y) (V : Y -> HProp) (x : X)
    : ipf_val _ PI (fpo_rx (ipf_cleaving _ PI) (b := Y) f (ipf_mk _ PI V)) x = V (f x)
    := idpath.

End Powerset.
