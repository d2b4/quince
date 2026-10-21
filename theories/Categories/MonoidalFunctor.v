(** Monoidal functors. A lax monoidal structure on [F : C -> D] between
    monoidal precategories has comparison maps [μ : F x ⊗ F y -> F (x ⊗ y)]
    and [ε : I -> F I], natural in both whiskerings, commuting with the
    associators and the unitors. It is strong when the comparison maps
    are isomorphisms. The identity functor is strong monoidal with
    identity comparisons, and the composite of lax (strong) monoidal
    functors is lax (strong), with comparisons [μ_G · G μ_F] and
    [ε_G · G ε_F].

    Translated from UniMath CategoryTheory.Monoidal.Functors
    ([preserves_tensordata], [preserves_unit],
    [preserves_tensor_nat_left], [preserves_tensor_nat_right],
    [preserves_associativity], [preserves_leftunitality],
    [preserves_rightunitality], [fmonoidal_lax], [fmonoidal],
    [identity_fmonoidal], [comp_fmonoidal_lax], [comp_fmonoidal]; the
    module names no author) into the Coq-HoTT foundation; records in
    place of sigma types, the composite laws by rewriting composites
    into right-nested words.

    Contents:
    1. Lax and strong monoidal functors
    2. Rewriting inside right-nested composites
    3. The identity
    4. Composites

    Layer: Categories.
    Dependencies: Category, Iso, Functor, FullyFaithful, Monoidal;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Functor FullyFaithful Monoidal.

(** * 1. Lax and strong monoidal functors *)

Record LaxMonoidal {C D : PreCategory} (M : Monoidal C) (N : Monoidal D) (F : Functor C D) := {
  lax_tensor : forall x y : C, hom (tensor N (F x) (F y)) (F (tensor M x y)) ;
  lax_unit : hom (mon_unit N) (F (mon_unit M)) ;
  lax_nat_l : forall (x : C) {y1 y2 : C} (g : hom y1 y2),
    cat_comp (lwhisker N (F x) (fmor F g)) (lax_tensor x y2)
    = cat_comp (lax_tensor x y1) (fmor F (lwhisker M x g)) ;
  lax_nat_r : forall {x1 x2 : C} (y : C) (f : hom x1 x2),
    cat_comp (rwhisker N (F y) (fmor F f)) (lax_tensor x2 y)
    = cat_comp (lax_tensor x1 y) (fmor F (rwhisker M y f)) ;
  lax_assoc : forall x y z : C,
    cat_comp (rwhisker N (F z) (lax_tensor x y))
      (cat_comp (lax_tensor (tensor M x y) z) (fmor F (associator M x y z)))
    = cat_comp (associator N (F x) (F y) (F z))
        (cat_comp (lwhisker N (F x) (lax_tensor y z)) (lax_tensor x (tensor M y z))) ;
  lax_lunit : forall x : C,
    cat_comp (rwhisker N (F x) lax_unit)
      (cat_comp (lax_tensor (mon_unit M) x) (fmor F (lunitor M x)))
    = lunitor N (F x) ;
  lax_runit : forall x : C,
    cat_comp (lwhisker N (F x) lax_unit)
      (cat_comp (lax_tensor x (mon_unit M)) (fmor F (runitor M x)))
    = runitor N (F x) }.

Arguments lax_tensor {C D M N F} L x y : rename.
Arguments lax_unit {C D M N F} L : rename.
Arguments lax_nat_l {C D M N F} L x {y1 y2} g : rename.
Arguments lax_nat_r {C D M N F} L {x1 x2} y f : rename.
Arguments lax_assoc {C D M N F} L x y z : rename.
Arguments lax_lunit {C D M N F} L x : rename.
Arguments lax_runit {C D M N F} L x : rename.

Record StrongMonoidal {C D : PreCategory} (M : Monoidal C) (N : Monoidal D) (F : Functor C D) := {
  strong_lax :> LaxMonoidal M N F ;
  strong_tensor_iso : forall x y : C, IsIso (lax_tensor strong_lax x y) ;
  strong_unit_iso : IsIso (lax_unit strong_lax) }.

Arguments strong_lax {C D M N F} S : rename.
Arguments strong_tensor_iso {C D M N F} S x y : rename.
Arguments strong_unit_iso {C D M N F} S : rename.

(** * 2. Rewriting inside right-nested composites *)

Lemma comp_pc {C : PreCategory} {a b c d e : C} {f : hom a b} {g : hom b c}
  {f' : hom a d} {g' : hom d c} (p : cat_comp f g = cat_comp f' g') (k : hom c e)
  : cat_comp f (cat_comp g k) = cat_comp f' (cat_comp g' k).
Proof. exact (assoc _ _ _ @ ap (fun w => cat_comp w k) p @ assoc' _ _ _). Qed.

Lemma comp_pc3 {C : PreCategory} {a b c d b' c' e : C} {f : hom a b} {g : hom b c} {h : hom c d}
  {f' : hom a b'} {g' : hom b' c'} {h' : hom c' d}
  (p : cat_comp f (cat_comp g h) = cat_comp f' (cat_comp g' h')) (k : hom d e)
  : cat_comp f (cat_comp g (cat_comp h k)) = cat_comp f' (cat_comp g' (cat_comp h' k)).
Proof.
  refine (ap (cat_comp f) (assoc _ _ _) @ assoc _ _ _ @ ap (fun w => cat_comp w k) p @ _).
  exact (assoc' _ _ _ @ ap (cat_comp f') (assoc' _ _ _)).
Qed.

(** * 3. The identity *)

Section Identity.

  Context {C : PreCategory} (M : Monoidal C).

  Definition identity_lax_monoidal : LaxMonoidal M M (functor_identity C).
  Proof.
    srefine (Build_LaxMonoidal C C M M (functor_identity C)
                (fun x y => cat_id (tensor M x y)) (cat_id (mon_unit M)) _ _ _ _ _).
    - intros x y1 y2 g. exact (id_right _ @ (id_left _)^).
    - intros x1 x2 y f. exact (id_right _ @ (id_left _)^).
    - intros x y z. cbn. rewrite (rwhisker_id M), (lwhisker_id M), !id_left, !id_right.
      reflexivity.
    - intro x. cbn. rewrite (rwhisker_id M), !id_left. reflexivity.
    - intro x. cbn. rewrite (lwhisker_id M), !id_left. reflexivity.
  Defined. (* data: its value is computed with *)

  Definition identity_strong_monoidal : StrongMonoidal M M (functor_identity C)
    := Build_StrongMonoidal C C M M (functor_identity C) identity_lax_monoidal
         (fun x y => iso_is_iso (iso_id (tensor M x y))) (iso_is_iso (iso_id (mon_unit M))).

  Example identity_lax_tensor (x y : C)
    : lax_tensor identity_lax_monoidal x y = cat_id (tensor M x y) := idpath.

End Identity.

(** * 4. Composites *)

Section Composite.

  Context {C D E : PreCategory} {M : Monoidal C} {N : Monoidal D} {O : Monoidal E}
    {F : Functor C D} {G : Functor D E} (LF : LaxMonoidal M N F) (LG : LaxMonoidal N O G).

  Definition comp_lax_tensor (x y : C)
    : hom (tensor O (G (F x)) (G (F y))) (G (F (tensor M x y)))
    := cat_comp (lax_tensor LG (F x) (F y)) (fmor G (lax_tensor LF x y)).

  Definition comp_lax_unit : hom (mon_unit O) (G (F (mon_unit M)))
    := cat_comp (lax_unit LG) (fmor G (lax_unit LF)).

  Example comp_lax_unit_unfold : comp_lax_unit = cat_comp (lax_unit LG) (fmor G (lax_unit LF))
    := idpath.

  Lemma under_G {a b c d : D} {f : hom a b} {g : hom b c} {f' : hom a d} {g' : hom d c}
    (p : cat_comp f g = cat_comp f' g')
    : cat_comp (fmor G f) (fmor G g) = cat_comp (fmor G f') (fmor G g').
  Proof. exact ((fmor_comp G _ _)^ @ ap (fmor G) p @ fmor_comp G _ _). Qed.

  Definition comp_lax_monoidal : LaxMonoidal M O (functor_compose F G).
  Proof.
    snrefine (Build_LaxMonoidal C E M O (functor_compose F G) comp_lax_tensor comp_lax_unit
                _ _ _ _ _); unfold comp_lax_tensor, comp_lax_unit; cbn.
    - intros x y1 y2 g. rewrite !assoc', (comp_pc (lax_nat_l LG (F x) (fmor F g))).
      exact (ap (cat_comp _) (under_G (lax_nat_l LF x g))).
    - intros x1 x2 y f. rewrite !assoc', (comp_pc (lax_nat_r LG (F y) (fmor F f))).
      exact (ap (cat_comp _) (under_G (lax_nat_r LF y f))).
    - intros x y z.
      rewrite (rwhisker_comp O), (lwhisker_comp O), !assoc'.
      rewrite (comp_pc (lax_nat_r LG (F z) (lax_tensor LF x y))).
      assert (e : cat_comp (fmor G (rwhisker N (F z) (lax_tensor LF x y)))
                    (cat_comp (fmor G (lax_tensor LF (tensor M x y) z))
                       (fmor G (fmor F (associator M x y z))))
                  = cat_comp (fmor G (associator N (F x) (F y) (F z)))
                      (cat_comp (fmor G (lwhisker N (F x) (lax_tensor LF y z)))
                         (fmor G (lax_tensor LF x (tensor M y z))))).
      { rewrite <- !(fmor_comp G). exact (ap (fmor G) (lax_assoc LF x y z)). }
      rewrite e, (comp_pc3 (lax_assoc LG (F x) (F y) (F z))).
      rewrite <- (comp_pc (lax_nat_l LG (F x) (lax_tensor LF y z))).
      reflexivity.
    - intro x. rewrite (rwhisker_comp O), !assoc'.
      rewrite (comp_pc (lax_nat_r LG (F x) (lax_unit LF))).
      assert (e : cat_comp (fmor G (rwhisker N (F x) (lax_unit LF)))
                    (cat_comp (fmor G (lax_tensor LF (mon_unit M) x)) (fmor G (fmor F (lunitor M x))))
                  = fmor G (lunitor N (F x))).
      { rewrite <- !(fmor_comp G). exact (ap (fmor G) (lax_lunit LF x)). }
      rewrite e. exact (lax_lunit LG (F x)).
    - intro x. rewrite (lwhisker_comp O), !assoc'.
      rewrite (comp_pc (lax_nat_l LG (F x) (lax_unit LF))).
      assert (e : cat_comp (fmor G (lwhisker N (F x) (lax_unit LF)))
                    (cat_comp (fmor G (lax_tensor LF x (mon_unit M))) (fmor G (fmor F (runitor M x))))
                  = fmor G (runitor N (F x))).
      { rewrite <- !(fmor_comp G). exact (ap (fmor G) (lax_runit LF x)). }
      rewrite e. exact (lax_runit LG (F x)).
  Defined. (* data: its value is computed with *)

  Example comp_lax_monoidal_tensor (x y : C)
    : lax_tensor comp_lax_monoidal x y
      = cat_comp (lax_tensor LG (F x) (F y)) (fmor G (lax_tensor LF x y)) := idpath.

End Composite.

Definition comp_strong_monoidal {C D E : PreCategory} {M : Monoidal C} {N : Monoidal D}
  {O : Monoidal E} {F : Functor C D} {G : Functor D E}
  (SF : StrongMonoidal M N F) (SG : StrongMonoidal N O G)
  : StrongMonoidal M O (functor_compose F G)
  := Build_StrongMonoidal C E M O (functor_compose F G) (comp_lax_monoidal SF SG)
       (fun x y => iso_is_iso (iso_comp (Build_Iso _ _ _ _ (strong_tensor_iso SG (F x) (F y)))
                                 (functor_on_iso G (Build_Iso _ _ _ _ (strong_tensor_iso SF x y)))))
       (iso_is_iso (iso_comp (Build_Iso _ _ _ _ (strong_unit_iso SG))
                      (functor_on_iso G (Build_Iso _ _ _ _ (strong_unit_iso SF))))).
