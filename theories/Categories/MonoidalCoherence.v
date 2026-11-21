(** Derived coherence laws of a monoidal precategory. Whiskering with
    the unit is faithful, since the unitors are natural isomorphisms.
    The two triangles not among the axioms hold:
    [α_{I,x,y} · λ_{x⊗y} = λ_x ⊗ y], by comparing two ways round the
    pentagon at [(I, I, x, y)] after whiskering with [I], and
    [α_{x,y,I} · (x ⊗ ρ_y) = ρ_{x⊗y}], by the pentagon at [(x, y, I, I)].
    Naturality gives [λ_{I⊗I} = I ⊗ λ_I], and with the triangles Kelly's
    theorem [λ_I = ρ_I] follows, and so the same of the inverses. The
    triangles and the pentagon also hold for the inverse morphisms. So
    every monoidal structure is skew-monoidal on the same data
    ([monoidal_skew]; added, moved here from [SkewMonoidal] when
    [Monoidal] came to share its data, 2026-10-21).

    Translated from UniMath CategoryTheory.Monoidal.Categories
    ([leftwhiskering_faithful], [rightwhiskering_faithful],
    [right_whisker_with_lunitor], [left_whisker_with_runitor],
    [lunitor_preserves_leftwhiskering_with_unit],
    [unitors_coincide_on_unit], [unitorsinv_coincide_on_unit],
    [monoidal_triangle_identity_inv], [monoidal_triangle_identity'_inv],
    [monoidal_pentagon_identity_inv]; sections 3, 4 and 6, with
    [monoidal_triangle_identity_inv] and [monoidal_pentagon_identity_inv]
    from section 1; the module names no author) into
    the Coq-HoTT foundation; reproved by cancelling isomorphisms in
    right-nested composites, the second triangle directly rather than in
    the swapped monoidal structure.

    Contents:
    1. Cancellation and faithfulness
    2. The derived triangles
    3. The unitors agree at the unit
    4. Inverse laws
    5. A monoidal structure is skew-monoidal

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monoidal.Categories,
    sections 1, 3, 4 and 6; commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94;
    2048 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category SkewMonoidal Monoidal.

(** * 1. Cancellation and faithfulness *)

Section Cancel.

  Context {C : PreCategory}.

  Lemma cancel_iso_l {a b c : C} (s : hom a b) (s' : hom b a) (e : cat_comp s' s = cat_id b)
    {f g : hom b c} : cat_comp s f = cat_comp s g -> f = g.
  Proof.
    intro p. refine ((id_left f)^ @ ap (fun w => cat_comp w f) e^ @ assoc' _ _ _ @ _).
    exact (ap (cat_comp s') p @ assoc _ _ _ @ ap (fun w => cat_comp w g) e @ id_left g).
  Qed.

  Lemma cancel_iso_r {a b c : C} (s : hom b c) (s' : hom c b) (e : cat_comp s s' = cat_id b)
    {f g : hom a b} : cat_comp f s = cat_comp g s -> f = g.
  Proof.
    intro p. refine ((id_right f)^ @ ap (cat_comp f) e^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w s') p @ assoc' _ _ _ @ ap (cat_comp g) e @ id_right g).
  Qed.

  Lemma sect_pc {a b c : C} {s : hom a b} {s' : hom b a} (e : cat_comp s s' = cat_id a)
    (k : hom a c) : cat_comp s (cat_comp s' k) = k.
  Proof. exact (assoc _ _ _ @ ap (fun w => cat_comp w k) e @ id_left k). Qed.

  Lemma pc21 {a b c d : C} {f : hom a b} {g : hom b c} {h : hom a c}
    (p : cat_comp f g = h) (k : hom c d) : cat_comp f (cat_comp g k) = cat_comp h k.
  Proof. exact (assoc _ _ _ @ ap (fun w => cat_comp w k) p). Qed.

  Lemma pc32 {a b c d b' e : C} {f : hom a b} {g : hom b c} {h : hom c d}
    {f' : hom a b'} {g' : hom b' d} (p : cat_comp f (cat_comp g h) = cat_comp f' g') (k : hom d e)
    : cat_comp f (cat_comp g (cat_comp h k)) = cat_comp f' (cat_comp g' k).
  Proof.
    refine (ap (cat_comp f) (assoc _ _ _) @ assoc _ _ _ @ ap (fun w => cat_comp w k) p @ _).
    exact (assoc' _ _ _).
  Qed.

End Cancel.

Section Coherence.

  Context {C : PreCategory} (M : Monoidal C).

  Local Notation I := (mon_unit M).

  Lemma lwhisker_sect (x : C) {y y' : C} {f : hom y y'} {f' : hom y' y}
    (e : cat_comp f f' = cat_id y) : cat_comp (lwhisker M x f) (lwhisker M x f') = cat_id _.
  Proof. exact ((lwhisker_comp M x f f')^ @ ap (lwhisker M x) e @ lwhisker_id M x y). Qed.

  Lemma rwhisker_sect {x x' : C} (y : C) {f : hom x x'} {f' : hom x' x}
    (e : cat_comp f f' = cat_id x) : cat_comp (rwhisker M y f) (rwhisker M y f') = cat_id _.
  Proof. exact ((rwhisker_comp M y f f')^ @ ap (rwhisker M y) e @ rwhisker_id M x y). Qed.

  Lemma lwhisker_unit_faithful {x y : C} (f g : hom x y)
    : lwhisker M I f = lwhisker M I g -> f = g.
  Proof.
    intro p. apply (cancel_iso_l (lunitor M x) (lunitor_inv M x) (lunitor_retr M x)).
    exact ((lunitor_nat M f)^ @ ap (fun w => cat_comp w _) p @ lunitor_nat M g).
  Qed.

  Lemma rwhisker_unit_faithful {x y : C} (f g : hom x y)
    : rwhisker M I f = rwhisker M I g -> f = g.
  Proof.
    intro p. apply (cancel_iso_l (runitor M x) (runitor_inv M x) (runitor_retr M x)).
    exact ((runitor_nat M f)^ @ ap (fun w => cat_comp w _) p @ runitor_nat M g).
  Qed.

  (** * 2. The derived triangles *)

  Theorem triangle_lunitor (x y : C)
    : cat_comp (associator M I x y) (lunitor M (tensor M x y)) = rwhisker M y (lunitor M x).
  Proof.
    apply lwhisker_unit_faithful.
    apply (cancel_iso_l _ _ (associator_retr M I (tensor M I x) y)).
    apply (cancel_iso_l _ _ (rwhisker_sect y (associator_retr M I I x))).
    rewrite ?assoc'.
    rewrite (lwhisker_comp M I (associator M I x y) (lunitor M (tensor M x y))).
    pose proof (pentagon M I I x y) as P. rewrite assoc' in P.
    rewrite (pc32 P), (triangle M I (tensor M x y)), (associator_nat_r M x y (runitor M I)).
    rewrite (associator_nat_lr M I y (lunitor M x)).
    rewrite (pc21 ((rwhisker_comp M y _ _)^ @ ap (rwhisker M y) (triangle M I x))).
    reflexivity.
  Qed.

  Theorem triangle_runitor (x y : C)
    : cat_comp (associator M x y I) (lwhisker M x (runitor M y)) = runitor M (tensor M x y).
  Proof.
    apply rwhisker_unit_faithful.
    apply (cancel_iso_r _ _ (associator_sect M x y I)).
    rewrite (rwhisker_comp M I (associator M x y I) (lwhisker M x (runitor M y))), assoc'.
    rewrite <- (associator_nat_lr M x I (runitor M y)), <- (triangle M y I).
    rewrite (lwhisker_comp M x (associator M y I I) (lwhisker M y (lunitor M I))).
    rewrite <- (triangle M (tensor M x y) I), assoc'.
    rewrite <- (associator_nat_l M x y (lunitor M I)).
    pose proof (pentagon M x y I I) as P. rewrite assoc' in P.
    rewrite <- (pc32 P). reflexivity.
  Qed.

  (** * 3. The unitors agree at the unit *)

  Lemma lunitor_unit_tensor : lunitor M (tensor M I I) = lwhisker M I (lunitor M I).
  Proof.
    apply (cancel_iso_r _ _ (lunitor_sect M I)). exact (lunitor_nat M (lunitor M I))^.
  Qed.

  Theorem unitors_coincide : lunitor M I = runitor M I.
  Proof.
    apply rwhisker_unit_faithful.
    refine ((triangle_lunitor I I)^ @ _ @ triangle M I I).
    exact (ap (cat_comp _) lunitor_unit_tensor).
  Qed.

  Corollary unitors_inv_coincide : lunitor_inv M I = runitor_inv M I.
  Proof.
    refine ((id_right _)^ @ ap (cat_comp _) (runitor_sect M I)^ @ _).
    refine (ap (fun w => cat_comp _ (cat_comp w _)) unitors_coincide^ @ _).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (lunitor_retr M I) @ id_left _).
  Qed.

  (** * 4. Inverse laws *)

  Theorem triangle_inv (x y : C)
    : cat_comp (lwhisker M x (lunitor_inv M y)) (associator_inv M x I y)
      = rwhisker M y (runitor_inv M x).
  Proof.
    apply (cancel_iso_r _ _ (rwhisker_sect y (runitor_sect M x))).
    rewrite (rwhisker_sect y (runitor_retr M x)), <- (triangle M x y), assoc'.
    rewrite (sect_pc (associator_retr M x I y)).
    exact (lwhisker_sect x (lunitor_retr M y)).
  Qed.

  Theorem triangle_lunitor_inv (x y : C)
    : cat_comp (lunitor_inv M (tensor M x y)) (associator_inv M I x y)
      = rwhisker M y (lunitor_inv M x).
  Proof.
    apply (cancel_iso_r _ _ (rwhisker_sect y (lunitor_sect M x))).
    rewrite (rwhisker_sect y (lunitor_retr M x)), <- (triangle_lunitor x y), assoc'.
    rewrite (sect_pc (associator_retr M I x y)).
    exact (lunitor_retr M _).
  Qed.

  Theorem pentagon_inv (w x y z : C)
    : cat_comp (associator_inv M w x (tensor M y z)) (associator_inv M (tensor M w x) y z)
      = cat_comp (lwhisker M w (associator_inv M x y z))
          (cat_comp (associator_inv M w (tensor M x y) z) (rwhisker M z (associator_inv M w x y))).
  Proof.
    srefine (cancel_iso_l (cat_comp (associator M (tensor M w x) y z) (associator M w x (tensor M y z)))
                (cat_comp (associator_inv M w x (tensor M y z)) (associator_inv M (tensor M w x) y z))
                _ _).
    - rewrite ?assoc', (sect_pc (associator_retr M _ _ _)). exact (associator_retr M _ _ _).
    - rewrite ?assoc', (sect_pc (associator_sect M _ _ _)), (associator_sect M _ _ _).
      pose proof (pentagon M w x y z) as P. rewrite assoc' in P.
      rewrite <- (pc32 P).
      rewrite (sect_pc (lwhisker_sect w (associator_sect M x y z))).
      rewrite (sect_pc (associator_sect M _ _ _)).
      exact (rwhisker_sect z (associator_sect M w x y))^.
  Qed.

End Coherence.

(** * 5. A monoidal structure is skew-monoidal *)

Section FromMonoidal.

  Context {C : PreCategory} (M : Monoidal C).

  Local Notation I := (mon_unit M).

  Lemma monoidal_runitor_lunitor
    : cat_comp (runitor_inv M I) (lunitor M I) = cat_id I.
  Proof. exact (ap (cat_comp _) (unitors_coincide M) @ runitor_retr M I). Qed.

  Lemma monoidal_skew_triangle (x y : C)
    : cat_comp (cat_comp (rwhisker M y (runitor_inv M x)) (associator M x I y))
        (lwhisker M x (lunitor M y))
      = cat_id (tensor M x y).
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp _) (triangle M x y) @ _).
    exact ((rwhisker_comp M y _ _)^ @ ap (rwhisker M y) (runitor_retr M x) @ rwhisker_id M x y).
  Qed.

  Lemma monoidal_runitor_associator (x y : C)
    : cat_comp (runitor_inv M (tensor M x y)) (associator M x y I)
      = lwhisker M x (runitor_inv M y).
  Proof.
    apply (cancel_iso_r (lwhisker M x (runitor M y)) (lwhisker M x (runitor_inv M y))
             (lwhisker_sect M x (runitor_sect M y))).
    refine (assoc' _ _ _ @ ap (cat_comp _) (triangle_runitor M x y) @ runitor_retr M _ @ _).
    exact ((lwhisker_id M x y)^ @ ap (lwhisker M x) (runitor_retr M y)^ @ lwhisker_comp M x _ _).
  Qed.

  Definition monoidal_skew : SkewMonoidal C.
  Proof.
    snapply (Build_SkewMonoidal C (mon_data M)).
    - exact monoidal_runitor_lunitor.
    - exact monoidal_skew_triangle.
    - exact (triangle_lunitor M).
    - exact monoidal_runitor_associator.
    - exact (pentagon M).
  Defined. (* data: the Example below computes with it *)

  Example monoidal_skew_runitor (x : C)
    : sk_runitor monoidal_skew x = runitor_inv M x := idpath.

End FromMonoidal.

(** The skew-monoidal structure of a monoidal one has its tensor. *)
Example monoidal_skew_tensor {C : PreCategory} (M : Monoidal C) (x y : C)
  : sk_tensor (monoidal_skew M) x y = tensor M x y := idpath.
