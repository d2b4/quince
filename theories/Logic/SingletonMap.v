(** The singleton map of a power object. The diagonal
    [Δ = ⟨1, 1⟩ : b -> b × b] is monic, and its characteristic map is
    the Kronecker delta [δ_b : b × b -> Ω] ([kronecker_delta]):
    [⟨x, y⟩ · δ_b] is [! · true] exactly when [x = y]
    ([kronecker_delta_iff]). The singleton map [{·}_b : b -> P b] is
    the transpose of [δ_b] ([cp_singleton]); it is monic
    ([cp_singleton_monic]), and its characteristic map is the predicate
    "is a singleton" on [P b] ([singleton_pred]).

    Adapted from UniMath CategoryTheory.ElementaryTopos, lines 100-251
    ([KroneckerDelta], [SingletonArrow], [SingletonArrow_isMonic],
    [SingletonPred]; the file names no author), into the Coq-HoTT
    foundation. UniMath works in a topos; here only the products, the
    classifier and the power objects are assumed, since no pullback is
    needed. UniMath proves the singleton map monic by pasting two
    pullback squares and comparing the pullbacks of [δ_b] along
    [1 × x] and [1 × y]; here, if [x · {·} = y · {·}] then
    [(x × 1) · δ = (y × 1) · δ], so [⟨x, y⟩ · δ = ⟨y, y⟩ · δ], which
    is [! · true], and [⟨x, y⟩] factors through the diagonal.

    Contents:
    1. The diagonal and the Kronecker delta
    2. The singleton map
    3. Examples

    Layer: Logic.
    Dependencies: PowerObject, ElementaryTopos, SubobjectClassifier,
    Subobject; Categories Category, Terminal, MonicEpi, BinProduct,
    Exponential; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Terminal MonicEpi BinProduct Exponential.
From Quince.Logic Require Import Subobject SubobjectClassifier PowerObject
  ElementaryTopos.

Section Singleton.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
    {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O).

  Local Notation bang a := (@center _ (tz a)).

  (** * 1. The diagonal and the Kronecker delta *)

  Definition bp_diag (b : C) : hom b (prod_ob P b b) := bp_pair (P b b) (cat_id b) (cat_id b).

  Lemma bp_diag_monic (b : C) : IsMonic (bp_diag b).
  Proof.
    intros d g h e.
    refine ((id_right g)^ @ _ @ id_right h).
    refine (ap (cat_comp g) (bp_pair_pr1 (P b b) _ _)^ @ _
            @ ap (cat_comp h) (bp_pair_pr1 (P b b) _ _)).
    refine (assoc _ _ _ @ _ @ assoc' _ _ _). exact (ap (fun w => cat_comp w _) e).
  Qed.

  Definition diag_sub (b : C) : Subobject (prod_ob P b b)
    := Build_Subobject b (bp_diag b) (bp_diag_monic b).

  (** UniMath's [KroneckerDelta]. *)
  Definition kronecker_delta (b : C) : hom (prod_ob P b b) (sc_ob O) := sc_char O (diag_sub b).

  Lemma bp_pair_diag {b c : C} (x : hom c b) : bp_pair (P b b) x x = cat_comp x (bp_diag b).
  Proof.
    apply bp_unique.
    - exact (bp_pair_pr1 _ _ _ @ (id_right x)^ @ ap (cat_comp x) (bp_pair_pr1 _ _ _)^
             @ assoc _ _ _).
    - exact (bp_pair_pr2 _ _ _ @ (id_right x)^ @ ap (cat_comp x) (bp_pair_pr2 _ _ _)^
             @ assoc _ _ _).
  Qed.

  Lemma kronecker_delta_refl {b c : C} (x : hom c b)
    : cat_comp (bp_pair (P b b) x x) (kronecker_delta b) = cat_comp (bang c) (sc_true O).
  Proof.
    rewrite bp_pair_diag.
    refine ((assoc _ _ _)^ @ ap (cat_comp x) (sc_char_square O (diag_sub b)) @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (bang_unique (tz := tz) _ _)).
  Qed.

  Lemma kronecker_delta_eq {b c : C} (x y : hom c b)
    : cat_comp (bp_pair (P b b) x y) (kronecker_delta b) = cat_comp (bang c) (sc_true O)
      -> x = y.
  Proof.
    intro e. destruct (sc_char_factor O (diag_sub b) _ e) as [u p]. cbn in u, p.
    refine ((bp_pair_pr1 (P b b) x y)^ @ _ @ bp_pair_pr2 (P b b) x y).
    rewrite <- p. refine ((assoc _ _ _)^ @ _ @ assoc _ _ _).
    exact (ap (cat_comp u) (bp_pair_pr1 _ _ _ @ (bp_pair_pr2 _ _ _)^)).
  Qed.

  Theorem kronecker_delta_iff {b c : C} (x y : hom c b)
    : cat_comp (bp_pair (P b b) x y) (kronecker_delta b) = cat_comp (bang c) (sc_true O)
      <-> x = y.
  Proof.
    split; [exact (kronecker_delta_eq x y) |].
    intros []. exact (kronecker_delta_refl x).
  Qed.

  (** * 2. The singleton map *)

  (** The transpose is injective. *)
  Lemma cp_lam_inj {a b : C} (f g : hom (prod_ob P a b) (sc_ob O))
    : cp_lam Pw f = cp_lam Pw g -> f = g.
  Proof.
    intro e. refine ((cp_beta Pw f)^ @ _ @ cp_beta Pw g).
    exact (ap (fun h => cat_comp (bp_map P h (cat_id b)) (cp_mem Pw b)) e).
  Qed.

  (** UniMath's [SingletonArrow]. *)
  Definition cp_singleton (b : C) : hom b (cp_ob Pw b) := cp_lam Pw (kronecker_delta b).

  Lemma cp_singleton_mem (b : C)
    : cat_comp (bp_map P (cp_singleton b) (cat_id b)) (cp_mem Pw b) = kronecker_delta b.
  Proof. exact (cp_beta Pw _). Qed.

  (** UniMath's [SingletonArrow_isMonic]. *)
  Theorem cp_singleton_monic (b : C) : IsMonic (cp_singleton b).
  Proof.
    intros d x y e. apply kronecker_delta_eq.
    assert (f : cat_comp (bp_map P x (cat_id b)) (kronecker_delta b)
                = cat_comp (bp_map P y (cat_id b)) (kronecker_delta b)).
    { apply cp_lam_inj. exact ((cp_lam_natural Pw x _)^ @ e @ cp_lam_natural Pw y _). }
    refine (ap (fun w => cat_comp (bp_pair (P b b) w y) _) (id_left x)^
            @ ap (fun w => cat_comp w _) (bp_pair_map_l P (cat_id d) x y) @ (assoc _ _ _)^
            @ ap (cat_comp _) f @ assoc _ _ _
            @ ap (fun w => cat_comp w _) (bp_pair_map_l P (cat_id d) y y)^
            @ ap (fun w => cat_comp (bp_pair (P b b) w y) _) (id_left y)
            @ kronecker_delta_refl y).
  Qed.

  Definition singleton_sub (b : C) : Subobject (cp_ob Pw b)
    := Build_Subobject b (cp_singleton b) (cp_singleton_monic b).

  (** UniMath's [SingletonPred]: the characteristic map of [{·}_b]. *)
  Definition singleton_pred (b : C) : hom (cp_ob Pw b) (sc_ob O) := sc_char O (singleton_sub b).

  Lemma singleton_pred_singleton (b : C)
    : cat_comp (cp_singleton b) (singleton_pred b) = cat_comp (bang b) (sc_true O).
  Proof. exact (sc_char_square O (singleton_sub b)). Qed.

End Singleton.

(** * 3. Examples *)

Example bp_diag_unfold {C : PreCategory} (P : BinProducts C) (b : C)
  : bp_diag (P := P) b = bp_pair (P b b) (cat_id b) (cat_id b) := idpath.

Example singleton_sub_mor {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (b : C)
  : sub_mor (singleton_sub Pw b) = cp_lam Pw (kronecker_delta b) := idpath.

(** In sets, the singleton of [x] is the predicate [δ_b (x, ·)]. The
    diagonal itself does not reduce to [x ↦ (x, x)] there, since the
    pairing of [Categories/BinProduct] is the centre of an opaque
    contractibility proof. *)
Example hset_cp_singleton `{Univalence} `{PropResizing} (b : HSet) (x y : b)
  : cp_singleton (topos_powers hset_topos) b x y
    = kronecker_delta (P := topos_prods hset_topos) (O := topos_classifier hset_topos) b (x, y)
  := idpath.
