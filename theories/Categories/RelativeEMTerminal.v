(** The Eilenberg–Moore splitting of a relative monad is terminal.
    Every splitting [(E, L, R, φ)] of [T] has a morphism to the
    Eilenberg–Moore splitting: the comparison functor sends an object
    [e] to the algebra on [R e] with action [k ↦ R (φ⁻¹ k)], and a map
    [h] to [R h]. Over a base whose objects form a set, every morphism
    into the Eilenberg–Moore splitting has this functor, so the
    Eilenberg–Moore splitting is a terminal object of the precategory of
    strict splittings.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    2.12 and its proof (pages 8-9): "the Eilenberg-Moore construction
    the terminal splitting", with [V X = (R X, λk. R (φ k))] and
    [V f = R f] (the paper's [φ], the inverse of the equivalence here).
    The paper's uniqueness compares algebras whose carriers are equal
    objects; here the base's objects form a set, so the path between
    the carriers is unique.

    Contents:
    1. The Eilenberg–Moore splitting
    2. Paths of algebras
    3. The comparison functor
    4. Uniqueness
    5. The Eilenberg–Moore splitting is terminal

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor FunctorPath Terminal StrictCategory
  IdtomorSquare RelativeMonad RelativeEM RelativeAdjunction RelativeEMAdjunction
  RelativeSplitting.

(** * 1. The Eilenberg–Moore splitting *)

Definition em_splitting `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : RelSplitting T
  := Build_RelSplitting T (relem_precategory T) (free_relem_functor T) (forget_relem_functor T)
       (em_reladj T) (em_reladj_splits T).

Example em_splitting_cat `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : spl_cat (em_splitting T) = relem_precategory T
  := idpath.

(** * 2. Paths of algebras *)

Section AlgPaths.

  Context `{Funext} {C D : PreCategory} {J : Functor C D} {T : RelMonad J}.

  Local Definition issig_relemalg : _ <~> RelEMAlg T := ltac:(issig).

  (** Over a base with a set of objects, the algebras form a set. *)
  Global Instance isstrict_relem `{IsStrictCategory D}
    : IsStrictCategory (relem_precategory T).
  Proof. exact (istrunc_equiv_istrunc _ issig_relemalg). Qed.

  (** Two algebras are equal when a path between their carriers makes
      [idtomor] of it a map of algebras; the path of algebras has that
      path of carriers. *)
  Lemma path_relemalg_sig (X Y : RelEMAlg T) (p : remalg_carrier X = remalg_carrier Y)
    (q : forall (c : C) (f : hom (J c) (remalg_carrier X)),
        cat_comp (remalg_act X f) (idtomor p) = remalg_act Y (cat_comp f (idtomor p)))
    : {r : X = Y & ap remalg_carrier r = p}.
  Proof.
    destruct X as [x a u b], Y as [y a' u' b']. cbn in *. destruct p.
    assert (e : a = a').
    { apply path_forall; intro c. apply path_forall; intro f.
      exact ((id_right _)^ @ q c f @ ap (a' c) (id_right f)). }
    destruct e. destruct (path_ishprop u u'), (path_ishprop b b').
    exists idpath. reflexivity.
  Qed.

  (** [idtomor] in the algebras is [idtomor] of the carriers. *)
  Lemma idtomor_relem_carrier {X Y : relem_precategory T} (r : X = Y)
    : (idtomor r).1 = idtomor (ap remalg_carrier r).
  Proof. destruct r. reflexivity. Qed.

End AlgPaths.

(** * 3. The comparison functor *)

Section Comparison.

  Context `{Funext} {C D E : PreCategory} {J : Functor C D} {L : Functor C E} {R : Functor E D}
    (P : RelAdjunction J L R).

  Local Notation φ := (radj_equiv P).
  Local Notation T := (reladj_relmonad P).

  Definition em_comparison_alg (e : E) : RelEMAlg T.
  Proof.
    refine (Build_RelEMAlg T (R e) (fun c k => fmor R ((φ c e)^-1 k)) _ _).
    - intros c k. cbn.
      refine ((radj_post P _ _)^ @ _). rewrite id_left. apply eisretr.
    - intros c d k f. cbn.
      rewrite radj_inv_post. exact (fmor_comp R _ _).
  Defined. (* data: the comparison functor's objects *)

  Example em_comparison_alg_act (e : E) (c : C) (k : hom (J c) (R e))
    : remalg_act (em_comparison_alg e) k = fmor R ((φ c e)^-1 k)
    := idpath.

  Definition em_comparison_mor {e e' : E} (h : hom e e')
    : RelEMMor T (em_comparison_alg e) (em_comparison_alg e').
  Proof.
    refine (fmor R h; _). intros c f.
    exact ((fmor_comp R _ _)^ @ ap (fmor R) (radj_inv_post P f h)^).
  Defined. (* data: the comparison functor's maps *)

  Definition em_comparison : Functor E (relem_precategory T).
  Proof.
    refine (Build_Functor E (relem_precategory T) em_comparison_alg
              (fun e e' h => em_comparison_mor h) _ _).
    - intro e. apply path_relemmor. exact (fmor_id R e).
    - intros e e' e'' h h'. apply path_relemmor. exact (fmor_comp R h h').
  Defined. (* data: the terminal morphism's functor, computed with *)

  Example em_comparison_fmor {e e' : E} (h : hom e e') : (fmor em_comparison h).1 = fmor R h
    := idpath.

  (** The comparison functor sends [L c] to the free algebra on [c]. *)
  Definition em_comparison_free (c : C)
    : {r : em_comparison_alg (L c) = free_relemalg T c & ap remalg_carrier r = idpath}.
  Proof.
    snapply path_relemalg_sig. intros d f. cbn.
    exact (id_right _ @ ap (fun w => fmor R ((φ d (L c))^-1 w)) (id_right f)^).
  Defined. (* data: the left object paths of the terminal morphism *)

  Definition em_comparison_issplitmor
    : IsSplitMor (reladj_splitting P) (em_splitting T) em_comparison.
  Proof.
    snapply Build_IsSplitMor.
    - intro c. exact (em_comparison_free c).1.
    - intros c c' f. apply path_relemmor. cbn.
      rewrite !idtomor_relem_carrier, !(em_comparison_free _).2. cbn.
      refine (id_right _ @ _ @ (id_left _)^). unfold r_lift. cbn.
      rewrite radj_inv_pre, eissect. exact (ap (fmor R) (id_right _))^.
    - intro e. exact idpath.
    - intros e e' h. exact (id_right _ @ (id_left _)^).
    - intros c e g. cbn.
      rewrite idtomor_relem_carrier, ap_V, (em_comparison_free c).2. cbn.
      rewrite id_left, id_right. exact ((radj_post P _ _)^ @ ap (φ c e) (id_left g)).
  Defined. (* data: the morphism's conditions *)

End Comparison.

Definition em_splitmor `{Funext} {C D : PreCategory} {J : Functor C D} {T : RelMonad J}
  (S : RelSplitting T)
  : SplitMor S (em_splitting T).
Proof.
  destruct S as [E L R P s]. destruct s.
  exact (em_comparison P; em_comparison_issplitmor P).
Defined. (* data: the morphism of Theorem 2.12 *)

Example em_splitmor_reladj `{Funext} {C D E : PreCategory} {J : Functor C D}
  {L : Functor C E} {R : Functor E D} (P : RelAdjunction J L R)
  : (em_splitmor (reladj_splitting P)).1 = em_comparison P
  := idpath.

(** * 4. Uniqueness *)

(** Over a base with a set of objects, a morphism into the
    Eilenberg–Moore splitting has the comparison functor. *)
Lemma em_splitmor_unique `{Funext} {C D : PreCategory} {J : Functor C D}
  {T : RelMonad J} `{IsStrictCategory D} (S : RelSplitting T)
  (m : SplitMor S (em_splitting T))
  : m.1 = (em_splitmor S).1.
Proof.
  destruct S as [E L R P s]. destruct s. destruct m as [V v]. cbn.
  pose (pR := sm_right_ob v). cbn in pR.
  (* [V e]'s action, carried along [pR e], is [k ↦ R (φ⁻¹ k)] *)
  assert (act : forall (e : E) (c : C) (f : hom (J c) (remalg_carrier (V e))),
    cat_comp (remalg_act (V e) f) (idtomor (pR e)^)
    = remalg_act (em_comparison_alg P e) (cat_comp f (idtomor (pR e)^))).
  { intros e c f. cbn.
    set (g := (radj_equiv P c e)^-1 (cat_comp f (idtomor (pR e)^))).
    assert (hg : radj_equiv (em_reladj (reladj_relmonad P)) c (V e)
                   (cat_comp (idtomor (sm_left_ob v c)^) (fmor V g)) = f).
    { refine (sm_equiv v g @ _). unfold g. rewrite eisretr.
      exact (assoc' _ _ _ @ ap (cat_comp f) (idtomor_inv_comp _) @ id_right f). }
    assert (hg' : remalg_act (V e) f = cat_comp (idtomor (sm_left_ob v c)^).1 (fmor V g).1).
    { exact (ap (fun y => ((radj_equiv (em_reladj (reladj_relmonad P)) c (V e))^-1 y).1) hg^
             @ ap pr1 (eissect _ _)). }
    rewrite hg', idtomor_relem_carrier.
    (* the two paths [R (L c) = carrier (V (L c))] agree: the base is strict *)
    rewrite (path_ishprop (ap remalg_carrier (sm_left_ob v c)^) (pR (L c))).
    refine (assoc' _ _ _ @ _).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (sm_right_mor v g)^ @ assoc' _ _ _ @ _).
    rewrite idtomor_comp_inv. apply id_right. }
  change (V = em_comparison P).
  refine (path_functor V (em_comparison P)
            (fun e => (path_relemalg_sig (V e) (em_comparison_alg P e) (pR e)^ (act e)).1) _).
  intros e e' h. apply path_relemmor. cbn.
  rewrite !idtomor_relem_carrier, !(path_relemalg_sig _ _ _ _).2.
  apply idtomor_square_inv. rewrite !inv_V.
  exact (sm_right_mor v h)^.
Qed.

(** * 5. The Eilenberg–Moore splitting is terminal *)

(** Altenkirch, Chapman and Uustalu's Theorem 2.12, its
    Eilenberg–Moore half. *)
Theorem em_splitting_terminal `{Funext} {C D : PreCategory} {J : Functor C D}
  (T : RelMonad J) `{IsStrictCategory D}
  : IsTerminal (C := relsplit_precategory T) (Build_StrictSplitting (em_splitting T) _).
Proof.
  intros [S hS].
  apply (Build_Contr _ (em_splitmor S)). intro m.
  exact (path_splitmor _ _ (em_splitmor_unique S m)^).
Qed.
